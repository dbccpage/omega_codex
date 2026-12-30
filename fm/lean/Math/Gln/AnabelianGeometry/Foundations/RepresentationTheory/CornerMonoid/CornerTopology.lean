import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CornerGroup

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IdempotentCornerMaps Topology Filter

section
variable {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)] [∀ κ, Finite (M κ)]
  [∀ κ, TopologicalSpace (M κ)] [∀ κ, DiscreteTopology (M κ)]
  {ph : ∀ κ, List Sg → M κ} {Sl : Set Sg} {e : ∀ κ, M κ}

def CornerGroupCoordinates (a : CornerGroup ph Sl e) : ∀ κ, M κ := a.val.val

instance cornerGroup_topologicalSpace : TopologicalSpace (CornerGroup ph Sl e) :=
  TopologicalSpace.induced CornerGroupCoordinates inferInstance

theorem continuous_cornerGroupCoordinates : Continuous (CornerGroupCoordinates (ph := ph) (Sl := Sl) (e := e)) :=
  continuous_induced_dom

theorem continuous_cornerGroup_apply (κ : ℕ) :
    Continuous fun a : CornerGroup ph Sl e => a.val.val κ :=
  (continuous_apply κ).comp continuous_cornerGroupCoordinates

instance cornerGroupIsTopologicalGroup [Fact (IsMinimalIdempotentFamily ph Sl e)] : IsTopologicalGroup (CornerGroup ph Sl e) where
  continuous_mul := continuous_induced_rng.2 (continuous_pi fun κ => by
    show Continuous fun x : CornerGroup ph Sl e × CornerGroup ph Sl e => x.1.val.val κ * x.2.val.val κ
    exact (continuous_of_discreteTopology (f := fun q : M κ × M κ => q.1 * q.2)).comp
      (((continuous_cornerGroup_apply κ).comp continuous_fst).prodMk ((continuous_cornerGroup_apply κ).comp continuous_snd)))
  continuous_inv := continuous_induced_rng.2 (continuous_pi fun κ => by
    show Continuous fun x : CornerGroup ph Sl e => CornerInverse e κ (x.val.val κ)
    exact (continuous_of_discreteTopology (f := CornerInverse e κ)).comp (continuous_cornerGroup_apply κ))

theorem isClosed_wordClosure (Sl' : Set Sg) : IsClosed {v : ∀ κ, M κ | FFa ph Sl' v} := by
  have : {v : ∀ κ, M κ | FFa ph Sl' v} = ⋂ κ₀ : ℕ,
      (fun v : ∀ κ, M κ => fun κ : Fin (κ₀ + 1) => v κ) ⁻¹'
        {w | ∃ u : List Sg, u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl') ∧ ∀ κ : Fin (κ₀ + 1), w κ = ph κ u} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun κ₀ => exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h κ
      exact h κ (Nat.lt_succ_iff.1 κ.2)
    · intro h κ hκ
      exact h ⟨κ, Nat.lt_succ_of_le hκ⟩
  rw [this]
  exact isClosed_iInter fun κ₀ => (isClosed_discrete _).preimage
    (continuous_pi fun κ => continuous_apply _)

theorem isClosed_setOf_corner_fixed : IsClosed {v : ∀ κ, M κ | ∀ κ, e κ * v κ * e κ = v κ} := by
  have : {v : ∀ κ, M κ | ∀ κ, e κ * v κ * e κ = v κ} =
      ⋂ κ : ℕ, (fun v : ∀ κ, M κ => v κ) ⁻¹' {x | e κ * x * e κ = x} := by
    ext v; simp
  rw [this]
  exact isClosed_iInter fun κ => (isClosed_discrete _).preimage (continuous_apply κ)

theorem isEmbedding_cornerGroupCoordinates : IsEmbedding (CornerGroupCoordinates (ph := ph) (Sl := Sl) (e := e)) :=
  ⟨⟨rfl⟩, fun a b h => CornerGroup.ext (CornerMonoid.ext h)⟩

theorem range_cornerGroupCoordinates : Set.range (CornerGroupCoordinates (ph := ph) (Sl := Sl) (e := e)) =
    {v | FFa ph Set.univ v} ∩ {v | ∀ κ, e κ * v κ * e κ = v κ} ∩ {v | FFa ph Sl v} := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.val.ff, a.val.und⟩, a.ff⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨v, h1, h2⟩, h3⟩, rfl⟩

theorem isClosedEmbedding_cornerGroupCoordinates : IsClosedEmbedding (CornerGroupCoordinates (ph := ph) (Sl := Sl) (e := e)) :=
  ⟨isEmbedding_cornerGroupCoordinates, by
    rw [range_cornerGroupCoordinates]
    exact ((isClosed_wordClosure _).inter isClosed_setOf_corner_fixed).inter (isClosed_wordClosure _)⟩

instance compactSpace_cornerGroup : CompactSpace (CornerGroup ph Sl e) :=
  isClosedEmbedding_cornerGroupCoordinates.compactSpace

instance cornerGroupTotallyDisconnectedSpace : TotallyDisconnectedSpace (CornerGroup ph Sl e) :=
  (isEmbedding_cornerGroupCoordinates.isTotallyDisconnected_range).1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end

section
variable {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)] [∀ κ, Finite (M κ)]
  {ph : ∀ κ, List Sg → M κ} {Sl : Set Sg} {e : ∀ κ, M κ}

theorem cornerGroup_exists_subseq_eventually_eq (hG : IsMinimalIdempotentFamily ph Sl e) (s : ℕ → CornerGroup ph Sl e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : CornerGroup ph Sl e,
      ∀ κ, ∀ᶠ n in atTop, (s (φ n)).val.val κ = h.val.val κ := by
  obtain ⟨φ, hφ, g, hg, hev⟩ := (FinitePowFactorialPeriod.idempotent_periodic_powers Sg M ph hG.1 Sl).2.2.1 (fun n => (s n).val.val)
    (fun n => (s n).ff)
  have hund : ∀ κ, e κ * g κ * e κ = g κ := by
    intro κ
    obtain ⟨n, hn⟩ := (hev κ).exists
    rw [← hn]
    exact (s (φ n)).val.und κ
  exact ⟨φ, hφ, ⟨⟨g, wordClosure_mono ph (Set.subset_univ _) g hg, hund⟩, hg⟩, hev⟩

end

end Hzk
end G
end PadicSections
