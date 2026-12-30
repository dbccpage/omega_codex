import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.ExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.SameOuterAction

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ ℚ} {ι : Kb ℚ →+* Qb l}

theorem pr_eq_of_mem_Gam {e e' : E} {τ : padicAbsGaloisGroup l} (h : (e, τ) ∈ Gam pr l ι) (h' : (e', τ) ∈ Gam pr l ι) : pr e = pr e' :=
  AlgEquiv.ext fun z => ι.injective ((h z).trans (h' z).symm)

theorem exists_section_of_centerFree_action [CompactSpace E] (hc : Continuous pr) {F : Type} [Group F] [TopologicalSpace F] [T2Space F]
    (hZ : Subgroup.center F = ⊥) (θ : pr.ker ≃* F) (hθ : Continuous θ)
    (ρ1 : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F)
    (hρ : Continuous fun q : (⊤ : Subgroup (padicAbsGaloisGroup l)) × F => ρ1 q.1 q.2)
    (h : ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧
      ∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ1 σ (θ f)) :
    ∃ s : (⊤ : Subgroup (padicAbsGaloisGroup l)) → E, Continuous s ∧ s 1 = 1 ∧ ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)),
      (s σ, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧ ∀ f : pr.ker, θ (MulAut.conjNormal (s σ) f) = ρ1 σ (θ f) := by
  have hZ' : Subgroup.center pr.ker = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h1 : θ a ∈ Subgroup.center F := Subgroup.mem_center_iff.2 fun g => by
      obtain ⟨b, rfl⟩ := θ.surjective g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 ha b]
    rw [hZ, Subgroup.mem_bot, map_eq_one_iff θ θ.injective] at h1
    exact h1
  choose s hs using h
  have hu : ∀ (σ : (⊤ : Subgroup (padicAbsGaloisGroup l))) (e : E), (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι →
      (∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ1 σ (θ f)) → e = s σ := fun σ e h1 h2 =>
    AbsoluteGrothendieck.GenusZeroProLGluing.co_cen hZ' (pr_eq_of_mem_Gam l h1 (hs σ).1) fun f => θ.injective ((h2 f).trans ((hs σ).2 f).symm)
  refine ⟨s, AbsoluteGrothendieck.GenusZeroProLGluing.co_graph ?_, (hu 1 1 (one_mem _) fun f => by simp).symm, hs⟩
  have e : {q : (⊤ : Subgroup (padicAbsGaloisGroup l)) × E | q.2 = s q.1} =
      (fun q : (⊤ : Subgroup (padicAbsGaloisGroup l)) × E => (q.2, (q.1 : padicAbsGaloisGroup l))) ⁻¹' (Gam pr l ι : Set (E × padicAbsGaloisGroup l)) ∩
        ⋂ f : pr.ker, {q : (⊤ : Subgroup (padicAbsGaloisGroup l)) × E | θ (MulAut.conjNormal q.2 f) = ρ1 q.1 (θ f)} := by
    ext q
    constructor
    · intro hq
      have hq' : q.2 = s q.1 := hq
      refine ⟨?_, Set.mem_iInter.2 fun f => ?_⟩
      · show (q.2, (q.1 : padicAbsGaloisGroup l)) ∈ Gam pr l ι
        rw [hq']; exact (hs q.1).1
      · show θ (MulAut.conjNormal q.2 f) = ρ1 q.1 (θ f)
        rw [hq']; exact (hs q.1).2 f
    · exact fun hq => hu q.1 q.2 hq.1 fun f => Set.mem_iInter.1 hq.2 f
  rw [e]
  refine ((isClosed_localRestrictionGroup l hc ι).preimage (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).inter
    (isClosed_iInter fun f => isClosed_eq (hθ.comp (continuous_induced_rng.2 ?_))
      (hρ.comp (continuous_fst.prodMk continuous_const)))
  exact (continuous_snd.mul continuous_const).mul continuous_snd.inv

end
end AbsoluteGrothendieck.ThricePuncturedLine
