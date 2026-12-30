import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]

theorem proP_of_finite_isPGroup {P : Type} [Group P] [Finite P] [TopologicalSpace P] (hP : IsPGroup p P) : ProP p P := by
  intro N _ _
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  have h1 := Subgroup.index_dvd_card N
  rw [hk] at h1
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
  exact ⟨m, hm⟩

variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem fn_gen (hD : Dbl p x A B i i' r t c0) (H : Subgroup D) (hH : IsClosed (H : Set D))
    (h1 : ∀ z, i z ∈ H) (h2 : ∀ z, i' z ∈ H) (h3 : ∀ c, t c ∈ H) (y : D) : y ∈ H := by
  by_contra hy
  obtain ⟨m, hm, ⟨z, hz⟩, h0⟩ := SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hD.1 H hH hy
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
  haveI : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
  have hPp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
    rw [pow_one]
    exact Nat.card_zmod p)
  let μ : D →* Multiplicative (ZMod p) :=
    { toFun := fun d => Multiplicative.ofAdd (m d)
      map_one' := by
        show Multiplicative.ofAdd (m 1) = 1
        have h := hm.2 1 1
        rw [mul_one] at h
        rw [show m 1 = 0 by linear_combination -h, ofAdd_zero]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (m (a * b)) = Multiplicative.ofAdd (m a) * Multiplicative.ofAdd (m b)
        rw [hm.2, ofAdd_add] }
  have hμ : Continuous μ := (hm.1.comp Multiplicative.ofAdd).continuous
  have hμ0 : ∀ d ∈ H, μ d = 1 := fun d hd => by
    show Multiplicative.ofAdd (m d) = 1
    rw [h0 d hd, ofAdd_zero]
  obtain ⟨h00, -, hu⟩ := hD.2.2.2.2.2.2.2.2.2.1 (Multiplicative (ZMod p)) (proP_of_finite_isPGroup hPp) 1 1 (fun _ => 1)
    continuous_const continuous_const rfl (fun c => by simp)
  have e1 := hu μ ⟨hμ, fun z => hμ0 _ (h1 z), fun z => hμ0 _ (h2 z), fun c => hμ0 _ (h3 c)⟩
  have e2 := hu 1 ⟨continuous_const, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have e3 := DFunLike.congr_fun (e1.trans e2.symm) z
  apply hz
  change Multiplicative.ofAdd (m z) = 1 at e3
  rwa [ofAdd_eq_one] at e3
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
