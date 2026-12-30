import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.TorsionCardinality

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem exists_kummer_functions_all_torsion_classes (hS0b : S0b) (hS0c : S0c) (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : ¬ p ∣ m) (X : T.M) :
    ∃ κ : T.TorsionQuotient m → T.M → Ω, ∀ q, κ q X ∈ k0 K k Ω ⊔ T.fl X ∧
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → κ q (σ • X) = σ (κ q X)) ∧
      (∀ Z, ∀ c ∈ T.TorsionPreimageSubgroup m, κ q (Z + c) = T.ee m c (TorsionRepresentativeCharSum.rep T m q) * κ q Z) ∧
      (∀ Z ∈ T.TorsionPreimageSubgroup m, κ q Z ≠ 0) ∧
      (∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s X ∈ T.TorsionPreimageSubgroup m → s.SpecializesTo₂ (κ q X) (κ q (T.red s X))) ∧
      (∀ Z ∈ T.TorsionPreimageSubgroup m, κ q Z ∈ k0 K k Ω) :=
  ⟨fun q => Classical.choose (exists_kummerFunction_pairing hS0b hS0c hS2 hp hU hT m hm X _ (TorsionRepresentativeCharSum.rep_mem T m q)),
    fun q => Classical.choose_spec (exists_kummerFunction_pairing hS0b hS0c hS2 hp hU hT m hm X _ (TorsionRepresentativeCharSum.rep_mem T m q))⟩

theorem exists_indicator_function (hS0b : S0b) (hS0c : S0c) (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (S : Sf T C C)
    (hm : ¬ p ∣ S.m) (x : S.X) (x₀ : T.M) (hx₀ : x₀ ∈ T.TorsionPreimageSubgroup S.m) :
    ∃ ε ∈ S.E (k0 K k Ω) x, ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s (S.rep x) ∈ T.TorsionPreimageSubgroup S.m →
      s.SpecializesTo₂ ε (if T.red s (S.rep x) - x₀ ∈ T.Λ then 1 else 0) := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  haveI : Finite (T.TorsionQuotient S.m) := PadicSections.G.DivisionPointConjugates.finite_torsionQuotient hT hm (k0 K k Ω) hk0
  haveI : Fintype (T.TorsionQuotient S.m) := Fintype.ofFinite _
  set X := S.rep x
  obtain ⟨κ, hκ⟩ := exists_kummer_functions_all_torsion_classes hS0b hS0c hS2 hp hU hT S.m hm X
  set N : Ω := (Fintype.card (T.TorsionQuotient S.m) : Ω)
  have hN : N ≠ 0 := TorsionRepresentativeCharSum.card_ne hp hU S.m hm
  have hkE : k0 K k Ω ≤ S.E (k0 K k Ω) x := fun c hc =>
    le_sup_left (a := S.E₀ (k0 K k Ω)) (le_sup_left (b := C.ptF (k0 K k Ω) S.P₂)
      (IntermediateField.subset_adjoin K _ (Or.inl hc)))
  have hXE : k0 K k Ω ⊔ T.fl X ≤ S.E (k0 K k Ω) x :=
    sup_le hkE (le_sup_right (a := S.E₀ (k0 K k Ω)))
  refine ⟨N⁻¹ * ∑ q, κ q X * (κ q x₀)⁻¹, ?_, ?_⟩
  · refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun q _ => mul_mem (hXE (hκ q).1) ?_)
    exact inv_mem (hkE ((hκ q).2.2.2.2.2 x₀ hx₀))
  · intro s hs hr
    set t := T.red s X - x₀ with htd
    have ht : t ∈ T.TorsionPreimageSubgroup S.m := (T.TorsionPreimageSubgroup S.m).sub_mem hr hx₀
    have hval : ∀ q, κ q (T.red s X) * (κ q x₀)⁻¹ = T.ee S.m t (TorsionRepresentativeCharSum.rep T S.m q) := by
      intro q
      have := (hκ q).2.2.1 x₀ t ht
      rw [show x₀ + t = T.red s X by rw [htd]; abel] at this
      rw [this, mul_assoc, mul_inv_cancel₀ ((hκ q).2.2.2.1 x₀ hx₀), mul_one]
    have hsum := TorsionRepresentativeCharSum.char_sum hS2 hp hU hT S.m hm t ht
    have target : (if t ∈ T.Λ then (1 : Ω) else 0) = N⁻¹ * ∑ q, κ q (T.red s X) * (κ q x₀)⁻¹ := by
      rw [Finset.sum_congr rfl fun q _ => hval q, hsum]
      split_ifs
      · exact (inv_mul_cancel₀ hN).symm
      · rw [mul_zero]
    rw [target]
    refine to_mul s (to_inv s (ImplicitDifferentiationAtPlace.to_nat s _) hN) (ImplicitDifferentiationAtPlace.to_sum s _ _ _ fun q _ => ?_)
    exact to_mul s ((hκ q).2.2.2.2.1 s hs hr) (hs _ (inv_mem ((hκ q).2.2.2.2.2 x₀ hx₀)))

end PadicSections.G
