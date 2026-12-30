import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.RegularRatios

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem constants_le_curvePair_pointField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (x : S.X) :
    k0 K k Ω ≤ S.E (k0 K k Ω) x := by
  intro c hc
  apply (le_sup_left : S.E₀ (k0 K k Ω) ≤ S.E (k0 K k Ω) x)
  apply (le_sup_left : C₁.ptF (k0 K k Ω) S.P₁ ≤ S.E₀ (k0 K k Ω))
  exact IntermediateField.subset_adjoin _ _ (Or.inl hc)

theorem cubicThetaRatio_mem_curvePair_pointField (hS0a : S0a) (hS0b : S0b) (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)
    (hS : S.IsAdmissible₂ k p) (x : S.X) (B : Fin 3 → T.M) (hB : ∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i))
    (hs : ∑ i, B i = 3 • S.b₀) :
    T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 ∈ S.E (k0 K k Ω) x := by
  have hb := hS.2.2.2.2.2.2.1
  have hne := hS.2.2.2.2.2.2.2 x
  have hg := (cubicThetaProduct_ratios_regular hS0a hS0b hC0 hp hU hT hb B hB hs).1
  have := (hg.1 (S.rep x) (pow_ne_zero 3 hne)).1
  exact (sup_le (constants_le_curvePair_pointField S x) le_sup_right) this

theorem isIntegral_of_mem_coordinateRing {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (x : S.X)
    {b : Ω} (hb : b ∈ S.Rx (k0 K k Ω) x) : IsIntegral (S.Rx (k0 K k Ω) x) b := by
  simpa using isIntegral_algebraMap (R := S.Rx (k0 K k Ω) x) (A := Ω) (x := ⟨b, hb⟩)

theorem theta_quotient_mem_coordinateRing {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (x : S.X)
    (B : Fin 3 → T.M) (hB : ∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) (hs : ∑ i, B i = 3 • S.b₀) :
    T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 ∈ S.Rx (k0 K k Ω) x :=
  Algebra.subset_adjoin ⟨B, hB, hs, rfl⟩

theorem cubicThetaFourthClause_of_premises (hIp : TensorSubspaceFirstProperty) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) : CubicThetaFourthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS hF hO x s s₀ hUp0 hAb
  have hb := hS.2.2.2.2.2.2.1
  obtain ⟨⟨hOv, hne⟩, hAg⟩ := hAb
  obtain ⟨hOv0, hne0⟩ := hUp0
  apply sub_mem_lattice_of_cubicTheta_proportional hIp hS0a hC0 hp hU hT hb
    (a := T.ϑ (T.red s (S.rep x) + S.b₀) ^ 3 / T.ϑ (T.red s₀ (S.rep x) + S.b₀) ^ 3)
    (div_ne_zero (pow_ne_zero 3 hne) (pow_ne_zero 3 hne0))
  intro B hB hs
  have hg := (cubicThetaProduct_ratios_regular hS0a hS0b hC0 hp hU hT hb B hB hs).1
  have t0 := hg.2 s₀ (S.rep x) hOv0 (pow_ne_zero 3 hne0)
  have t1 := hg.2 s (S.rep x) hOv (pow_ne_zero 3 hne)
  have hmem : T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 ∈ S.IntegralElementsAt (k0 K k Ω) x :=
    ⟨cubicThetaRatio_mem_curvePair_pointField hS0a hS0b hC0 hp hU hT S hS x B hB hs,
      isIntegral_of_mem_coordinateRing S x (theta_quotient_mem_coordinateRing S x B hB hs)⟩
  have t2 := hAg _ hmem _ t0
  obtain ⟨h1, e1⟩ := t1
  obtain ⟨h2, e2⟩ := t2
  have heq : T.ThetaTranslateProduct B (T.red s (S.rep x)) / T.ϑ (T.red s (S.rep x) + S.b₀) ^ 3 =
      T.ThetaTranslateProduct B (T.red s₀ (S.rep x)) / T.ϑ (T.red s₀ (S.rep x) + S.b₀) ^ 3 := by
    exact e1.symm.trans e2
  have n1 := pow_ne_zero 3 hne
  have n0 := pow_ne_zero 3 hne0
  field_simp at heq ⊢
  linear_combination heq

end PadicSections.G.Mv
