import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueFormula
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.AutomorphismAdditive

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residuePairing_sub_left {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ₁ ξ₂ : C.CurvePlace₂ →₀ C.F) (h : C.F) :
    Δ.pr (ξ₁ - ξ₂) h = Δ.pr ξ₁ h - Δ.pr ξ₂ h := by
  unfold CoordinateDerivation₂.pr
  refine Finsupp.sum_sub_index fun V b₁ b₂ => ?_
  have l := residue_smul_add hp hU hC Δ V (-1) (b₂ * h) (b₁ * h)
  rw [neg_one_smul, neg_one_mul] at l
  rw [show (b₁ - b₂) * h = -(b₂ * h) + b₁ * h by ring, l]; ring

theorem frobenius_pairing_pow_of_cartier_fixed (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (h : C.F)
    (hh : Δ.CartierOperator p h = h) : Δ.pr ξ h ^ p = Δ.pr (FrobeniusValues p ξ) h := by
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_of_support_subset (FrobeniusValues p ξ) (Finsupp.support_onFinset_subset)
    (fun V x => Δ.rs V (x * h)) (fun V _ => by rw [zero_mul]; exact residue_zero₃ hp hU hC Δ V)]
  unfold Finsupp.sum
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hne : ξ V ≠ 0 := Finsupp.mem_support_iff.1 hV
  have hfr : FrobeniusValues p ξ V = ξ V ^ p := by
    unfold FrobeniusValues; rw [Finsupp.onFinset_apply, if_neg hne]
  rw [hfr]
  have h1 := (hCa.2.2.2.2.2.2 V (ξ V ^ p * h)).1
  rw [hCa.2.1.2.1, hh] at h1
  exact h1

theorem logDeriv_frobenius_of_premises (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) (hPv : PlaceDivisorSecondStatement) : PdA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ E₁ X Y' hk hX hX0 ga hga hdiv ξ f hξ hsup hf hT
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  have hCadl : Δ.CartierOperator p (Δ.dl ga) = Δ.dl ga := (hCa.2.2.2.1 _).2 ⟨ga, hga, rfl⟩
  rw [frobenius_pairing_pow_of_cartier_fixed hCa0 hp hU hC Δ ξ _ hCadl, ← residuePairing_sub_left hp hU hC Δ]
  set ψ := FrobeniusValues p ξ - ξ with hψ
  have hψs : ψ.support ⊆ ξ.support := by
    refine (Finsupp.support_sub).trans ?_
    exact Finset.union_subset Finsupp.support_onFinset_subset le_rfl
  have hreg : ∀ V : C.CurvePlace₂, V.1.valuation (ψ V - f) ≤ 1 := by
    intro V
    obtain ⟨τ, hτ⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex hC.1 V
    have h := hT V τ hτ
    simpa using h
  have hfreg : ∀ V : C.CurvePlace₂, V ∉ ψ.support → f ∈ V.1 := by
    intro V hV
    have h := hreg V
    rw [Finsupp.notMem_support_iff.1 hV, zero_sub, Valuation.map_neg] at h
    exact (ValuationSubring.valuation_le_one_iff _ _).1 h
  have hD0 : ∀ V : C.CurvePlace₂, V ∉ X.support → ((p • Y' - X) V : Ω) = 0 := by
    intro V hV
    rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.1 hV, sub_zero, Finsupp.smul_apply,
      nsmul_eq_mul]
    push_cast
    rw [CharP.cast_eq_zero, zero_mul]
  have hrsf : ∀ V : C.CurvePlace₂, V ∉ ψ.support → V ∉ X.support → Δ.rs V (f * Δ.dl ga) = 0 := by
    intro V h1 h2
    rw [residue_mul_dlog_eq_value_mul_order hCa0 hDe2 hp hU hC Δ V (hfreg V h1) hga hdiv, hD0 V h2, mul_zero]
  have hpr : Δ.pr ψ (Δ.dl ga) = ∑ V ∈ ψ.support, Δ.rs V (f * Δ.dl ga) := by
    unfold CoordinateDerivation₂.pr Finsupp.sum
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVX := (hsup V (hψs hV)).1
    have hreg' : ψ V - f ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (hreg V)
    have h0 := residue_mul_dlog_eq_value_mul_order hCa0 hDe2 hp hU hC Δ V hreg' hga hdiv
    rw [hD0 V hVX, mul_zero] at h0
    have l := residue_smul_add hp hU hC Δ V 1 (f * Δ.dl ga) ((ψ V - f) * Δ.dl ga)
    rw [one_smul, one_mul, h0, add_zero, show f * Δ.dl ga + (ψ V - f) * Δ.dl ga =
      ψ V * Δ.dl ga by ring] at l
    exact l
  have hfin := (hRs p K k Ω hp hU C hC Δ).1 (f * Δ.dl ga)
  have hdisj : Disjoint ψ.support X.support := by
    rw [Finset.disjoint_left]
    intro V hV hVX
    exact (hsup V (hψs hV)).1 hVX
  rw [finsum_eq_sum_of_support_subset _ (s := ψ.support ∪ X.support) (by
    intro V hV
    rw [Function.mem_support] at hV
    rw [Finset.coe_union, Set.mem_union]
    by_contra hc
    push_neg at hc
    exact hV (hrsf V hc.1 hc.2)), Finset.sum_union hdisj] at hfin
  have hX' : ∑ V ∈ X.support, Δ.rs V (f * Δ.dl ga) =
      -∑ V ∈ X.support, (X V : Ω) * C.vl V f := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVψ : V ∉ ψ.support := fun h => Finset.disjoint_left.1 hdisj h hV
    rw [residue_mul_dlog_eq_value_mul_order hCa0 hDe2 hp hU hC Δ V (hfreg V hVψ) hga hdiv, Finsupp.sub_apply,
      Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    rw [CharP.cast_eq_zero, zero_mul, zero_sub]; ring
  rw [hX', ← sub_eq_add_neg, sub_eq_zero] at hfin
  rw [hpr, hfin]
  refine hVx p K k Ω hp hU C hC E₁ X f hX (functionsOver_mono C hk hf) fun V hV => ?_
  have hVψ : V ∈ ψ.support := by by_contra h; exact hV (hfreg V h)
  exact ⟨pointOver_mono hPv p K k Ω hp hU C hC hk V ((hξ V).2
    (Finsupp.mem_support_iff.1 (hψs hVψ))), (hsup V (hψs hVψ)).1⟩

end PadicSections.G.Mv
