import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem adelePairing_smul_left (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (c : Ω) (ξ : C.CurvePlace₂ →₀ C.F) (h : C.F) : Δ.pr (c • ξ) h = c * Δ.pr ξ h := by
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_smul_index' (fun V => by rw [zero_mul, residue_zero₂ hp hU hC Δ])]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have := residue_smul_add hp hU hC Δ V c (ξ V * h) 0
  rw [add_zero, residue_zero₂ hp hU hC Δ, add_zero] at this
  show Δ.rs V (c • ξ V * h) = c * Δ.rs V (ξ V * h)
  rw [smul_mul_assoc, this]

theorem algebraMap_mem_functionsOver_constants {C : Cv K Ω} (c : Ω) (hc : c ∈ k0 K k Ω) :
    algebraMap Ω C.F c ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
  Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)

theorem xk_smul_add_smul {C : Cv K Ω} (c₁ c₂ : Ω) (h₁ : c₁ ∈ k0 K k Ω) (h₂ : c₂ ∈ k0 K k Ω)
    (ξ₁ ξ₂ : C.CurvePlace₂ →₀ C.F) (hξ₁ : IsRationalRepartition k C ξ₁) (hξ₂ : IsRationalRepartition k C ξ₂) : IsRationalRepartition k C (c₁ • ξ₁ + c₂ • ξ₂) := by
  intro V
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Algebra.smul_def]
  refine ⟨add_mem (mul_mem (algebraMap_mem_functionsOver_constants c₁ h₁) (hξ₁ V).1)
    (mul_mem (algebraMap_mem_functionsOver_constants c₂ h₂) (hξ₂ V).1), fun hne => ?_⟩
  by_cases h : ξ₁ V = 0
  · rw [h, mul_zero, zero_add] at hne
    exact (hξ₂ V).2 (fun h' => hne (by rw [h', mul_zero]))
  · exact (hξ₁ V).2 h

end L

theorem adeleCorrespondence_smul_add_smul (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (hPg : C'.IsGenericPointOver (k0 K k Ω) P) (X : C.Dv)
    (hX : IsPointFieldDegreeZeroDivisor k C P X) (c₁ c₂ : Ω) (hc₁ : c₁ ∈ k0 K k Ω) (hc₂ : c₂ ∈ k0 K k Ω)
    (ξ₁ ξ₂ : C.CurvePlace₂ →₀ C.F) (ζ₁ ζ₂ : C'.CurvePlace₂ →₀ C'.F) (hξ₁ : IsRationalRepartition k C ξ₁) (hξ₂ : IsRationalRepartition k C ξ₂)
    (h₁ : PhR k p Δ Δ' P X ξ₁ ζ₁) (h₂ : PhR k p Δ Δ' P X ξ₂ ζ₂) :
    PhR k p Δ Δ' P X (c₁ • ξ₁ + c₂ • ξ₂) (c₁ • ζ₁ + c₂ • ζ₂) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hPg
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun a ha =>
    IntermediateField.subset_adjoin _ _ (Or.inl ha)
  obtain ⟨z1, z2, z3⟩ := h₁
  obtain ⟨w1, w2, w3⟩ := h₂
  refine ⟨fun U => ?_, fun U hU => ?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, Algebra.smul_def]
    exact add_mem (mul_mem (algebraMap_mem_functionsOver_constants c₁ hc₁) (z1 U))
      (mul_mem (algebraMap_mem_functionsOver_constants c₂ hc₂) (w1 U))
  · rcases Finset.mem_union.1 (Finsupp.support_add hU) with h | h
    · exact z2 U (Finsupp.support_smul h)
    · exact w2 U (Finsupp.support_smul h)
  intro s u rd rp u' rd' rp' hs hR hR' f Df Y hf hDf hsupp
  set A := ξ₁.support ∪ ξ₂.support with hA
  set ξu : C.CurvePlace₂ →₀ C.F := ∑ V ∈ A, Finsupp.single V 1 with hξu
  have hξuapp : ∀ V, ξu V = if V ∈ A then 1 else 0 := by
    intro V
    rw [hξu, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  obtain ⟨f', D', hf', hD', hs'⟩ := exists_admissible_function hLeR hp hU hC s u rd rp hs hR _ hE X hX.1 ξu
  have hoff : ∀ x ∈ (X + D' - p • (0 : C.Dv)).support, rp x ∉ A := by
    intro x hx hxA
    exact hs' x hx (Finsupp.mem_support_iff.2 (by rw [hξuapp, if_pos hxA]; exact one_ne_zero))
  have e₁ := z3 s u rd rp u' rd' rp' hs hR hR' f' D' 0 hf' hD'
    (fun x hx h => hoff x hx (Finset.mem_union_left _ h))
  have e₂ := w3 s u rd rp u' rd' rp' hs hR hR' f' D' 0 hf' hD'
    (fun x hx h => hoff x hx (Finset.mem_union_right _ h))
  have hxk := xk_smul_add_smul c₁ c₂ hc₁ hc₂ ξ₁ ξ₂ hξ₁ hξ₂
  have e₀ := pairing_dlog_sub_pairing_dlog_mem_of_admissible hDe hCa hp hU hC Δ X _ hxk s u rd rp hs hR f f' Df D' Y 0 hf hf' hDf hD'
    hsupp (fun x hx h => by
      apply hoff x hx
      rcases Finset.mem_union.1 (Finsupp.support_add h) with h' | h'
      · exact Finset.mem_union_left _ (Finsupp.support_smul h')
      · exact Finset.mem_union_right _ (Finsupp.support_smul h'))
  have e' : Δ.pr (c₁ • ξ₁ + c₂ • ξ₂) (Δ.dl f') =
      c₁ * Δ.pr ξ₁ (Δ.dl f') + c₂ * Δ.pr ξ₂ (Δ.dl f') := by
    rw [adelePairing_add_left hp hU hC Δ, adelePairing_smul_left hp hU hC Δ, adelePairing_smul_left hp hU hC Δ]
  rw [e'] at e₀
  have hc₁w : c₁ ∈ s.w := (hs c₁ hc₁).1
  have hc₂w : c₂ ∈ s.w := (hs c₂ hc₂).1
  have hv : C'.vl P ((c₁ • ζ₁ + c₂ • ζ₂) (rp' P)) =
      c₁ * C'.vl P (ζ₁ (rp' P)) + c₂ * C'.vl P (ζ₂ (rp' P)) := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply]
    rw [PlaceValueLinearity.value_add₂ C' hC'.1 P _ _
      (by rw [Algebra.smul_def]; exact mul_mem (hreg _ (algebraMap_mem_functionsOver_constants c₁ hc₁)) (hreg _ (z1 _)))
      (by rw [Algebra.smul_def]; exact mul_mem (hreg _ (algebraMap_mem_functionsOver_constants c₂ hc₂)) (hreg _ (w1 _))),
      PlaceValueLinearity.value_smul₂ C' hC'.1 P _ _ (hreg _ (z1 _)), PlaceValueLinearity.value_smul₂ C' hC'.1 P _ _ (hreg _ (w1 _))]
  rw [hv]
  have := add_mem (add_mem e₀ (mul_mem hc₁w e₁)) (mul_mem hc₂w e₂)
  convert this using 1
  ring

end PadicSections.G.Mv
