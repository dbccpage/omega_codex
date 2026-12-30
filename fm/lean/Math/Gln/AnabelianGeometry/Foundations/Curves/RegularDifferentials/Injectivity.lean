import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ReductionCore

noncomputable section

open Classical

namespace PadicSections.G.Mv.EvaluationInjective

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData PadicSections.G.Mv.ValueDivisorTransport PadicSections.G.Mv.DivisorPairTransport

theorem inj : ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (n : ℕ) (E : Fin n → C.CurvePlace₂) (v : C.F) (α : Fin n → C.F), Dat (k0 K k Ω) S E v α →
  ∀ w : Fin n → C.F, IsDualFunctionFamily (k0 K k Ω) E w →
  ∀ (s : Sp Ω) (V : C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V →
  ∀ φ : C.F, φ ≠ 0 → φ ∈ B.LSp (C.pnt S.P₁ - C.pnt S.P₂ + ∑ i, C.pnt (E i)) →
  ∀ b : Fin n → Ω, (0 - ∑ j, algebraMap Ω C.F (b j) * w j) / φ ∈
      B.LSp (C.nInf (3 * (C.g : ℤ)) - C.pnt S.P₁ + C.pnt S.P₂ - ∑ i, C.pnt (E i)) →
  ∀ i, b i = 0 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind n E v α hD w hw
    s V hs h1 h2 φ hφ0 hφD b hm
  obtain ⟨hE, hEp, hn, hℓ, hv, hvL, hvu, hα, hdu⟩ := hD
  have hC : C.IsCurveModel := hOK.1
  have hF : IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set L0 := k0 K k Ω with hL0
  have hG2' : G2 C C L0 S.P₁ S.P₂ := hOK.2.2.2.2.2.1
  have hkL : L0 ≤ C.ptF L0 S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hG1 : C.IsGenericPointOver L0 S.P₁ := by
    have hreg := ((genericValuesStatement_holds p K k Ω hp hU C hC (C.ptF L0 S.P₂)).2 S.P₁).1.1 hG2'.2
    exact ((genericValuesStatement_holds p K k Ω hp hU C hC L0).2 S.P₁).1.2 fun f hf => hreg f (PadicSections.G.FL_le_FL_of_le C hkL hf)
  obtain ⟨ur, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC s hs
  have hr1 : rp S.P₁ = V := PadicSections.G.rp_eq_of_ct hp hU C hC S.P₁ V hG1 s ur rd rp hR h1
  have hr2 : rp S.P₂ = V := PadicSections.G.rp_eq_of_ct hp hU C hC S.P₂ V hG2'.1 s ur rd rp hR h2
  have hk0 : IsAlgClosedFiniteTrdeg L0 := PadicSections.G.Mv.ThetaRatioReduction.constantField_closed hU
  have hrE : ∀ i, rp (E i) = E i := fun i =>
    (PadicSections.G.JacobianConstruction.j8 p K k Ω hp hU C hC s ur rd rp hs hR).2.1 L0 (E i) hs hk0 (hEp i).1
  have hinf : C.IsRationalPointOver L0 C.inf :=
    RationalSupport.pt_mono ⊥ _ bot_le (placeDivisorSecondStatement_holds p K k Ω hp hU C hC) _ hC.2.2.2.2.2.2.2.1
  have hI : rp C.inf = C.inf :=
    (PadicSections.G.JacobianConstruction.j8 p K k Ω hp hU C hC s ur rd rp hs hR).2.1 L0 C.inf hs hk0 hinf
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨-, -, -, -, r5, -⟩ := id hR
  obtain ⟨a, ha⟩ := r5 φ
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at ha
    exact hφ0 ha
  set g := φ * algebraMap Ω C.F a⁻¹ with hg
  have hgv : ur.valuation g = 1 := by
    rw [hg, map_mul, ha, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have hgu : g ∈ ur := (ur.valuation_le_one_iff g).1 hgv.le
  have hunit : IsUnit (⟨g, hgu⟩ : ur) := (ValuationSubring.valuation_eq_one_iff ur _).2 hgv
  have hgD : g ∈ LSp (C.pnt S.P₁ - C.pnt S.P₂ + ∑ i, C.pnt (E i)) := by
    have := (LSp (C.pnt S.P₁ - C.pnt S.P₂ + ∑ i, C.pnt (E i))).smul_mem a⁻¹ hφD
    rwa [Algebra.smul_def, mul_comm] at this
  have hrdg := Cv.reduction_mem_riemannRochSpace_mapDomain hdiv hunif hR ⟨g, hgu⟩ hgD
  rw [map_D1 rp E hrE S.P₁ S.P₂ (hr1.trans hr2.symm)] at hrdg
  have hE0 : 0 ≤ ∑ i, C.pnt (E i) := by
    apply Finset.sum_nonneg; intro i _; unfold Cv.pnt
    exact Finsupp.single_nonneg.2 zero_le_one
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_mem_lSp hE0 hℓ (hC.2.1.1 _).1 hrdg
  have hwF : ∀ j, w j ∈ C.FunctionSubfieldOver L0 := fun j => (hw j).2.1
  have hwL : ∀ j, w j ∈ LSp (C.nInf (3 * (C.g : ℤ))) := fun j => (hw j).1
  have hwv : ∀ i j, C.vl (E i) (w j) = if i = j then 1 else 0 := fun i j => (hw j).2.2 i
  have hcore := core hF hΩ hR hdiv hunif hE hEp hrE hI (3 * (C.g : ℤ)) hv hvL hwF hwL hwv
    (hr1.trans hr2.symm) ⟨g, hgu⟩ hunit c hc
  have hx : ∀ μ : Ω, (algebraMap Ω C.F 0 * v - ∑ j, algebraMap Ω C.F (μ * b j) * w j) /
      ((⟨g, hgu⟩ : ur) : C.F) ∈ LSp (C.nInf (3 * (C.g : ℤ)) - C.pnt S.P₁ + C.pnt S.P₂ - ∑ i, C.pnt (E i)) := by
    intro μ
    have e : (algebraMap Ω C.F 0 * v - ∑ j, algebraMap Ω C.F (μ * b j) * w j) /
        ((⟨g, hgu⟩ : ur) : C.F) = (μ * a) • ((0 - ∑ j, algebraMap Ω C.F (b j) * w j) / φ) := by
      show _ / g = _
      have hφ' : φ ≠ 0 := hφ0
      have hsum : ∑ j, algebraMap Ω C.F (μ * b j) * w j =
          algebraMap Ω C.F μ * ∑ j, algebraMap Ω C.F (b j) * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
      have ha' : algebraMap Ω C.F a ≠ 0 := (map_ne_zero _).2 ha0
      rw [hg, Algebra.smul_def, hsum, map_zero, zero_mul, map_mul, map_inv₀]
      field_simp
      ring
    rw [e]; exact Submodule.smul_mem _ _ hm
  by_contra hne
  push Not at hne
  obtain ⟨j1, hj1⟩ := hne
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => s.w.valuation (b j))
    ⟨j1, Finset.mem_univ _⟩
  have hl0 : b j0 ≠ 0 := by
    intro h0
    have := hj0 j1 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hj1 this
  have hpos : 0 < s.w.valuation (b j0) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact hl0
  have hb : ∀ j, (b j0)⁻¹ * b j ∈ s.w := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hj0 j (Finset.mem_univ _)
  have := hcore 0 s.w.zero_mem (fun j => (b j0)⁻¹ * b j) hb (hx (b j0)⁻¹) j0
  have e1 : (⟨(b j0)⁻¹ * b j0, hb j0⟩ : s.w) = 1 := Subtype.ext (inv_mul_cancel₀ hl0)
  rw [e1, map_one] at this
  exact one_ne_zero this

end PadicSections.G.Mv.EvaluationInjective
