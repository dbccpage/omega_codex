import Mathlib
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeil
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.AnalyticContinuation
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
section
open WeierstrassCurve IsLocalRing Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Zz
section
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

def pp {A : Type*} [CommRing A] (V : WeierstrassCurve A) : A[X] :=
  C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)

theorem quad_comp {A : Type*} [CommRing A] (a b d u s c : A) :
    C (c * a * u ^ 2) * X ^ 2 + C (c * (2 * a * u * s + b * u)) * X - C (c * (d - a * s ^ 2 - b * s)) =
      C c * (C a * X ^ 2 + C b * X - C d).comp (C u * X + C s) := by
  simp only [sub_comp, add_comp, mul_comp, C_comp, X_comp, X_pow_comp, map_mul, map_sub, map_add, map_pow,
    map_ofNat]
  ring

theorem r_id {A : Type*} [CommRing A] (U W D b2 b4 b6 c4 r : A) (uw6 : U ^ 6 * W ^ 6 = 1)
    (k4 : c4 = b2 ^ 2 - 24 * b4) (hd : D * c4 = 1) :
    D * (18 * b6 - b2 * b4 - U ^ 6 * (18 * (W ^ 6 * (b6 + 2 * r * b4 + r ^ 2 * b2 + 4 * r ^ 3)) -
      W ^ 2 * (b2 + 12 * r) * (W ^ 4 * (b4 + r * b2 + 6 * r ^ 2)))) = r := by
  linear_combination D * (-(18 * (b6 + 2 * r * b4 + r ^ 2 * b2 + 4 * r ^ 3) -
    (b2 + 12 * r) * (b4 + r * b2 + 6 * r ^ 2)) * uw6 - r * k4) + r * hd

theorem eq_of_baseChange_eq [IsFractionRing R K] {V₁ V₂ : WeierstrassCurve R} (h : V₁.baseChange K = V₂.baseChange K) : V₁ = V₂ := by
  have i := IsFractionRing.injective R K
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h1 h2 h3 h4 h6
  ext
  exacts [i h1, i h2, i h3, i h4, i h6]

variable [IsDomain R] [IsFractionRing R K]

theorem rel_coef {V₁ V₂ : WeierstrassCurve R} {c : VariableChange K} (h : c • V₁.baseChange K = V₂.baseChange K)
    {w : R} (hw : algebraMap R K w = ((c.u⁻¹ : Kˣ) : K)) :
    V₂.c₄ = w ^ 4 * V₁.c₄ ∧ V₂.Δ = w ^ 12 * V₁.Δ := by
  have i := IsFractionRing.injective R K
  have h4 := congrArg WeierstrassCurve.c₄ h
  have hd := congrArg WeierstrassCurve.Δ h
  simp only [baseChange, variableChange_c₄, variableChange_Δ, map_c₄, map_Δ, ← hw] at h4 hd
  exact ⟨i (by rw [← h4]; simp), i (by rw [← hd]; simp)⟩

theorem rel_coef2 {V₁ V₂ : WeierstrassCurve R} {c : VariableChange K} (h : c • V₁.baseChange K = V₂.baseChange K)
    {w r s : R} (hw : algebraMap R K w = ((c.u⁻¹ : Kˣ) : K)) (hr : algebraMap R K r = c.r)
    (hs : algebraMap R K s = c.s) :
    V₂.a₁ = w * (V₁.a₁ + 2 * s) ∧ V₂.a₂ = w ^ 2 * (V₁.a₂ - s * V₁.a₁ + 3 * r - s ^ 2) ∧
    V₂.b₂ = w ^ 2 * (V₁.b₂ + 12 * r) ∧ V₂.b₄ = w ^ 4 * (V₁.b₄ + r * V₁.b₂ + 6 * r ^ 2) ∧
    V₂.b₆ = w ^ 6 * (V₁.b₆ + 2 * r * V₁.b₄ + r ^ 2 * V₁.b₂ + 4 * r ^ 3) := by
  have i := IsFractionRing.injective R K
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.b₂ h
  have h4 := congrArg WeierstrassCurve.b₄ h
  have h5 := congrArg WeierstrassCurve.b₆ h
  simp only [baseChange, variableChange_a₁, variableChange_a₂, variableChange_b₂, variableChange_b₄,
    variableChange_b₆, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆, ← hw, ← hr, ← hs] at h1 h2 h3 h4 h5
  have m : ∀ x y : R, algebraMap R K x = algebraMap R K y → x = y := fun _ _ e => i e
  refine ⟨m _ _ ?_, m _ _ ?_, m _ _ ?_, m _ _ ?_, m _ _ ?_⟩ <;>
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] <;> first | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | exact h5.symm

theorem pp_variableChange_eq_C_mul_comp {V₁ V₂ : WeierstrassCurve R} {c : VariableChange K} (h : c • V₁.baseChange K = V₂.baseChange K)
    {u w r s : R} (huw : u * w = 1) (hw : algebraMap R K w = ((c.u⁻¹ : Kˣ) : K)) (hr : algebraMap R K r = c.r)
    (hs : algebraMap R K s = c.s) : pp V₂ = C (w ^ 6) * (pp V₁).comp (C u * X + C s) := by
  obtain ⟨e4, -⟩ := rel_coef h hw
  obtain ⟨e1, e2, e3, e5, e6⟩ := rel_coef2 h hw hr hs
  have k4 : V₁.c₄ = V₁.b₂ ^ 2 - 24 * V₁.b₄ := rfl
  unfold pp
  rw [← quad_comp]
  have A : V₂.c₄ = w ^ 6 * V₁.c₄ * u ^ 2 := by
    rw [e4]; linear_combination (-w ^ 4 * V₁.c₄ * (u * w + 1)) * huw
  have B : V₂.a₁ * V₂.c₄ = w ^ 6 * (2 * V₁.c₄ * u * s + V₁.a₁ * V₁.c₄ * u) := by
    rw [e1, e4]; linear_combination (-w ^ 5 * V₁.c₄ * (2 * s + V₁.a₁)) * huw
  have D : 54 * V₂.b₆ - 3 * V₂.b₂ * V₂.b₄ + V₂.a₂ * V₂.c₄ =
      w ^ 6 * (54 * V₁.b₆ - 3 * V₁.b₂ * V₁.b₄ + V₁.a₂ * V₁.c₄ - V₁.c₄ * s ^ 2 - V₁.a₁ * V₁.c₄ * s) := by
    rw [e6, e3, e5, e2, e4]
    linear_combination (3 * r * w ^ 6) * k4
  rw [B, D, A]

variable [IsDiscreteValuationRing R]

def Spl (V : WeierstrassCurve R) : Prop := ((pp V).map (algebraMap R (ResidueField R))).Splits

theorem spl_fwd {V₁ V₂ : WeierstrassCurve R} {c : VariableChange K} (h : c • V₁.baseChange K = V₂.baseChange K)
    {u w : R} (huw : u * w = 1) (hw : algebraMap R K w = ((c.u⁻¹ : Kˣ) : K))
    (h4 : IsUnit V₁.c₄) (hS : Spl V₁) : Spl V₂ := by
  have f1 := congrArg WeierstrassCurve.a₂ h
  have f2 := congrArg WeierstrassCurve.b₂ h
  have f3 := congrArg WeierstrassCurve.b₄ h
  have f4 := congrArg WeierstrassCurve.b₆ h
  simp only [baseChange, variableChange_a₂, variableChange_b₂, variableChange_b₄,
    variableChange_b₆, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆, ← hw] at f1 f2 f3 f4
  have huw' : algebraMap R K u * algebraMap R K w = 1 := by rw [← map_mul, huw, map_one]
  have uw6 : algebraMap R K u ^ 6 * algebraMap R K w ^ 6 = 1 := by rw [← mul_pow, huw', one_pow]
  have uw2 : algebraMap R K u ^ 2 * algebraMap R K w ^ 2 = 1 := by rw [← mul_pow, huw', one_pow]
  have k4 : algebraMap R K V₁.c₄ = algebraMap R K V₁.b₂ ^ 2 - 24 * algebraMap R K V₁.b₄ := by
    rw [show V₁.c₄ = V₁.b₂ ^ 2 - 24 * V₁.b₄ from rfl]; simp only [map_sub, map_mul, map_pow, map_ofNat]
  obtain ⟨d, hd⟩ := h4.exists_left_inv
  have hd' : algebraMap R K d * algebraMap R K V₁.c₄ = 1 := by rw [← map_mul, hd, map_one]
  obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R K r = c.r := by
    refine ⟨d * (18 * V₁.b₆ - V₁.b₂ * V₁.b₄ - u ^ 6 * (18 * V₂.b₆ - V₂.b₂ * V₂.b₄)), ?_⟩
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    rw [← f2, ← f3, ← f4]
    exact r_id _ _ _ _ _ _ _ _ uw6 k4 hd'
  obtain ⟨s, hs⟩ : ∃ s : R, algebraMap R K s = c.s := by
    refine IsIntegrallyClosed.isIntegral_iff.1 ⟨X ^ 2 + C V₁.a₁ * X + C (u ^ 2 * V₂.a₂ - V₁.a₂ - 3 * r),
      by monicity!, ?_⟩
    rw [eval₂_add, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [hr, ← f1]
    linear_combination (algebraMap R K V₁.a₂ - c.s * algebraMap R K V₁.a₁ + 3 * c.r - c.s ^ 2) * uw2
  rw [Spl, pp_variableChange_eq_C_mul_comp h huw hw hr hs, Polynomial.map_mul, Polynomial.map_comp]
  have hu0 : algebraMap R (ResidueField R) u ≠ 0 :=
    ((IsUnit.of_mul_eq_one _ huw).map (algebraMap R (ResidueField R))).ne_zero
  simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
  refine (Splits.C _).mul (Splits.comp_of_natDegree_le_one_of_invertible ?_ natDegree_linear_le
    (invertibleOfNonzero (by rw [leadingCoeff_linear hu0]; exact hu0)))
  exact hS

theorem rel_iff {V₁ V₂ : WeierstrassCurve R} {c : VariableChange K} (h : c • V₁.baseChange K = V₂.baseChange K)
    {u w : R} (huw : u * w = 1) (hu : algebraMap R K u = c.u) (hw : algebraMap R K w = ((c.u⁻¹ : Kˣ) : K)) :
    (IsUnit V₁.Δ ↔ IsUnit V₂.Δ) ∧ (IsUnit V₁.c₄ ↔ IsUnit V₂.c₄) ∧ (IsUnit V₁.c₄ → (Spl V₁ ↔ Spl V₂)) := by
  obtain ⟨e4, eD⟩ := rel_coef h hw
  have hwu : IsUnit w := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact huw)
  have h' : c⁻¹ • V₂.baseChange K = V₁.baseChange K := by rw [← h, inv_smul_smul]
  have c4 : IsUnit V₁.c₄ ↔ IsUnit V₂.c₄ := by
    rw [e4, IsUnit.mul_iff]; exact ⟨fun g => ⟨hwu.pow 4, g⟩, fun g => g.2⟩
  refine ⟨by rw [eD, IsUnit.mul_iff]; exact ⟨fun g => ⟨hwu.pow 12, g⟩, fun g => g.2⟩, c4,
    fun g => ⟨spl_fwd h huw hw g, ?_⟩⟩
  exact spl_fwd h' (by rw [mul_comm]; exact huw) (by rw [hu]; simp [VariableChange.inv_def]) (c4.1 g)

open IsDedekindDomain.HeightOneSpectrum in
theorem min_w (W : WeierstrassCurve K) [hW : IsMinimal R W] (hΔ : W.Δ ≠ 0) (c : VariableChange K)
    (hc : IsIntegral R (c • W)) : ∃ w : R, algebraMap R K w = ((c.u⁻¹ : Kˣ) : K) := by
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  have hm := hW.val_Δ_maximal
  have hle : valuation_Δ_aux R (c • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R (c • W)) (valuation_Δ_aux R ((1 : VariableChange K) • W)) with g | g
    · exact g
    · exact hm.2 hc g
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow] at hle
  have h0 : 0 < (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hΔ)
  have h1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K ((c.u⁻¹ : Kˣ) : K) ^ 12 ≤ 1 :=
    le_of_mul_le_mul_right (by rwa [one_mul]) h0
  by_contra g
  exact absurd h1 (not_le.2 (one_lt_pow₀ (not_le.1 g) (by norm_num)))

theorem hasMultiplicativeReduction_iff_integralModel (W : WeierstrassCurve K) [hW : IsMinimal R W] :
    W.HasMultiplicativeReduction R ↔ ¬ IsUnit (integralModel R W).Δ ∧ IsUnit (integralModel R W).c₄ := by
  have a : ∀ x : R, (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K x) < 1 ↔ ¬ IsUnit x := fun x => by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact IsLocalRing.mem_maximalIdeal x
  have b : ∀ x : R, (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K x) = 1 ↔ IsUnit x := fun x => by
    rw [← not_iff_not, ← a]
    have := IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal R) x
    exact ⟨fun g => lt_of_le_of_ne this g, fun g => g.ne⟩
  rw [hasMultiplicativeReduction_iff, ← integralModel_Δ_eq R W, ← integralModel_c₄_eq R W, a, b]
  simp [hW]

theorem hs_iff (W : WeierstrassCurve K) [hW : IsMinimal R W] :
    W.HasSplitMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R ∧ Spl (integralModel R W) := by
  rw [hasSplitMultiplicativeReduction_iff]; exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

section
variable {R' K' : Type*} [CommRing R'] [Field K'] [Algebra R' K'] [IsDomain R'] [IsFractionRing R' K']
  [IsDiscreteValuationRing R']

theorem pp_map_ringEquiv (φ : R ≃+* R') (V : WeierstrassCurve R) : pp (V.map (φ : R →+* R')) = (pp V).map (φ : R →+* R') := by
  have h54 : φ 54 = 54 := map_ofNat φ 54
  have h3 : φ 3 = 3 := map_ofNat φ 3
  simp [pp, map_c₄, map_b₂, map_b₄, map_b₆, map_a₁, map_a₂, Polynomial.map_sub, h54, h3]

theorem spl_map (φ : R ≃+* R') (V : WeierstrassCurve R) (h : Spl V) : Spl (V.map (φ : R →+* R')) := by
  let r := ResidueField.mapEquiv φ
  have e : (algebraMap R' (ResidueField R')).comp (φ : R →+* R') =
      (r : ResidueField R →+* ResidueField R').comp (algebraMap R (ResidueField R)) := rfl
  rw [Spl, pp_map_ringEquiv, Polynomial.map_map, e, ← Polynomial.map_map]
  exact Splits.map h _

theorem spl_map_iff (φ : R ≃+* R') (V : WeierstrassCurve R) : Spl (V.map (φ : R →+* R')) ↔ Spl V := by
  refine ⟨fun h => ?_, spl_map φ V⟩
  have := spl_map φ.symm _ h
  rwa [WeierstrassCurve.map_map, show ((φ.symm : R' →+* R).comp (φ : R →+* R')) = RingHom.id R from RingHom.ext (by simp), WeierstrassCurve.map_id] at this

theorem red_tr (φ : R ≃+* R') (d : K ≃+* K') (hd : ∀ x, d (algebraMap R K x) = algebraMap R' K' (φ x))
    (W₁ : WeierstrassCurve K) (W₂ : WeierstrassCurve K') [IsMinimal R W₁] [IsMinimal R' W₂] (hΔ : W₁.Δ ≠ 0)
    (c : VariableChange K') (hc : c • W₁.map (d : K →+* K') = W₂) :
    (W₁.HasMultiplicativeReduction R ↔ W₂.HasMultiplicativeReduction R') ∧
      (W₁.HasSplitMultiplicativeReduction R ↔ W₂.HasSplitMultiplicativeReduction R') := by
  set V₁ := integralModel R W₁ with hV₁
  set V₂ := integralModel R' W₂ with hV₂
  have b1 : V₁.baseChange K = W₁ := baseChange_integralModel_eq R W₁
  have b2 : V₂.baseChange K' = W₂ := baseChange_integralModel_eq R' W₂
  have hX : (V₁.map (φ : R →+* R')).baseChange K' = W₁.map (d : K →+* K') := by
    rw [← b1]
    simp only [baseChange, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext fun x => (hd x).symm
  have hY : (V₂.map (φ.symm : R' →+* R)).baseChange K = W₂.map (d.symm : K' →+* K) := by
    rw [← b2]
    simp only [baseChange, WeierstrassCurve.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    show algebraMap R K (φ.symm x) = d.symm (algebraMap R' K' x)
    exact (d.symm_apply_eq.2 (by rw [hd]; simp)).symm
  have hΔ₂ : W₂.Δ ≠ 0 := by
    rw [← hc, variableChange_Δ, map_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (by simpa using hΔ)
  obtain ⟨u, hu⟩ : ∃ u : R', algebraMap R' K' u = c.u := by
    have := min_w (R := R') W₂ hΔ₂ c⁻¹ ⟨V₁.map (φ : R →+* R'), by rw [hX, ← hc, inv_smul_smul]⟩
    simpa [VariableChange.inv_def] using this
  obtain ⟨w, hw⟩ : ∃ w : R', algebraMap R' K' w = ((c.u⁻¹ : K'ˣ) : K') := by
    have e : c.map (d.symm : K' →+* K) • W₁ = W₂.map (d.symm : K' →+* K) := by
      have e' := WeierstrassCurve.map_variableChange (C := c) (W := W₁.map (d : K →+* K')) (d.symm : K' →+* K)
      rw [hc, WeierstrassCurve.map_map, show ((d.symm : K' →+* K).comp (d : K →+* K')) = RingHom.id K from RingHom.ext (by simp),
        WeierstrassCurve.map_id] at e'
      exact e'
    obtain ⟨w, hw⟩ := min_w (R := R) W₁ hΔ (c.map (d.symm : K' →+* K)) ⟨V₂.map (φ.symm : R' →+* R), by rw [hY, e]⟩
    refine ⟨φ w, ?_⟩
    rw [← hd, hw]
    simp [VariableChange.map]
  have huw : u * w = 1 := IsFractionRing.injective R' K' (by rw [map_mul, hu, hw, map_one]; simp)
  obtain ⟨gΔ, g4, gS⟩ := rel_iff (K := K') (V₁ := V₁.map (φ : R →+* R')) (V₂ := V₂) (c := c)
    (by rw [hX, hc, b2]) huw hu hw
  have mΔ : IsUnit (V₁.map (φ : R →+* R')).Δ ↔ IsUnit V₁.Δ := by
    rw [map_Δ]; exact MulEquiv.isUnit_map (φ : R ≃* R')
  have m4 : IsUnit (V₁.map (φ : R →+* R')).c₄ ↔ IsUnit V₁.c₄ := by
    rw [map_c₄]; exact MulEquiv.isUnit_map (φ : R ≃* R')
  have hM : W₁.HasMultiplicativeReduction R ↔ W₂.HasMultiplicativeReduction R' := by
    rw [hasMultiplicativeReduction_iff_integralModel, hasMultiplicativeReduction_iff_integralModel, ← hV₁, ← hV₂, ← gΔ, ← g4, mΔ, m4]
  refine ⟨hM, ?_⟩
  rw [hs_iff, hs_iff, ← hV₁, ← hV₂, ← hM]
  refine and_congr_right fun g => ?_
  rw [← spl_map_iff φ V₁]
  exact gS (m4.2 ((hasMultiplicativeReduction_iff_integralModel W₁).1 g).2)
end

end
end TotallyRealModularity.Zz
end
end
section
open NumberField Complex Filter Topology ArithmeticFunction LSeries Finset
noncomputable section
namespace TotallyRealModularity.HasseWeilCompletedLFunction
open HasseBoundPowerSeries
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)

lemma gammaC_pow (n : ℕ) (s : ℂ) : Gammaℂ s ^ n = 2 ^ n * EllipticCompletedLFunction.gammaFactor n s := by
  rw [EllipticCompletedLFunction.gammaFactor, Gammaℂ_def, ← mul_pow]; congr 1; ring

lemma extends_offPoles {A : ℝ} (hA : 0 < A) {n : ℕ} {L Lc : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hLc : Differentiable ℂ Lc) (h : ∀ s : ℂ, 3 / 2 < s.re → Lc s = EllipticCompletedLFunction.completed A n L s) {s : ℂ}
    (hs : EllipticCompletedLFunction.OffPoles s) : Lc s = EllipticCompletedLFunction.completed A n L s := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have e : (fun s => Lc s * (Gamma s)⁻¹ ^ n) =
      fun s => (A : ℂ) ^ (s / 2) * ((2 * (Real.pi : ℂ)) ^ (-s)) ^ n * L s := by
    have hG : Differentiable ℂ fun s => (Gamma s)⁻¹ ^ n := by
      have := differentiable_one_div_Gamma
      fun_prop
    refine EllipticCompletedLFunction.entire_eq_of_halfPlane (hLc.mul hG)
      (((differentiable_id.div_const 2).const_cpow (.inl hA0)).mul
        ((differentiable_id.neg.const_cpow (.inl hp)).pow n) |>.mul hL) fun z hz => ?_
    have hg : Gamma z ≠ 0 := Gamma_ne_zero (EllipticCompletedLFunction.offPoles_of_re_pos (by linarith))
    have k : ((2 * (Real.pi : ℂ)) ^ (-z) * Gamma z) ^ n * (Gamma z)⁻¹ ^ n =
        ((2 * (Real.pi : ℂ)) ^ (-z)) ^ n := by
      rw [← mul_pow, mul_assoc, mul_inv_cancel₀ hg, mul_one]
    simp only [h z hz, EllipticCompletedLFunction.completed, EllipticCompletedLFunction.gammaFactor]
    linear_combination ((A : ℂ) ^ (z / 2) * L z) * k
  have this := congrFun e s
  have k2 : Gamma s ^ n * (Gamma s)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Gamma_ne_zero hs), one_pow]
  simp only [EllipticCompletedLFunction.completed, EllipticCompletedLFunction.gammaFactor, mul_pow] at this ⊢
  linear_combination (Gamma s ^ n) * this - Lc s * k2

theorem completion_of {A : ℝ} {w : ℂ} {L Lc : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hLc : Differentiable ℂ Lc) (hA : 0 < A)
    (hC : ∀ s : ℂ, 0 < s.re → Lc s = (A : ℂ) ^ (s / 2) * Gammaℂ s ^ Module.finrank ℚ F * L s)
    (hFE : ∀ s, Lc (2 - s) = w * Lc s) :
    EllipticCompletedLFunction.IsCompletion A (Module.finrank ℚ F) w L
      (fun s => (2 ^ Module.finrank ℚ F : ℂ)⁻¹ * Lc s) := by
  have h2 : (2 ^ Module.finrank ℚ F : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hd : Differentiable ℂ fun s => (2 ^ Module.finrank ℚ F : ℂ)⁻¹ * Lc s := hLc.const_mul _
  refine ⟨hd, fun s hs => extends_offPoles hA hL hd (fun z hz => ?_) hs, fun s => ?_⟩
  · rw [hC z (by linarith), gammaC_pow, EllipticCompletedLFunction.completed]
    field_simp
  · have := hFE (2 - s)
    rw [sub_sub_cancel] at this
    simp only
    rw [this]; ring

lemma card_point_le {k : Type*} [Field k] [Finite k] (C : WeierstrassCurve k) :
    Nat.card C.toAffine.Point ≤ Nat.card k ^ 2 + 1 := by
  let f : C.toAffine.Point → Option (k × k) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
    · rfl
    · simp [f] at e
    · simp [f] at e
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
  have := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option, Nat.card_prod] at this
  nlinarith

lemma roots_bd {x r α β : ℂ} (h1 : α + β = x) (h2 : α * β = r) : ‖α‖ ≤ ‖x‖ + ‖r‖ + 1 := by
  have e : α ^ 2 = x * α - r := by rw [← h1, ← h2]; ring
  have n : ‖α‖ ^ 2 ≤ ‖x‖ * ‖α‖ + ‖r‖ := by
    rw [← norm_pow, e, ← norm_mul]; exact norm_sub_le _ _
  by_contra c
  nlinarith [norm_nonneg α, norm_nonneg x, norm_nonneg r]

lemma roots_ex (x r : ℂ) : ∃ α β : ℂ, α + β = x ∧ α * β = r := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4 * r) (n := 2) two_pos
  exact ⟨(x + d) / 2, (x - d) / 2, by ring, by linear_combination (-1 / 4) * hd⟩

lemma a_bd (v : Pl F) : |(a W v : ℝ)| ≤ (q v : ℝ) ^ 2 + 1 := by
  have hq := q2 v
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [cq]; omega)
  have hc := card_point_le ((minEq W v).reduction (v.adicCompletionIntegers F))
  rw [cq] at hc
  have hc' : (Nat.card ((minEq W v).reduction (v.adicCompletionIntegers F)).toAffine.Point : ℝ) ≤
      (q v : ℝ) ^ 2 + 1 := by exact_mod_cast hc
  have h2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ Nat.card ((minEq W v).reduction (v.adicCompletionIntegers F)).toAffine.Point :=
    Nat.cast_nonneg _
  simp only [a]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

lemma exists_localFactor_roots_norm_le (v : Pl F) : ∃ α β : ℂ, (ps W v).map (Int.castRingHom ℂ) = geo α * geo β ∧
    ‖α‖ ≤ 2 * (q v : ℝ) ^ 2 ∧ ‖β‖ ≤ 2 * (q v : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ q v := by exact_mod_cast q2 v
  by_cases g : Good W v
  · obtain ⟨α, β, e1, e2⟩ := roots_ex (a W v : ℂ) (q v : ℂ)
    have hb : ‖(a W v : ℂ)‖ + ‖(q v : ℂ)‖ + 1 ≤ 2 * (q v : ℝ) ^ 2 := by
      have := a_bd W v
      rw [Complex.norm_natCast, Complex.norm_intCast]
      nlinarith
    refine ⟨α, β, ?_, (roots_bd e1 e2).trans hb,
      (roots_bd ((add_comm _ _).trans e1) ((mul_comm _ _).trans e2)).trans hb⟩
    unfold ps WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
    split_ifs with g0 g1 g2
    · rw [cq]
      exact map_inv (a W v) (q v) (by simpa using e1) (by simpa using e2)
    all_goals exact (g0 g).elim
  · obtain ⟨α, β, e, h1, h3, -, -⟩ := loc W v fun h => (g h).elim
    have hs : √(q v : ℝ) ≤ 2 * (q v : ℝ) ^ 2 := by
      have : √(q v : ℝ) ≤ q v := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      nlinarith
    exact ⟨α, β, e, h1.trans hs, h3.trans hs⟩

lemma euler_coeff {α β : Pl F → ℂ} (h : ∀ v, (ps W v).map (Int.castRingHom ℂ) = geo (α v) * geo (β v))
    (n : ℕ) : ∀ᶠ T in atTop, (∏ v ∈ T, (ofPowerSeries (q v) (geo (α v)) *
      ofPowerSeries (q v) (geo (β v)) : ComplexArithmeticFunction)) n = (W.LFunction : ComplexArithmeticFunction) n := by
  have : Northcott (q : Pl F → ℕ) := ⟨fun b => (Ideal.finite_setOfPred_absNorm_le b).preimage
    (f := fun v : Pl F => v.asIdeal) fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  filter_upwards [tendsTo_eulerProduct_ofPowerSeries q (ps W)
    (fun v => by simp [ps, WeierstrassCurve.localPowerSeries]) n] with T hT
  rw [intCoe_apply, LFunction_eq_eulerProduct, ← hT, ← intCoe_apply, coe_prod]
  simp only [coe_ps (Nat.lt_of_succ_le (q2 _)), h, map_mul]

lemma summable_five : LSeriesSummable ((↑) ∘ W.LFunction) 5 := by
  choose α β h ha hb using exists_localFactor_roots_norm_le W
  have hq' : ∀ v : Pl F, (2 : ℝ) ≤ q v := fun v => by exact_mod_cast q2 v
  let ρ : Pl F → ℝ := fun v => 2 * (q v : ℝ) ^ (-3 : ℝ)
  have e3 : ∀ v : Pl F, (q v : ℝ) ^ (-3 : ℝ) = ((q v : ℝ) ^ 3)⁻¹ := fun v => by
    rw [Real.rpow_neg (by linarith [hq' v])]; norm_cast
  have r1 : ∀ v, ρ v ≤ 1 / 2 := fun v => by
    have : ((q v : ℝ) ^ 3)⁻¹ ≤ (2 ^ 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by gcongr; exact hq' v)
    simp only [ρ, e3]
    norm_num at this ⊢
    linarith
  have r2 : ∀ v (x : ℂ), ‖x‖ ≤ 2 * (q v : ℝ) ^ 2 → ‖x * (q v : ℂ) ^ (-(5 : ℂ))‖ ≤ ρ v := fun v x hx => by
    have hp : (0 : ℝ) < q v := by linarith [hq' v]
    rw [norm_mul, nq]
    refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq ?_
    have : (5 : ℂ).re = 5 := by norm_num
    simp only [ρ, this]
    rw [e3, Real.rpow_neg hp.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have r3 : Summable ρ := ((DirichletSeriesPositivity.ideal_summable F (s := 3) (by norm_num)).comp_injective
    (i := fun v : Pl F => v.asIdeal) fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h).mul_left 2
  have hq : ∀ v : Pl F, 1 < q v := q2
  have ba := fun v => bd_geo (s := 5) (hq v) (r2 v _ (ha v)) (r1 v)
  have bb := fun v => bd_geo (s := 5) (hq v) (r2 v _ (hb v)) (r1 v)
  have hF : ∀ v, Bd 5 (ofPowerSeries (q v) (geo (α v)) * ofPowerSeries (q v) (geo (β v)) - 1)
      (6 * ρ v) := fun v => ((ba v).mul_sub (bb v)).mono (by nlinarith [r1 v, (ba v).nn])
  have hu : Summable fun v => 6 * ρ v := r3.mul_left 6
  have hB : Bd 5 (W.LFunction : ComplexArithmeticFunction) (Real.exp (∑' v, 6 * ρ v)) := fun A => by
    obtain ⟨T, hT⟩ := ((eventually_all_finset A).2 fun n _ => euler_coeff W h n).exists
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) (((bd_prod hF T).of_sub.mono ?_) A)
    · simp only [term, hT n hn]
    · simpa using hu.sum_le_tsum T fun v _ => (hF v).nn
  exact hB.sm

lemma coeff_one : W.LFunction 1 = 1 := by
  classical
  have : Northcott (q : Pl F → ℕ) := ⟨fun b => (Ideal.finite_setOfPred_absNorm_le b).preimage
    (f := fun v : Pl F => v.asIdeal) fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  obtain ⟨T, hT⟩ := (tendsTo_eulerProduct_ofPowerSeries q (ps W)
    (fun v => by simp [ps, WeierstrassCurve.localPowerSeries]) 1).exists
  rw [LFunction_eq_eulerProduct, ← hT]
  clear hT
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [prod_insert hv, ArithmeticFunction.mul_apply_one, ofPowerSeries_apply_one, ih]
    simp [ps, WeierstrassCurve.localPowerSeries]

theorem summable_of_entire {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (h : ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s := by
  by_contra hn
  set f : ℕ → ℂ := (↑) ∘ W.LFunction with hf
  have z : ∀ z : ℂ, 3 / 2 < z.re → z.re < s.re → L z = 0 := fun z h1 h2 => by
    rw [h z h1]
    exact LSeries.eq_zero_of_not_LSeriesSummable _ _ fun c => hn (c.of_re_le_re h2.le)
  have hz : L = 0 := by
    have hfa : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.analyticAt z
    have hga : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun z _ => analyticAt_const
    have ho : IsOpen {z : ℂ | 3 / 2 < z.re ∧ z.re < s.re} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    refine hfa.eq_of_eventuallyEq hga (z₀ := (((3 / 2 + s.re) / 2 : ℝ) : ℂ)) ?_
    filter_upwards [ho.mem_nhds (show _ ∈ {z : ℂ | 3 / 2 < z.re ∧ z.re < s.re} by
      simp only [Set.mem_ofPred_eq, ofReal_re]; constructor <;> linarith)] with w hw
    exact z w hw.1 hw.2
  have ev : (fun x : ℝ => LSeries f x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop 2] with x hx
    have := h x (by simp only [ofReal_re]; linarith)
    rw [hz] at this
    exact this.symm
  rcases LSeries_eventually_eq_zero_iff'.1 ev with h1 | h1
  · have := h1 1 one_ne_zero
    simp [hf, coeff_one] at this
  · have := (summable_five W).abscissaOfAbsConv_le
    rw [h1] at this
    simp at this

end TotallyRealModularity.HasseWeilCompletedLFunction

namespace TotallyRealModularity

theorem hasseWeil_textbook_of_main (h : HasseWeilTotallyReal) : EllipticCompletedLFunction.Main := by
  intro F _ _ _ E _
  obtain ⟨L, Lc, A, w, hL, hLc, hA, hw, hLS, hC, hFE⟩ := h F E
  exact ⟨L, ⟨hL, fun s hs => ⟨HasseWeilCompletedLFunction.summable_of_entire E hL hLS hs, hLS s hs⟩⟩, A, w, _, hA, hw,
    HasseWeilCompletedLFunction.completion_of hL hLc hA hC hFE⟩

end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity
def WeightTwoFunctionalEquation : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π : Cusp k (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π → π.IsCC (Hecke.one k) →
  ∃ (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
    ∀ s, Λ (1 - s) = w * Λ s
def IsJIntegralAt (W : WeierstrassCurve Qb) (P : Ideal Zb) : Prop := ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P → W.c₄ ^ 3 / W.Δ ∈ O
def PotentiallyGoodReduction : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb), EllipticTateModule.IsEllipticCurveOver k W → P.IsMaximal → IsJIntegralAt W P →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver k N ∧ ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → Ine P ⊓ Gal K ≤ Gal N →
    ∃ a, EllipticTateModule.GoodAt K W P a
def NeronOggShafarevichPotentiallyGood : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]) (P : Ideal Zb),
  EllipticTateModule.IsEllipticCurveOver k W → EllipticTateModule.Tate k W e ρ → P.IsMaximal → (l : Zb) ∉ P → IsJIntegralAt W P → Unram k P ρ → ∃ a, EllipticTateModule.GoodAt k W P a
def TotallyRealFieldWithFrobenius : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (P : Ideal Zb) (g : G) (N : Fld) (d : ℕ), P.IsMaximal →
  IsFrob k P g → FiniteDimensional ℚ N → GalOver k N → 0 < d → ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧
    IsTotallyReal K ∧ IsFrob K P (g ^ d) ∧ GaloisComparison.qq K P = GaloisComparison.qq k P ^ d ∧ Ine P ⊓ Gal K ≤ Gal N
def LocalFactorIntegralJ : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)),
  QuaternionJacquetLanglands.IsWeightTwo π → (∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) → ∀ v, IsJIntegralAt₂ W v → ¬ Good W v →
    ¬ (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) ∧ ∀ s, ParameterLFactorInv (Cusp.par (ptV k v) π) s = 1
def LocZOf : Prop := ModularityTotallyRealSubfields → TotallyRealAndCMFunctoriality.FunctorialityTheorems → TotallyRealFieldWithFrobenius → PotentiallyGoodReduction → NeronOggShafarevichPotentiallyGood → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.MinimalModelComparison → LocalFactorIntegralJ
def HasseWeilIntegralJAssembly : Prop := ModularityTotallyRealSubfields → WeightTwoFunctionalEquation → LocalFactorIntegralJ → CentralCharacterFromSatake → GoodModelsExist → GTr → RamanujanSelberg.Tr → RamanujanSelberg.Mod → HasseWeilPotentiallyGoodReduction
end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big Lrg)
noncomputable section
namespace TotallyRealModularity
def StU : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → Lrg C l (K ⊔ E₀) → IsAuxiliaryLevelSet l K E₀ U → Lev U π → IsRep (Gal K) R →
  Big (K ⊔ E₀) (red R) → (∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1) →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → P ∉ U → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)) →
  (∃ P hP, P ∉ U ∧ (l : Zb) ∉ P ∧ ¬ loc K P ≤ Gal E₀ ∧ Sph π P ∧ (hp2 π P hP).coeff 1 ≠ 0) →
  ∀ P ∈ U, ∀ hP : P.IsMaximal, (Sph π P → Unram K P R) ∧ ∀ c : ℂ, RamanujanSelberg.IsUOperatorEigenvalue (π.loc (pt K P hP).v) 1 c →
    ∃ c₀ : Ol l, ι (c₀ : Ql l) = c ∧ ‖(c₀ : Ql l) - 1‖ < 1
def TotallyRealFieldWithFrobeniusPower : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (P : Ideal Zb) (g : G) (N : Fld) (d : ℕ), P.IsMaximal →
  g ∈ Gal k → (∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) → FiniteDimensional ℚ N → GalOver k N → 0 < d →
  ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧ IsTotallyReal K ∧ IsFrob K P g ∧ GaloisComparison.qq K P = GaloisComparison.qq k P ^ d ∧
    Ine P ⊓ Gal K ≤ Gal N
def LocZOf' : Prop := ModularityTotallyRealSubfields → TotallyRealAndCMFunctoriality.FunctorialityTheorems → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → RamanujanSelberg.UnramifiedParameterRestriction₂ → RamanujanSelberg.UnramifiedParameterSatakeMatch → TotallyRealFieldWithFrobeniusPower → PotentiallyGoodReduction → NeronOggShafarevichPotentiallyGood → EllipticTateModule.T.TateModuleExistence →
  EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.MinimalModelComparison → LocalFactorIntegralJ
def SteinbergIwahoriEigenvector : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → Lrg C l (K ⊔ E₀) → IsAuxiliaryLevelSet l K E₀ U → Lev U π → IsRep (Gal K) R →
  Big (K ⊔ E₀) (red R) → (∀ P ∈ U, ∀ g ∈ loc K P, red R g = 1) →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → P ∉ U → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)) →
  (∃ P hP, P ∉ U ∧ (l : Zb) ∉ P ∧ ¬ loc K P ≤ Gal E₀ ∧ Sph π P ∧ (hp2 π P hP).coeff 1 ≠ 0) →
  ∀ P ∈ U, ∀ hP : P.IsMaximal, (Sph π P → Unram K P R) ∧ ∀ (c : ℂ) ϖ y, TameTaylorWilesSystems.Unif ϖ → y ≠ 0 →
    y ∈ TameTaylorWilesSystems.Iso (π.loc (pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) 1 →
    TameTaylorWilesSystems.hkR (π.loc (pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = c • y →
    ∃ c₀ : Ol l, ι (c₀ : Ql l) = c ∧ ‖(c₀ : Ql l) - 1‖ < 1
end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity
def OddOrderPrimesChebotarev : Prop := ∀ (q : ℕ) (N : Fld), 1 < q → FiniteDimensional ℚ N → GalOver ⊥ N → ∃ (N' : Fld) (σ : G), N ≤ N' ∧
  FiniteDimensional ℚ N' ∧ GalOver ⊥ N' ∧ σ ∈ Gal N ∧ ∀ (l : ℕ) (P : Ideal Zb) (φ : G), l.Prime → ¬ l ∣ 2 * q →
    P.IsMaximal → (l : Zb) ∈ P → IsFrob ⊥ P φ → σ⁻¹ * φ ∈ Gal N' → Odd (orderOf (q : ZMod (l ^ 2)))
def TateModuleNonIntegralJ : Prop := ∀ (k : Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic] (P : Ideal Zb) (hP : P.IsMaximal),
  ¬ IsJIntegralAt₂ W (pl k P hP) → ∃ δ : G → ℤˣ, (∀ g ∈ loc k P, ∀ h ∈ loc k P, δ (g * h) = δ g * δ h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc k P ⊓ Gal N, δ g = 1) ∧
    ((minEq W (pl k P hP)).HasSplitMultiplicativeReduction ((pl k P hP).adicCompletionIntegers k) ↔
      ∀ g ∈ loc k P, δ g = 1) ∧
    ((minEq W (pl k P hP)).HasMultiplicativeReduction ((pl k P hP).adicCompletionIntegers k) ↔
      ∀ g ∈ Ine P ⊓ Gal k, δ g = 1) ∧
    ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
      (∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0 ∧
        (X * ρ g * X⁻¹).val 0 0 = (δ g : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) ∧ (X * ρ g * X⁻¹).val 1 1 = (δ g : ℤ_[l])) ∧
      ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∃ g ∈ Ine P ⊓ Gal K, ρ g ≠ 1
def LocalFactorNonIntegralJ : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)),
  QuaternionJacquetLanglands.IsWeightTwo π → (∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) → ∀ v, ¬ IsJIntegralAt₂ W v → ∀ s,
    ParameterLFactorInv (Cusp.par (ptV k v) π) s =
      (if (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers k) then 1 - (q v : ℂ) ^ (-(s + 1 / 2))
       else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) then 1 + (q v : ℂ) ^ (-(s + 1 / 2))
       else 1)
def LocMOf : Prop := ModularityTotallyRealSubfields → TotallyRealAndCMFunctoriality.FunctorialityTheorems → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → RamanujanSelberg.UnramifiedParameterRestriction₂ → RamanujanSelberg.UnramifiedParameterSatakeMatch → TotallyRealFieldWithFrobeniusPower → TateModuleNonIntegralJ → SteinbergIwahoriEigenvector → MoretBaillyTheory.T.BigImageChebotarev →
  OddOrderPrimesChebotarev → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.MinimalModelComparison → LocalFactorNonIntegralJ
def HasseWeilAssembly : Prop := ModularityTotallyRealSubfields → WeightTwoFunctionalEquation → LocalFactorIntegralJ → LocalFactorNonIntegralJ → CentralCharacterFromSatake → GoodModelsExist → GTr → RamanujanSelberg.Tr → RamanujanSelberg.Mod → RamanujanSelberg.UnramifiedParameterSatakeMatch → ModularityAndHasseBound → HasseWeilTotallyReal
end TotallyRealModularity
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity

theorem oddOrderPrimesChebotarev_holds : OddOrderPrimesChebotarev := by
  intro q N hq fN hN
  obtain ⟨b, z, a, σ, hσ, e1, e2, e3, e4⟩ := TwoPowerRootsOfUnity.core q hq N fN
  have fz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have fa : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) := IntermediateField.adjoin.finiteDimensional fz
  have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {a}) := IntermediateField.adjoin.finiteDimensional fa
  obtain ⟨N', fN', hle, hn⟩ := exists_normal (N ⊔ (IntermediateField.adjoin ℚ {z} ⊔ IntermediateField.adjoin ℚ {a}))
  have hz : z ∈ N' := hle (le_sup_right (a := N) (le_sup_left (b := IntermediateField.adjoin ℚ {a})
    (IntermediateField.mem_adjoin_simple_self ℚ z)))
  have ha : a ∈ N' := hle (le_sup_right (a := N) (le_sup_right (a := IntermediateField.adjoin ℚ {z})
    (IntermediateField.mem_adjoin_simple_self ℚ a)))
  exact ⟨N', σ, le_sup_left.trans hle, fN', ⟨bot_le, fun g _ => hn g⟩, hσ, fun l P φ hl hd hP hlP hF hφ =>
    TwoPowerRootsOfUnity.odd_of_frob e1 e2 e3 e4 hz ha hl hd hP hlP hF hφ⟩

end TotallyRealModularity

end
end
