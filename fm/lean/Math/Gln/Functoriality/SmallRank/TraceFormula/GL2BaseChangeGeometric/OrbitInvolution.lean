import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitalIntegrals
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.OrbitInvolution
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector wt)
open RegularOrbitalIntegrals (rationalCharValue_unit rationalCharValue_mul₂ rationalCharValue_zero out_rel act_act mu_mul mu_ne mu_norm matrixPart_mk rw_mk cl_mk mk_eta D1_act D2_act)
section alg
variable {F : Type} [Field F] {j : ℕ}
def io (p : X F j) : X F j := mk (mt p)⁻¹ (rw p) (cl p)
def SignedDetPowerFactor (p : X F j) : F := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin j)) : ℤ) : F) * ((mt p)⁻¹).det ^ (j - 1)
theorem pw (γ : Matrix (Fin j) (Fin j) F) (h : γ.det ≠ 0) (a b : ℕ) : γ ^ a * γ⁻¹ ^ (a + b) = γ⁻¹ ^ b := by
  have u : IsUnit γ.det := isUnit_iff_ne_zero.2 h
  have e : γ * γ⁻¹ = 1 := mul_nonsing_inv _ u
  have e' : γ⁻¹ * γ = 1 := nonsing_inv_mul _ u
  have c : Commute γ γ⁻¹ := e.trans e'.symm
  rw [pow_add, ← _root_.mul_assoc, ← c.mul_pow, e, one_pow, _root_.one_mul]
theorem pw' (γ : Matrix (Fin j) (Fin j) F) (h : γ.det ≠ 0) (a b : ℕ) : γ⁻¹ ^ (a + b) * γ ^ a = γ⁻¹ ^ b := by
  have u : IsUnit γ.det := isUnit_iff_ne_zero.2 h
  have e : γ * γ⁻¹ = 1 := mul_nonsing_inv _ u
  have e' : γ⁻¹ * γ = 1 := nonsing_inv_mul _ u
  have c : Commute γ γ⁻¹ := e.trans e'.symm
  rw [add_comm, pow_add, _root_.mul_assoc, ← c.symm.mul_pow, e', one_pow, _root_.mul_one]
theorem rev_add (i : Fin j) : (Fin.revPerm i).val + i.val = j - 1 := by
  have := i.isLt
  simp only [Fin.revPerm_apply, Fin.val_rev]; omega
theorem firstInvariant_involution (p : X F j) (h : (mt p).det ≠ 0) : D1 (io p) = SignedDetPowerFactor p * D1 p := by
  have e : (of fun i : Fin j => rw (io p) ᵥ* mt (io p) ^ i.val) =
      ((of fun i : Fin j => rw p ᵥ* mt p ^ i.val).submatrix Fin.revPerm id) * (mt p)⁻¹ ^ (j - 1) := by
    have e0 : ∀ (f : Fin j → Fin j → F) (M : Matrix (Fin j) (Fin j) F),
        ((of f).submatrix Fin.revPerm id) * M = of fun i => f (Fin.revPerm i) ᵥ* M := fun f M => by
      ext i a; simp [Matrix.mul_apply, vecMul, dotProduct]
    rw [e0]
    ext i a
    simp only [of_apply, vecMul_vecMul]
    rw [← rev_add i, pw _ h]
    rfl
  rw [D1, D1, e, det_mul, det_permute, det_pow, SignedDetPowerFactor]
  ring
theorem secondInvariant_involution (p : X F j) (h : (mt p).det ≠ 0) : D2 (io p) = SignedDetPowerFactor p * D2 p := by
  have e : (of fun i : Fin j => mt (io p) ^ i.val *ᵥ cl (io p)) =
      ((of fun i : Fin j => mt p ^ i.val *ᵥ cl p).submatrix Fin.revPerm id) * ((mt p)⁻¹ ^ (j - 1))ᵀ := by
    have e0 : ∀ (f : Fin j → Fin j → F) (M : Matrix (Fin j) (Fin j) F),
        ((of f).submatrix Fin.revPerm id) * Mᵀ = of fun i => M *ᵥ f (Fin.revPerm i) := fun f M => by
      ext i a; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [e0]
    ext i a
    simp only [of_apply, mulVec_mulVec]
    rw [← rev_add i, pw' _ h]
    rfl
  rw [D2, D2, e, det_mul, det_permute, det_transpose, det_pow, SignedDetPowerFactor]
  ring
theorem signedDetPowerFactor_ne_zero (p : X F j) (h : (mt p).det ≠ 0) : SignedDetPowerFactor p ≠ 0 := by
  have i : ((mt p)⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h
  refine mul_ne_zero ?_ (pow_ne_zero _ i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin j))) with e | e <;> simp [e]
theorem det_orbitInvolution_ne_zero (p : X F j) (h : (mt p).det ≠ 0) : (mt (io p)).det ≠ 0 := by
  show ((mt p)⁻¹).det ≠ 0
  rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h
theorem regular_orbitInvolution (p : X F j) (h : (mt p).det ≠ 0) (r : Reg p) : Reg (io p) := by
  refine ⟨?_, ?_⟩
  · rw [firstInvariant_involution p h]; exact isUnit_iff_ne_zero.2 (mul_ne_zero (signedDetPowerFactor_ne_zero p h) r.1.ne_zero)
  · rw [secondInvariant_involution p h]; exact isUnit_iff_ne_zero.2 (mul_ne_zero (signedDetPowerFactor_ne_zero p h) r.2.ne_zero)
theorem orbitInvolution_orbitInvolution (p : X F j) (h : (mt p).det ≠ 0) : io (io p) = p := by
  show mk (mt p)⁻¹⁻¹ (rw p) (cl p) = p
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 h), mk_eta]
theorem det_act (x : GL (Fin j) F) (p : X F j) : (mt (act x p)).det = (mt p).det := det_units_conj' x _
theorem orbitInvolution_act (x : GL (Fin j) F) (p : X F j) : io (act x p) = act x (io p) := by
  have e : ((x⁻¹).val * mt p * x.val)⁻¹ = (x⁻¹).val * (mt p)⁻¹ * x.val := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, coe_units_inv, nonsing_inv_nonsing_inv _ (isUnits_det_units x), _root_.mul_assoc]
  show mk (((x⁻¹).val * mt p * x.val)⁻¹) (rw p ᵥ* x.val) ((x⁻¹).val *ᵥ cl p) = mk ((x⁻¹).val * (mt p)⁻¹ * x.val) (rw p ᵥ* x.val) ((x⁻¹).val *ᵥ cl p)
  rw [e]
end alg
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def J (o : Orb K j) : Orb K j :=
  if h : (mt o.out.1).det ≠ 0 then Quotient.mk (orb K j) ⟨io o.out.1, regular_orbitInvolution _ h o.out.2⟩ else o
theorem J_rel (o : Orb K j) (h : (mt o.out.1).det ≠ 0) : ∃ y, act y (J o).out.1 = io o.out.1 := by
  rw [J, dif_pos h]
  exact out_rel ⟨io o.out.1, regular_orbitInvolution _ h o.out.2⟩
theorem J_det (o : Orb K j) (h : (mt o.out.1).det ≠ 0) : (mt (J o).out.1).det ≠ 0 := by
  obtain ⟨y, hy⟩ := J_rel o h
  have := det_orbitInvolution_ne_zero _ h
  rwa [← hy, det_act] at this
theorem J_J (o : Orb K j) : J (J o) = o := by
  by_cases h : (mt o.out.1).det ≠ 0
  · have h' := J_det o h
    obtain ⟨y, hy⟩ := J_rel o h
    conv_lhs => rw [J, dif_pos h']
    conv_rhs => rw [← Quotient.out_eq o]
    refine Quotient.sound ⟨y, ?_⟩
    show act y (io _) = _
    rw [← orbitInvolution_act, hy, orbitInvolution_orbitInvolution _ h]
  · have : J o = o := by rw [J, dif_neg h]
    rw [this, this]
theorem rationalCharValue_dual_fst (C : UnitaryIdeleCharacterPair K) (a : K) : rv1 C.dual.χ₁ a = rv1 C.χ₁ a := by
  by_cases h : a = 0
  · simp [h, rationalCharValue_zero]
  rw [rv1, rv1, dif_neg h, dif_neg h]
  exact congrArg _ (eq_inv_of_mul_eq_one_left (C.rat _)).symm
theorem rationalCharValue_dual_snd (C : UnitaryIdeleCharacterPair K) (a : K) : rv1 C.dual.χ₂ a = rv1 C.χ₂ a := by
  by_cases h : a = 0
  · simp [h, rationalCharValue_zero]
  rw [rv1, rv1, dif_neg h, dif_neg h]
  exact congrArg _ (eq_inv_of_mul_eq_one_right (C.rat _)).symm
theorem rationalCharValue_dual_mul_mul (C : UnitaryIdeleCharacterPair K) (P a b : K) (hP : P ≠ 0) :
    rv1 C.dual.χ₁ (P * a) * rv1 C.dual.χ₂ (P * b) = rv1 C.χ₁ a * rv1 C.χ₂ b := by
  have e : rv1 C.χ₁ P * rv1 C.χ₂ P = 1 := by
    rw [rv1, rv1, dif_neg hP, dif_neg hP, ← Units.val_mul, C.rat, Units.val_one]
  rw [rationalCharValue_dual_fst, rationalCharValue_dual_snd, rationalCharValue_mul₂, rationalCharValue_mul₂]
  linear_combination (rv1 C.χ₁ a * rv1 C.χ₂ b) * e
theorem mu_dual (C : UnitaryIdeleCharacterPair K) (x : G K j) : C.dual.mu x = C.mu x := by
  simp only [UnitaryIdeleCharacterPair.mu, UnitaryIdeleCharacterPair.dual, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have := Units.ne_zero (C.χ₁ (adelicDet x))
  have := Units.ne_zero (C.χ₂ (adelicDet x))
  field_simp
def OrbitalIntegrand₂ (C : UnitaryIdeleCharacterPair K) (R : G K j → AdelicRowVector K (Fin j) → AdelicRowVector K (Fin j) → ℂ) (g : G K j) (v w : AdelicRowVector K (Fin j)) (x : G K j) : ℂ :=
  R (x⁻¹ * g * x) (v ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ w) * C.mu x
theorem Ig_conj_eq_mul_mu_inv (C : UnitaryIdeleCharacterPair K) (R : G K j → AdelicRowVector K (Fin j) → AdelicRowVector K (Fin j) → ℂ) (g v w) (r y : G K j) :
    OrbitalIntegrand₂ C R (r⁻¹ * g * r) (v ᵥ* adelicMatrixHom₂ r) (adelicMatrixHom₂ r⁻¹ *ᵥ w) y = OrbitalIntegrand₂ C R g v w (r * y) * (C.mu r)⁻¹ := by
  have := mu_ne C r
  simp only [OrbitalIntegrand₂, _root_.map_mul, mu_mul, _root_.mul_inv_rev, vecMul_vecMul, mulVec_mulVec, _root_.mul_assoc]
  field_simp
def OrbitTerm (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (R : G K j → AdelicRowVector K (Fin j) → AdelicRowVector K (Fin j) → ℂ) (p : X K j) (h : (mt p).det ≠ 0) : ℂ :=
  rv1 C.χ₁ (D1 p) * rv1 C.χ₂ (D2 p) *
    ∫ x, OrbitalIntegrand₂ C R (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h)) (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p)) x ∂μ
theorem adelicVector_vecMul (a : Fin j → K) (M : Matrix (Fin j) (Fin j) K) : RankinSelbergTheory.rv (a ᵥ* M) = RankinSelbergTheory.rv a ᵥ* M.map (φK K) := by
  funext i
  simp [RankinSelbergTheory.rv, vecMul, dotProduct, map_sum]
theorem adelicVector_mulVec (a : Fin j → K) (M : Matrix (Fin j) (Fin j) K) : RankinSelbergTheory.rv (M *ᵥ a) = M.map (φK K) *ᵥ RankinSelbergTheory.rv a := by
  funext i
  simp [RankinSelbergTheory.rv, mulVec, dotProduct, map_sum]
theorem Or_act (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) [μ.IsHaarMeasure] (R) (y : GL (Fin j) K) (p : X K j) (h : (mt p).det ≠ 0)
    (h' : (mt (act y p)).det ≠ 0) : OrbitTerm C μ R (act y p) h' = OrbitTerm C μ R p h := by
  let T : Kˣ := GeneralLinearGroup.det y
  have hT : y.val.det = T.val := rfl
  have hT' : (y⁻¹).val.det = (T⁻¹).val := by
    show (GeneralLinearGroup.det y⁻¹).val = _
    rw [map_inv]
  have hm : C.mu (rationalToAdelicGL₄ K _ y) = (C.χ₁ (principalIdele₂ K T) : ℂ) / C.χ₂ (principalIdele₂ K T) := by rw [UnitaryIdeleCharacterPair.mu, adelicDet_rational]
  set r : G K j := rationalToAdelicGL₄ K _ y with hr
  set u := GeneralLinearGroup.mkOfDetNeZero (mt p) h with hu
  have e0 : GeneralLinearGroup.mkOfDetNeZero (mt (act y p)) h' = y⁻¹ * u * y := Units.ext rfl
  have e1 : RankinSelbergTheory.rv (rw (act y p)) = RankinSelbergTheory.rv (rw p) ᵥ* adelicMatrixHom₂ r := by
    show RankinSelbergTheory.rv (rw p ᵥ* y.val) = _
    rw [adelicVector_vecMul, hr, RankinSelbergTheory.adelicMatrix_rationalGL]
  have e2 : RankinSelbergTheory.rv (cl (act y p)) = adelicMatrixHom₂ r⁻¹ *ᵥ RankinSelbergTheory.rv (cl p) := by
    show RankinSelbergTheory.rv ((y⁻¹).val *ᵥ cl p) = _
    rw [adelicVector_mulVec, hr, ← _root_.map_inv, RankinSelbergTheory.adelicMatrix_rationalGL]
  have e3 : ∀ x, OrbitalIntegrand₂ C R (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero (mt (act y p)) h')) (RankinSelbergTheory.rv (rw (act y p))) (RankinSelbergTheory.rv (cl (act y p))) x =
      OrbitalIntegrand₂ C R (rationalToAdelicGL₄ K _ u) (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p)) (r * x) * (C.mu r)⁻¹ := fun x => by
    rw [e0, e1, e2, _root_.map_mul, _root_.map_mul, _root_.map_inv, Ig_conj_eq_mul_mu_inv]
  rw [OrbitTerm, OrbitTerm]
  simp only [e3]
  rw [integral_mul_const, integral_mul_left_eq_self (OrbitalIntegrand₂ C R (rationalToAdelicGL₄ K _ u) (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p))) r,
    show D1 (act y p) = D1 p * T.val from D1_act y p, show D2 (act y p) = D2 p * (T⁻¹).val by rw [D2_act, hT'],
    rationalCharValue_mul₂, rationalCharValue_mul₂, rationalCharValue_unit, rationalCharValue_unit, hm, map_inv, map_inv, Units.val_inv_eq_inv_val]
  have h1 : (C.χ₁ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (C.χ₂ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
  rfl
end CyclicBaseChange.E.OrbitInvolution
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.OrbitInvolution
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (G AdelicRowVector wt ad μV)
open RegularOrbitalIntegrals (mu_mul mu_ne mu_norm matrixPart_mk rw_mk cl_mk)
section fub
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] (μ : Measure H) [SFinite μ] [μ.IsMulRightInvariant]
theorem fubini_integral_integral_mul_inv_right (T : H → H → ℂ) (hT : Integrable (Function.uncurry T) (μ.prod μ)) :
    ∫ x, ∫ B, T (x * B⁻¹) B ∂μ ∂μ = ∫ x, ∫ B, T x B ∂μ ∂μ := by
  have mp := measurePreserving_div_prod μ μ
  have hW2 : Integrable (fun z : H × H => Function.uncurry T (z.1 / z.2, z.2)) (μ.prod μ) :=
    (mp.integrable_comp hT.aestronglyMeasurable).2 hT
  have hW3 : Integrable (Function.uncurry fun x B => T (x * B⁻¹) B) (μ.prod μ) := by
    convert hW2 using 2 with z
    simp [Function.uncurry, div_eq_mul_inv]
  rw [integral_integral_swap hW3, integral_integral_swap hT]
  exact integral_congr_ae (.of_forall fun B => integral_mul_right_eq_self (μ := μ) (fun x => T x B) B⁻¹)
end fub
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
theorem wt_mk (L N : ℕ) (g : Matrix (Fin k) (Fin k) (AdeleRingProduct K)) (v w : AdelicRowVector K (Fin k)) :
    wt L ((2 * N : ℕ) : ℝ) (mk g v w : X (AdeleRingProduct K) k) ≤ wt L N v * wt L N w := by
  by_cases h : RankinSelbergTheory.Lev L (mk g v w : X (AdeleRingProduct K) k)
  · have hv : RankinSelbergTheory.Lev L v := fun a => h (.inr (.inl a))
    have hw : RankinSelbergTheory.Lev L w := fun a => h (.inr (.inr a))
    have a1 : ‖RankinSelbergTheory.inf v‖ ≤ ‖RankinSelbergTheory.inf (mk g v w : X (AdeleRingProduct K) k)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (RankinSelbergTheory.inf (mk g v w : X (AdeleRingProduct K) k)) (.inr (.inl a))
    have a2 : ‖RankinSelbergTheory.inf w‖ ≤ ‖RankinSelbergTheory.inf (mk g v w : X (AdeleRingProduct K) k)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (RankinSelbergTheory.inf (mk g v w : X (AdeleRingProduct K) k)) (.inr (.inr a))
    rw [RankinSelbergTheory.wt, RankinSelbergTheory.wt, RankinSelbergTheory.wt, if_pos h, if_pos hv, if_pos hw]
    set P := 1 + ‖RankinSelbergTheory.inf (mk g v w : X (AdeleRingProduct K) k)‖ with hP
    have p0 : 0 < P := by positivity
    have e : P ^ (-((2 * N : ℕ) : ℝ)) = P ^ (-(N : ℝ)) * P ^ (-(N : ℝ)) := by
      rw [← Real.rpow_add p0]; congr 1; push_cast; ring
    rw [e]
    have n0 : -(N : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg _)
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) n0)
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) n0) (by positivity) (by positivity)
  · have : wt L ((2 * N : ℕ) : ℝ) (mk g v w : X (AdeleRingProduct K) k) = 0 := by rw [RankinSelbergTheory.wt, if_neg h]
    rw [this]; exact mul_nonneg (RankinSelbergTheory.wt_nonneg _ _ _) (RankinSelbergTheory.wt_nonneg _ _ _)
theorem norm_le_weight_of_schwartzBruhatWithBounds (hS : SchwartzBruhatCalculus) {L m N : ℕ} {M : ℝ} {Φ : X (AdeleRingProduct K) k → ℂ} (hL : 0 < L) (h : IsSchwartzBruhatWithBounds L m N M Φ) (p) : ‖Φ p‖ ≤ M * wt L N p :=
  ((hS.1 K (MatrixRowColumnIndex k)).2.1 L m N M Φ hL h).2 p
theorem norm_le_of_isSchwartzBruhatWithBounds (hS : SchwartzBruhatCalculus) {L m N : ℕ} {M : ℝ} {Φ : X (AdeleRingProduct K) k → ℂ} (hL : 0 < L) (h : IsSchwartzBruhatWithBounds L m N M Φ) (p) : ‖Φ p‖ ≤ |M| * wt L N p :=
  (norm_le_weight_of_schwartzBruhatWithBounds hS hL h p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _))
def cc (C : UnitaryIdeleCharacterPair K) (B : G K k) : ℂ := (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹
theorem cc_cont (C : UnitaryIdeleCharacterPair K) : Continuous (cc C : G K k → ℂ) :=
  ((Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)).mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp RankinSelbergTheory.ad_cont))).inv₀
    fun B => mul_ne_zero (Units.ne_zero _) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos B)).ne')
theorem ind_int (μ : Measure (G K k)) [SimpleTraceFormula.LG (G K k)] [μ.IsHaarMeasure] {c : G K k → ℂ} (hc : Continuous c) {Ω : Set (G K k)} (hΩ : IsCompact Ω) :
    Integrable (Ω.indicator fun B => ‖c B‖) μ :=
  (integrable_indicator_iff hΩ.measurableSet).2 (hc.norm.continuousOn.integrableOn_compact hΩ)
theorem nd_lt : ∃ N : ℕ, RankinSelbergTheory.nd K (Fin k) < N := exists_nat_gt _
def ee (v' w' : AdelicRowVector K (Fin k)) (z : AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) : ℂ := χK K (v' ⬝ᵥ z.2 + z.1 ⬝ᵥ w')
theorem norm_vectorPairCharacter (v' w' : AdelicRowVector K (Fin k)) (z) : ‖ee v' w' z‖ = 1 := psK.nrm _
theorem continuous_vectorPairCharacter (v' w' : AdelicRowVector K (Fin k)) : Continuous (ee v' w') :=
  psK.cont.comp ((continuous_const.dotProduct continuous_snd).add (continuous_fst.dotProduct continuous_const))
theorem continuous_mk_vectorPair (g : Matrix (Fin k) (Fin k) (AdeleRingProduct K)) : Continuous fun z : AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k) => (mk g z.1 z.2 : X (AdeleRingProduct K) k) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact continuous_const
  · exact (continuous_apply a).comp continuous_fst
  · exact (continuous_apply a).comp continuous_snd
theorem int_fix (hS : SchwartzBruhatCalculus) {L m N : ℕ} {M : ℝ} {Φ : X (AdeleRingProduct K) k → ℂ} (hL : 0 < L) (hk : RankinSelbergTheory.nd K (Fin k) < N)
    (h : IsSchwartzBruhatWithBounds L m (2 * N) M Φ) (hc : Continuous Φ) (g : Matrix (Fin k) (Fin k) (AdeleRingProduct K)) (v' w' : AdelicRowVector K (Fin k)) :
    Integrable (fun z => Φ (mk g z.1 z.2) * ee v' w' z) ((μV K (Fin k)).prod (μV K (Fin k))) := by
  have i0 := ((RankinSelbergTheory.wt_int hL hk).mul_prod (RankinSelbergTheory.wt_int hL hk)).const_mul |M|
  refine i0.mono' ((hc.comp (continuous_mk_vectorPair g)).mul (continuous_vectorPairCharacter v' w')).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_mul, norm_vectorPairCharacter, _root_.mul_one]
  exact norm_le_of_isSchwartzBruhatWithBounds hS hL h _ |>.trans (mul_le_mul_of_nonneg_left (wt_mk L N g z.1 z.2) (abs_nonneg _))
instance yT1 : TopologicalSpace ((AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) × G K k) := instTopologicalSpaceProd
theorem int_joint (hS : SchwartzBruhatCalculus) (μ : Measure (G K k)) [SimpleTraceFormula.LG (G K k)] [μ.IsHaarMeasure] {L m N : ℕ} {M : ℝ} {Ψ : G K k → X (AdeleRingProduct K) k → ℂ} {Ω : Set (G K k)}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hk : RankinSelbergTheory.nd K (Fin k) < N) (hΨc : Continuous (Function.uncurry Ψ)) (hΨ0 : ∀ B ∉ Ω, Ψ B = 0)
    (hb : ∀ B, IsSchwartzBruhatWithBounds L m (2 * N) M (Ψ B)) (g : Matrix (Fin k) (Fin k) (AdeleRingProduct K)) (v' w' : AdelicRowVector K (Fin k)) {c : G K k → ℂ} (hc : Continuous c) :
    Integrable (fun q : (AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) × G K k => Ψ q.2 (mk g q.1.1 q.1.2) * ee v' w' q.1 * c q.2)
      (((μV K (Fin k)).prod (μV K (Fin k))).prod μ) := by
  have : SigmaCompactSpace (G K k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  have i0 := (((RankinSelbergTheory.wt_int hL hk).mul_prod (RankinSelbergTheory.wt_int hL hk)).const_mul |M|).mul_prod (ind_int μ hc hΩ)
  have c0 : Continuous fun q : (AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) × G K k => Ψ q.2 (mk g q.1.1 q.1.2) :=
    hΨc.comp (continuous_snd.prodMk ((continuous_mk_vectorPair g).comp continuous_fst))
  refine i0.mono' ((c0.mul ((continuous_vectorPairCharacter v' w').comp continuous_fst)).mul (hc.comp continuous_snd)).aestronglyMeasurable (.of_forall fun q => ?_)
  by_cases hB : q.2 ∈ Ω
  · rw [Set.indicator_of_mem hB, norm_mul, norm_mul, norm_vectorPairCharacter, _root_.mul_one]
    exact mul_le_mul_of_nonneg_right ((norm_le_of_isSchwartzBruhatWithBounds hS hL (hb q.2) _).trans
      (mul_le_mul_of_nonneg_left (wt_mk L N g q.1.1 q.1.2) (abs_nonneg _))) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hB, hΨ0 _ hB]; simp
theorem vectorPairFourier_reduction_eq_integral_inv (hS : SchwartzBruhatCalculus) (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (hμ : μ.IsHaarMeasure) {S' F} (hF : Fam S' F) (g : G K k) (v' w' : AdelicRowVector K (Fin k)) :
    VectorPairFourier (Red C μ F) g v' w' = ∫ B, DualTestFunction F ((g * B)⁻¹, B⁻¹, v' ᵥ* adelicMatrixHom₂ B, w') * (cc C B * (ad B : ℂ)) ∂μ := by
  have sf := SimpleTraceFormula.soft K k
  have : SimpleTraceFormula.LG (G K k) := sf.lgA
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  have : SigmaCompactSpace (G K k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  obtain ⟨hc, Ψ, Ω, L, hΩ, hL, hΨc, hΨ0, hΨb, hΨe⟩ := hF
  obtain ⟨N, hN⟩ := nd_lt (K := K) (k := k)
  obtain ⟨M, hM⟩ := hΨb 0 (2 * N)
  set u : ℂ := if UnS S' g then 1 else 0 with hu
  have hE : ∀ B x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = u * Ψ B (mk (adelicMatrixHom₂ g) x y) := fun B x y => by
    rw [hΨe, hu]; split_ifs <;> simp
  let Hq : AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k) → G K k → ℂ := fun z B => u * (Ψ B (mk (adelicMatrixHom₂ g) z.1 z.2) * ee v' w' z * cc C B)
  have hI : Integrable (Function.uncurry Hq) (((μV K (Fin k)).prod (μV K (Fin k))).prod μ) :=
    (int_joint hS μ hΩ hL hN hΨc hΨ0 hM (adelicMatrixHom₂ g) v' w' (cc_cont C)).const_mul u
  have s1 : VectorPairFourier (Red C μ F) g v' w' = ∫ z, ∫ B, Hq z B ∂μ ∂((μV K (Fin k)).prod (μV K (Fin k))) := by
    rw [integral_prod (fun z => ∫ B, Hq z B ∂μ) hI.integral_prod_left]
    refine integral_congr_ae (.of_forall fun v => integral_congr_ae (.of_forall fun w => ?_))
    show (∫ B, F (g * B, B, v, adelicMatrixHom₂ B⁻¹ *ᵥ w) * cc C B ∂μ) * ee v' w' (v, w) = ∫ B, Hq (v, w) B ∂μ
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun B => ?_)
    simp only [hE, Hq]; ring
  rw [s1, integral_integral_swap hI]
  refine integral_congr_ae (.of_forall fun B => ?_)
  have hB : Integrable (fun z => Hq z B) ((μV K (Fin k)).prod (μV K (Fin k))) :=
    ((int_fix hS hL hN (hM B) (hΨc.comp (continuous_const.prodMk continuous_id)) (adelicMatrixHom₂ g) v' w').mul_const (cc C B)).const_mul u
  show ∫ z, Hq z B ∂((μV K (Fin k)).prod (μV K (Fin k))) = _
  rw [integral_prod _ hB]
  have s2 : ∀ v, ∫ w, Hq (v, w) B ∂μV K (Fin k) =
      (cc C B * (ad B : ℂ)) * ∫ y, F (g * B, B, v, y) * χK K (v ⬝ᵥ w' + y ⬝ᵥ (v' ᵥ* adelicMatrixHom₂ B)) ∂μV K (Fin k) := fun v => by
    have h0 := RankinSelbergTheory.int_act (fun y => F (g * B, B, v, y) * χK K (v ⬝ᵥ w' + y ⬝ᵥ (v' ᵥ* adelicMatrixHom₂ B))) (RankinSelbergTheory.iT B)
    have e : ∀ w : AdelicRowVector K (Fin k), RankinSelbergTheory.act w (RankinSelbergTheory.iT B) = adelicMatrixHom₂ B⁻¹ *ᵥ w := fun w => by
      rw [RankinSelbergTheory.act, RankinSelbergTheory.vG_iT_eq_transpose, vecMul_transpose]
    have e2 : ∀ w : AdelicRowVector K (Fin k), (adelicMatrixHom₂ B⁻¹ *ᵥ w) ⬝ᵥ (v' ᵥ* adelicMatrixHom₂ B) = v' ⬝ᵥ w := fun w => by
      rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, one_mulVec]
    simp only [e, e2, RankinSelbergTheory.absDet_adelicInvTranspose] at h0
    have s3 : ∀ w, Hq (v, w) B = cc C B * (F (g * B, B, v, adelicMatrixHom₂ B⁻¹ *ᵥ w) * χK K (v ⬝ᵥ w' + v' ⬝ᵥ w)) := fun w => by
      simp only [hE, Hq, ee]; rw [add_comm (v' ⬝ᵥ w)]; ring
    simp only [s3]
    rw [integral_const_mul, h0]
    push_cast
    rw [inv_inv]; ring
  simp only [s2]
  rw [integral_const_mul, _root_.mul_comm]
  congr 1
theorem ad_inv (B : G K k) : ad B⁻¹ = (ad B)⁻¹ := by rw [RankinSelbergTheory.ad, adelicDet_inv, ideleNorm_inv]; rfl
theorem cc_inv (C : UnitaryIdeleCharacterPair K) (B : G K k) : cc C B⁻¹ * (ad B⁻¹ : ℂ) = C.χ₂ (adelicDet B) * (√(ad B) : ℂ)⁻¹ := by
  have a0 := RankinSelbergTheory.ad_pos B
  have s0 : (√(ad B) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 a0).ne'
  have h1 := Units.ne_zero (C.χ₂ (adelicDet B))
  have e : (ad B : ℂ) = (√(ad B) : ℂ) * (√(ad B) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt a0.le]
  rw [cc, adelicDet_inv, ad_inv, Real.sqrt_inv, map_inv, Units.val_inv_eq_inv_val]
  push_cast
  rw [e]
  field_simp
theorem vectorPairFourier_reduction_eq_integral (hS : SchwartzBruhatCalculus) (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (hμ : μ.IsHaarMeasure) {S' F} (hF : Fam S' F) (g : G K k) (v' w' : AdelicRowVector K (Fin k)) :
    VectorPairFourier (Red C μ F) g v' w' = ∫ B, DualTestFunction F (B * g⁻¹, B, v' ᵥ* adelicMatrixHom₂ B⁻¹, w') * (C.χ₂ (adelicDet B) * (√(ad B) : ℂ)⁻¹) ∂μ := by
  have sf := SimpleTraceFormula.soft K k
  have : SimpleTraceFormula.LG (G K k) := sf.lgA
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  have : SigmaCompactSpace (G K k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  rw [vectorPairFourier_reduction_eq_integral_inv hS C μ hμ hF, ← integral_inv_eq_self _ μ]
  refine integral_congr_ae (.of_forall fun B => ?_)
  have e : (g * B⁻¹)⁻¹ = B * g⁻¹ := by simp
  simp only [e, inv_inv, cc_inv]
def ConjugationPairIntegrand (C : UnitaryIdeleCharacterPair K) (D : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) (g : G K k) (v w : AdelicRowVector K (Fin k)) (x B : G K k) : ℂ :=
  D (x⁻¹ * g * x * B, B, v ᵥ* adelicMatrixHom₂ x, adelicMatrixHom₂ B⁻¹ *ᵥ (adelicMatrixHom₂ x⁻¹ *ᵥ w)) * (cc C.dual B * C.mu x)
theorem sc4 (C : UnitaryIdeleCharacterPair K) (x B : G K k) :
    C.χ₂ (adelicDet B) * (√(ad B) : ℂ)⁻¹ * C.mu x = cc C.dual B * C.mu (x * B⁻¹) := by
  have s0 : (√(ad B) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos B)).ne'
  have h1 := Units.ne_zero (C.χ₂ (adelicDet B))
  have h2 := Units.ne_zero (C.χ₁ (adelicDet B))
  rw [mu_mul]
  simp only [cc, UnitaryIdeleCharacterPair.dual, UnitaryIdeleCharacterPair.mu, adelicDet_inv, map_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  field_simp
theorem orbit_id (hS : SchwartzBruhatCalculus) (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (hμ : μ.IsHaarMeasure) {S' F} (hF : Fam S' F) (g : G K k) (v w : AdelicRowVector K (Fin k))
    (hT : Integrable (Function.uncurry (ConjugationPairIntegrand C (DualTestFunction F) g v w)) (μ.prod μ)) :
    ∫ x, OrbitalIntegrand₂ C (VectorPairFourier (Red C μ F)) g⁻¹ v w x ∂μ = ∫ x, OrbitalIntegrand₂ C.dual (Red C.dual μ (DualTestFunction F)) g v w x ∂μ := by
  have sf := SimpleTraceFormula.soft K k
  have : SimpleTraceFormula.LG (G K k) := sf.lgA
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  have : SigmaCompactSpace (G K k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  have l : ∀ x, OrbitalIntegrand₂ C (VectorPairFourier (Red C μ F)) g⁻¹ v w x = ∫ B, ConjugationPairIntegrand C (DualTestFunction F) g v w (x * B⁻¹) B ∂μ := fun x => by
    rw [OrbitalIntegrand₂, vectorPairFourier_reduction_eq_integral hS C μ hμ hF, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun B => ?_)
    have a1 : B * (x⁻¹ * g⁻¹ * x)⁻¹ = (x * B⁻¹)⁻¹ * g * (x * B⁻¹) * B := by group
    have a2 : (v ᵥ* adelicMatrixHom₂ x) ᵥ* adelicMatrixHom₂ B⁻¹ = v ᵥ* adelicMatrixHom₂ (x * B⁻¹) := by rw [vecMul_vecMul, _root_.map_mul]
    have a3 : adelicMatrixHom₂ x⁻¹ *ᵥ w = adelicMatrixHom₂ B⁻¹ *ᵥ (adelicMatrixHom₂ (x * B⁻¹)⁻¹ *ᵥ w) := by
      rw [mulVec_mulVec, ← _root_.map_mul]; congr 2; group
    simp only [ConjugationPairIntegrand]
    rw [_root_.mul_assoc, sc4, a1, a2, ← a3]
  have r : ∀ x, OrbitalIntegrand₂ C.dual (Red C.dual μ (DualTestFunction F)) g v w x = ∫ B, ConjugationPairIntegrand C (DualTestFunction F) g v w x B ∂μ := fun x => by
    rw [OrbitalIntegrand₂, Red, ← integral_mul_const, mu_dual]
    refine integral_congr_ae (.of_forall fun B => ?_)
    simp only [ConjugationPairIntegrand, cc]; ring
  simp only [l, r]
  exact fubini_integral_integral_mul_inv_right μ _ hT
end CyclicBaseChange.E.OrbitInvolution
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace OrbitInvolution
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (G AdelicRowVector wt ad μV)
open RegularOrbitalIntegrals (mu_mul mu_ne mu_norm matrixPart_mk rw_mk cl_mk toA_act act_cont act_act mu_cont)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
instance yT2 : TopologicalSpace (G K k × G K k) := instTopologicalSpaceProd
theorem unitCondition_conj_iff (S' : Finset (AdelicSymplecticBasics.Pl K)) (g x : G K k) : UnS S' (x⁻¹ * g * x) ↔ UnS S' g := by
  have e : ∀ v : AdelicSymplecticBasics.Pl K, (AutomorphicRepresentationsGL.Loc.cp v (x⁻¹ * g * x).2).val.det = (AutomorphicRepresentationsGL.Loc.cp v g.2).val.det := fun v => by
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    simp only [Units.val_mul]
    exact det_units_conj' _ _
  simp only [UnS, e]
theorem val_inv_toAdelicGL (z : G K k) : ((jG z)⁻¹).val = adelicMatrixHom₂ z⁻¹ := by rw [← _root_.map_inv]; rfl
theorem mk_orb (p : X K k) (h : (mt p).det ≠ 0) (x : G K k) :
    (mk (adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x)) (RankinSelbergTheory.rv (rw p) ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl p)) : X (AdeleRingProduct K) k) =
      act (jG x) (toA p) := by
  have e : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h)) = mt (toA p) := by
    rw [RankinSelbergTheory.adelicMatrix_rationalGL]; exact Matrix.ext fun a b => rfl
  rw [_root_.map_mul, _root_.map_mul, e, act, val_inv_toAdelicGL]
  rfl
theorem wt_meas (L N : ℕ) (P : X (AdeleRingProduct K) k) : Measurable fun x : G K k => wt L N (act (jG x) P) := by
  have sf := SimpleTraceFormula.soft K k
  have : SimpleTraceFormula.LG (G K k) := sf.lgA
  have op : IsOpen {x : G K k | RankinSelbergTheory.Lev L (act (jG x) P)} := (RankinSelbergTheory.lev_open L).preimage (act_cont P)
  have c : Continuous fun x : G K k => (1 + ‖RankinSelbergTheory.inf (act (jG x) P)‖) ^ (-(N : ℝ)) :=
    Continuous.rpow_const (continuous_const.add (RankinSelbergTheory.inf_cont.comp (act_cont P)).norm)
      fun x => Or.inl (by positivity)
  exact Measurable.ite op.measurableSet c.measurable measurable_const
theorem T_int (hS : SchwartzBruhatCalculus) (hSum : OrbitSumAbsolutelyConvergent) (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (hμ : μ.IsHaarMeasure) {S' D} (hD : Fam S' D)
    (o : Orb K k) (y : GL (Fin k) K) (p : X K k) (h : (mt p).det ≠ 0) (e : act y o.out.1 = p) :
    Integrable (Function.uncurry (ConjugationPairIntegrand C D (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h)) (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p)))) (μ.prod μ) := by
  have sf := SimpleTraceFormula.soft K k
  have : SimpleTraceFormula.LG (G K k) := sf.lgA
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  have : SigmaCompactSpace (G K k) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  obtain ⟨hc, Ψ, Ω, L, hΩ, hL, hΨc, hΨ0, hΨb, hΨe⟩ := hD
  obtain ⟨N, hN⟩ := hSum K k μ L hμ hL
  obtain ⟨M, hM⟩ := hΨb 0 N
  set g := rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) with hg
  set P := toA p with hP
  have hfin : ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) P)) ∂μ < ⊤ := by
    have t := ENNReal.ne_top_of_tsum_ne_top hN.ne o
    rw [← lintegral_mul_left_eq_self _ (rationalToAdelicGL₄ K _ y)] at t
    refine lt_of_le_of_ne le_top ?_
    convert t using 3 with x
    rw [hP, ← e, toA_act, act_act, ← _root_.map_mul]
  have iW : Integrable (fun x : G K k => wt L N (act (jG x) P)) μ :=
    ⟨(wt_meas L N P).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => RankinSelbergTheory.wt_nonneg _ _ _)).2 hfin⟩
  set uu : ℂ := if UnS S' g then 1 else 0 with huu
  have hT : ∀ x B, ConjugationPairIntegrand C D g (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p)) x B = uu * (Ψ B (act (jG x) P) * (cc C.dual B * C.mu x)) := fun x B => by
    rw [ConjugationPairIntegrand, hΨe, mk_orb, ← hP]
    simp only [unitCondition_conj_iff, huu]
    split_ifs <;> simp
  have e0 : Function.uncurry (ConjugationPairIntegrand C D g (RankinSelbergTheory.rv (rw p)) (RankinSelbergTheory.rv (cl p))) =
      fun q : G K k × G K k => uu * (Ψ q.2 (act (jG q.1) P) * (cc C.dual q.2 * C.mu q.1)) := by
    funext q; exact hT q.1 q.2
  rw [e0]
  refine Integrable.const_mul ?_ uu
  have i0 := (iW.const_mul |M|).mul_prod (ind_int μ (cc_cont C.dual) hΩ)
  have c0 : Continuous fun q : G K k × G K k => Ψ q.2 (act (jG q.1) P) :=
    hΨc.comp (continuous_snd.prodMk ((act_cont P).comp continuous_fst))
  refine i0.mono' (c0.mul (((cc_cont C.dual).comp continuous_snd).mul ((mu_cont C).comp continuous_fst))).aestronglyMeasurable (.of_forall fun q => ?_)
  by_cases hB : q.2 ∈ Ω
  · rw [Set.indicator_of_mem hB, norm_mul, norm_mul, mu_norm, _root_.mul_one]
    exact mul_le_mul_of_nonneg_right (norm_le_of_isSchwartzBruhatWithBounds hS hL (hM q.2) _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hB, hΨ0 _ hB]; simp
theorem Or_eq (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (R) {r s : X K k} (e : r = s) (h1 : (mt r).det ≠ 0) (h2 : (mt s).det ≠ 0) :
    OrbitTerm C μ R r h1 = OrbitTerm C μ R s h2 := by subst e; rfl
theorem Or_main (hS : SchwartzBruhatCalculus) (hSum : OrbitSumAbsolutelyConvergent) (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (hμ : μ.IsHaarMeasure) {S' F} (hF : Fam S' F) (hFd : Fam S' (DualTestFunction F))
    (o : Orb K k) (h : (mt o.out.1).det ≠ 0) :
    OrbitTerm C μ (VectorPairFourier (Red C μ F)) o.out.1 h = OrbitTerm C.dual μ (Red C.dual μ (DualTestFunction F)) (J o).out.1 (J_det o h) := by
  have : μ.IsHaarMeasure := hμ
  obtain ⟨y, hy⟩ := J_rel o h
  have h1 := det_orbitInvolution_ne_zero _ h
  have hi : (mt (act y (J o).out.1)).det ≠ 0 := by rw [hy]; exact h1
  rw [← Or_act C.dual μ _ y _ (J_det o h) hi, Or_eq C.dual μ _ hy hi h1]
  have hT := T_int hS hSum C μ hμ hFd (J o) y _ h1 hy
  have ho := orbit_id hS C μ hμ hF _ _ _ hT
  have eg : (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h1))⁻¹ = rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) := by
    rw [← _root_.map_inv]
    congr 1
    refine Units.ext ?_
    rw [coe_units_inv]
    exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 h)
  rw [eg] at ho
  rw [OrbitTerm, OrbitTerm, firstInvariant_involution _ h, secondInvariant_involution _ h, rationalCharValue_dual_mul_mul C _ _ _ (signedDetPowerFactor_ne_zero _ h), ← ho]
  rfl
end OrbitInvolution
open OrbitInvolution in
theorem orbitSum_duality (hS : SchwartzBruhatCalculus) (hSum : OrbitSumAbsolutelyConvergent) : OrbitSumDuality := by
  intro K _ _ k C μ S' F hμ hF hFd
  have hJ : Function.Involutive (OrbitInvolution.J : Orb K k → Orb K k) := J_J
  refine Eq.trans (tsum_congr fun o => ?_) ((Function.Involutive.toPerm OrbitInvolution.J hJ).tsum_eq _)
  have he : (Function.Involutive.toPerm OrbitInvolution.J hJ) o = OrbitInvolution.J o := rfl
  rw [he]
  by_cases h : (mt o.out.1).det ≠ 0
  · rw [dif_pos h, dif_pos (J_det o h)]
    exact Or_main hS hSum C μ hμ hF hFd o h
  · have e : OrbitInvolution.J o = o := by rw [OrbitInvolution.J, dif_neg h]
    rw [dif_neg h, e, dif_neg h]
end CyclicBaseChange.E

end
end
