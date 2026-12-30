import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace DeterminantTwist₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def cx (x : ℝ) (g : GK K n) : ℂ := (abI (adelicDet g) : ℂ) ^ (x : ℂ)
theorem tw_eq (x : ℝ) (V : Submodule ℂ (Fa K n)) : tw x V = V.map (mulFn (cx x)) := rfl
theorem mulFn_absDetPow_apply (x : ℝ) (φ : Fa K n) (g : GK K n) : mulFn (cx x) φ g = cx x g * φ g := rfl
theorem absDetPow_mul (x : ℝ) (a b : GK K n) : cx x (a * b) = cx x a * cx x b := by
  simp only [cx, adelicDet_mul]; exact abI_mul_cpow _ _ _
theorem absDetPow_neg_mul_self (x : ℝ) (g : GK K n) : cx (-x) g * cx x g = 1 := by
  simp only [cx]
  rw [← Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; simp
theorem absDetPow_ne_zero (x : ℝ) (g : GK K n) : cx x g ≠ 0 := right_ne_zero_of_mul_eq_one (absDetPow_neg_mul_self x g)
theorem absDetPow_eq_one {x : ℝ} {g : GK K n} (h : abI (adelicDet g) = 1) : cx x g = 1 := by simp [cx, h]
theorem cx_ratG_eq_one (x : ℝ) (γ : GL (Fin n) K) : cx x (rationalToAdelicGL₄ K _ γ) = 1 :=
  absDetPow_eq_one (by rw [adelicDet_rational, ideleNorm_principal_eq_one])
theorem cx_eq_one_of_mem_KA (x : ℝ) {g : GK K n} (hk : g ∈ StandardMaximalCompactAdelic K n) : cx x g = 1 :=
  absDetPow_eq_one (mem_normOneSubgroup.1 (Loc.KA_le_G1 heckeAbs hk))
theorem cx_eq_one_of_mem_KI (x : ℝ) {k : ArchimedeanGL₃ K n} (hk : k ∈ ArchimedeanMaximalCompactGL K n) : cx x ((k, 1) : GK K n) = 1 :=
  cx_eq_one_of_mem_KA x (Loc.mem_adelicMaximalCompact.2 ⟨fun w => hk.1 w (Set.mem_univ w), fun w => hk.2 w (Set.mem_univ w), one_mem _⟩)
theorem rt_mulFn_cx (x : ℝ) (a : GK K n) (φ : Fa K n) :
    rt a (mulFn (cx x) φ) = cx x a • mulFn (cx x) (rt a φ) := by
  funext g
  show cx x (g * a) * φ (g * a) = cx x a * (cx x g * φ (g * a))
  rw [absDetPow_mul]; ring
theorem mulFn_cx_neg_mulFn_cx (x : ℝ) (φ : Fa K n) : mulFn (cx (-x)) (mulFn (cx x) φ) = φ := by
  funext g
  show cx (-x) g * (cx x g * φ g) = φ g
  rw [← mul_assoc, absDetPow_neg_mul_self, one_mul]
theorem mulFn_absDetPow_injective (x : ℝ) {φ ψ : Fa K n} (h : mulFn (cx x) φ = mulFn (cx x) ψ) : φ = ψ := by
  rw [← mulFn_cx_neg_mulFn_cx x φ, h, mulFn_cx_neg_mulFn_cx]
theorem tw_tw (x : ℝ) (V : Submodule ℂ (Fa K n)) : tw (-x) (tw x V) = V := by
  simp only [tw_eq]
  rw [← Submodule.map_comp]
  have : (mulFn (cx (-x))).comp (mulFn (cx x)) = (LinearMap.id : Fa K n →ₗ[ℂ] Fa K n) :=
    LinearMap.ext fun φ => mulFn_cx_neg_mulFn_cx x φ
  rw [this, Submodule.map_id]
theorem tw_tw' (x : ℝ) (V : Submodule ℂ (Fa K n)) : tw x (tw (-x) V) = V := by
  simpa using tw_tw (-x) V
theorem tw_mono (x : ℝ) {U V : Submodule ℂ (Fa K n)} (h : U ≤ V) : tw x U ≤ tw x V :=
  Submodule.map_mono h
theorem csp_mulFn_cx (x : ℝ) {φ : Fa K n} (h : IsCuspidalFunction φ) : IsCuspidalFunction (mulFn (cx x) φ) := fun g U hU ν E hq b => by
  have e : ∀ y : G1 K (Fin n), res1 (rt g (mulFn (cx x) φ)) y = cx x g * res1 (rt g φ) y := fun y => by
    show cx x (y.1 * g) * φ (y.1 * g) = cx x g * φ (y.1 * g)
    rw [absDetPow_mul, absDetPow_eq_one (mem_normOneSubgroup.1 y.2), one_mul]
  simp only [e]
  rw [integral_const_mul, h g U hU ν E hq b, mul_zero]
theorem mulFn_absDetPow_rational_invariant (x : ℝ) {φ : Fa K n} (h : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (γ) (g) :
    mulFn (cx x) φ (rationalToAdelicGL₄ K _ γ * g) = mulFn (cx x) φ g := by
  rw [mulFn_absDetPow_apply, mulFn_absDetPow_apply, absDetPow_mul, cx_ratG_eq_one, one_mul, h]
theorem finiteUnder_mulFn_absDetPow (x : ℝ) {S : Set (GK K n)} (hS : ∀ k ∈ S, cx x k = 1) {φ : Fa K n} (h : IsRightTranslationFinite S φ) :
    IsRightTranslationFinite S (mulFn (cx x) φ) := by
  have e : (fun k => rt k (mulFn (cx x) φ)) '' S = mulFn (cx x) '' ((fun k => rt k φ) '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun k hk => ?_
    rw [rt_mulFn_cx, hS k hk, one_smul]
  unfold IsRightTranslationFinite at h ⊢
  rw [e, ← Submodule.map_span]
  infer_instance
theorem exists_open_fix_mulFn_absDetPow (x : ℝ) {φ : Fa K n}
    (h : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U (mulFn (cx x) φ) := by
  obtain ⟨U, hU, hf⟩ := h
  refine ⟨U ⊓ Loc.Kf K (Fin n), hU.inter LocalHarmonicAnalysis.NumberFieldFlath.Kf_open, fun u hu g => ?_⟩
  have hk : ((1, u) : GK K n) ∈ StandardMaximalCompactAdelic K n := Loc.mem_adelicMaximalCompact.2 ⟨fun _ => one_mem _, fun _ => one_mem _, hu.2⟩
  rw [mulFn_absDetPow_apply, mulFn_absDetPow_apply, absDetPow_mul, cx_eq_one_of_mem_KA x hk, mul_one, hf u hu.1 g]
theorem cx_scA_eq_abI_cpow (x : ℝ) (z : IdeleGroup₃ K) : cx x (scA z : GK K n) = (abI z : ℂ) ^ ((n * x : ℝ) : ℂ) := by
  have p := ideleNorm_pos₂ z
  simp only [cx, adelicDet_adelicScalar, Fintype.card_fin, idelicNorm_pow]
  rw [← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow p.le, Real.rpow_mul p.le, Real.rpow_natCast]
def hm (om : Hecke K) (z : ℂ) : Hecke K :=
  ⟨om.χ * (Hecke.abs K z).χ, om.cont.mul (Hecke.abs K z).cont, fun a => by
    simp [om.triv, (Hecke.abs K z).triv]⟩
theorem heckeTwist_apply (om : Hecke K) (z : ℂ) (u : IdeleGroup₃ K) : ((hm om z).χ u : ℂ) = om.χ u * (abI u : ℂ) ^ z := rfl
theorem cc_tw (x : ℝ) {V : Submodule ℂ (Fa K n)} {om : Hecke K} (h : HasHeckeCentralCharacter V om) :
    HasHeckeCentralCharacter (tw x V) (hm om ((n * x : ℝ) : ℂ)) := by
  rintro _ ⟨φ, hφ, rfl⟩ z g
  show mulFn (cx x) φ (scA z * g) = _ * mulFn (cx x) φ g
  rw [mulFn_absDetPow_apply, mulFn_absDetPow_apply, absDetPow_mul, h φ hφ, cx_scA_eq_abI_cpow, heckeTwist_apply]; ring
theorem exists_hasUnitaryCentralCharacter_twist (hn : 0 < n) {V : Submodule ℂ (Fa K n)} {om : Hecke K} (h : HasHeckeCentralCharacter V om) :
    ∃ y : ℝ, HasUnitaryCentralCharacter (tw y V) := by
  obtain ⟨r, hr⟩ := (heckeAbs K).2 om |>.1
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨-r / n, _, cc_tw _ h, fun z => ?_⟩
  have p := ideleNorm_pos₂ z
  rw [heckeTwist_apply, norm_mul, hr, ← Complex.ofReal_cpow p.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos p _), ← Real.rpow_add p, mul_div_cancel₀ _ n0, add_neg_cancel, Real.rpow_zero]
end DeterminantTwist₂
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.S1 (eX rI_eX_eq_exp_smul eX_zero dX hasDerivAt_lieDerivative)
open RankinSelbergTheory.A1 (localChart_matrixRealisation unit_of_matrixRealisation)
namespace DeterminantTwist₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ab_fin (h : ArchimedeanGL₃ K n) : abI (adelicDet ((h, 1) : GK K n)) =
    (∏ w, |(h.1 w).val.det|) * ∏ w, ‖(h.2 w).val.det‖ ^ 2 := by
  have : ∀ v, ‖ev v (adelicDet ((h, 1) : GK K n)).2.val‖ = 1 := fun v => by simp [adelicDet]
  simp only [abI, this, finprod_one, mul_one]
  rfl
def DD (M : ArchimedeanMatrixAlgebra₂ K n) : ℝ := (∏ w, (M.1 w).det ^ 2) * ∏ w, (‖(M.2 w).det‖ ^ 2) ^ 2
theorem DD_rI_eq_abI_detA_sq (h : ArchimedeanGL₃ K n) : DD (rI h) = abI (adelicDet ((h, 1) : GK K n)) ^ 2 := by
  rw [ab_fin, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  simp only [sq_abs]
  rfl
theorem contDiff_matrix_det₂ {𝕜 : Type} [RCLike 𝕜] : ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) 𝕜 => M.det) := by
  have e : ∀ a b, ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) 𝕜 => M a b) := fun a b =>
    (⟨Matrix.entryLinearMap ℝ 𝕜 a b, continuous_id.matrix_elem a b⟩ : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜).contDiff
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => e _ _)
theorem contDiff_DD : ContDiff ℝ ∞ (DD : ArchimedeanMatrixAlgebra₂ K n → ℝ) := by
  have p1 : ∀ w, ContDiff ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => (M.1 w).det) := fun w =>
    contDiff_matrix_det₂.comp ((contDiff_apply ℝ _ w).comp contDiff_fst)
  have p2 : ∀ w, ContDiff ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => (M.2 w).det) := fun w =>
    contDiff_matrix_det₂.comp ((contDiff_apply ℝ _ w).comp contDiff_snd)
  exact (contDiff_prod fun w _ => (p1 w).pow 2).mul (contDiff_prod fun w _ => ((p2 w).norm_sq ℝ).pow 2)
theorem archimedeanDet_ne_zero {M : ArchimedeanMatrixAlgebra₂ K n} (h : M ∈ Set.range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) : DD M ≠ 0 := by
  obtain ⟨h, rfl⟩ := h
  rw [DD_rI_eq_abI_detA_sq]; exact pow_ne_zero _ (ideleNorm_pos₂ _).ne'
theorem cx_mk_one_eq_exp_log_DD (x : ℝ) (h : ArchimedeanGL₃ K n) :
    cx x ((h, 1) : GK K n) = ((Real.exp (x / 2 * Real.log (DD (rI h))) : ℝ) : ℂ) := by
  have p := ideleNorm_pos₂ (adelicDet ((h, 1) : GK K n))
  rw [DD_rI_eq_abI_detA_sq, cx, ← Complex.ofReal_cpow p.le, Real.rpow_def_of_pos p, Real.log_pow]
  congr 2; push_cast; ring
theorem sm_cx_holds (x : ℝ) : RankinSelbergTheory.Sm (cx x : Fa K n) := fun g => by
  have a : ContDiffOn ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K n => cx x g * ((Real.exp (x / 2 * Real.log (DD M)) : ℝ) : ℂ))
      (Set.range rI) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul (contDiff_DD.contDiffOn.log fun M hM => archimedeanDet_ne_zero hM)).exp))
  refine a.congr fun M hM => ?_
  obtain ⟨h, rfl⟩ := hM
  rw [localChart_matrixRealisation, absDetPow_mul, cx_mk_one_eq_exp_log_DD]
theorem sm_mulFn_cx (x : ℝ) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) : RankinSelbergTheory.Sm (mulFn (cx x) φ) := fun g =>
  (sm_cx_holds x g).mul (hs g)
theorem e0 (Y : ArchimedeanMatrixAlgebra₂ K n) : ((eX Y 0, 1) : GK K n) = 1 := by rw [eX_zero]; rfl
theorem lie_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : SquareMatrix₇ n 𝕜} {Y : ArchimedeanMatrixAlgebra₂ K n}
    (h : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) (g : GK K n) :
    lieDerivativeAlong j X φ g = dX Y φ g := by
  have d := hasDerivAt_lieDerivative hs Y g 0
  rw [e0, mul_one] at d
  simp only [lieDerivativeAlong, h]
  exact d.deriv
theorem dX_mulFn_cx (x : ℝ) (Y : ArchimedeanMatrixAlgebra₂ K n) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) (g : GK K n) :
    dX Y (mulFn (cx x) φ) g = cx x g * dX Y φ g + dX Y (cx x) 1 * (cx x g * φ g) := by
  have h1 := hasDerivAt_lieDerivative (sm_cx_holds x) Y 1 0
  have h2 := hasDerivAt_lieDerivative hs Y g 0
  have h3 := hasDerivAt_lieDerivative (sm_mulFn_cx x hs) Y g 0
  rw [e0, mul_one] at h1 h2 h3
  have h4 := (h1.mul h2).const_mul (cx x g)
  have e : (fun s : ℝ => mulFn (cx x) φ (g * (eX Y s, 1))) =
      fun s : ℝ => cx x g * (cx x (1 * ((eX Y s, 1) : GK K n)) * φ (g * (eX Y s, 1))) := by
    funext s
    rw [mulFn_absDetPow_apply, absDetPow_mul, one_mul]; ring
  rw [e] at h3
  have := h3.unique h4
  rw [this, e0, mul_one]
  have c1 : cx x (1 : GK K n) = 1 := absDetPow_eq_one (by rw [adelicDet_one, ideleNorm_one₂])
  rw [one_mul, c1]; ring
theorem conj_expG (X : SquareMatrix₇ n ℂ) (t : ℝ) : cj n (matrixExpGL X t) = matrixExpGL (X.map (starRingEnd ℂ)) t := by
  refine Units.ext ?_
  have e : ∀ A : SquareMatrix₇ n ℂ, A.map (starRingEnd ℂ) = Aᴴᵀ := fun A => by ext; simp [conjTranspose_apply]
  show ((NormedSpace.exp ((t : ℂ) • X) : SquareMatrix₇ n ℂ)).map (starRingEnd ℂ) = NormedSpace.exp ((t : ℂ) • X.map (starRingEnd ℂ))
  rw [e, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, e X]
  congr 1; ext; simp [conjTranspose_apply]
theorem flR (w : RP K) (X : SquareMatrix₇ n ℝ) : ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ t, jR w (matrixExpGL X t) = ((eX Y t, 1) : GK K n) := by
  refine ⟨(fun w' => if w' = w then X else 0, 0), fun t => ?_⟩
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · by_cases e : w' = w
    · subst e
      simp [jR, eX, glL, matrixExpGL]
    · simp [jR, eX, glL, e, Pi.mulSingle_eq_of_ne]
  · simp [jR, eX, glL]
theorem flC (w : CP K) (X : SquareMatrix₇ n ℂ) : ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ t, jC w (matrixExpGL X t) = ((eX Y t, 1) : GK K n) := by
  refine ⟨(0, fun w' => if w' = w then X else 0), fun t => ?_⟩
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · simp [jC, eX, glL]
  · by_cases e : w' = w
    · subst e
      simp [jC, eX, glL, matrixExpGL]
    · simp [jC, eX, glL, e, Pi.mulSingle_eq_of_ne]
theorem flow : AtI (K := K) (n := n) fun 𝕜 _ j => ∀ X, ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n) :=
  ⟨fun w X => flR w X, fun w => ⟨fun X => flC w X, fun X => by
    obtain ⟨Y, hY⟩ := flC w (X.map (starRingEnd ℂ))
    exact ⟨Y, fun t => by rw [MonoidHom.comp_apply, conj_expG, hY]⟩⟩⟩
end DeterminantTwist₂
end AutomorphicRepComparison
end
end
