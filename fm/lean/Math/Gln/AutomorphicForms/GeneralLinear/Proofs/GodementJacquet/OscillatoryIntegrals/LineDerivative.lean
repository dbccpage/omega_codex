import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V uv vl mulL mulL_apply Rep rep_one mem_U)

variable {n l : ℕ}

def NonzeroCoordinateSet (p0 : Fin l) : Set (Fin l → ℝ) := {ξ | ξ p0 ≠ 0}
theorem isOpen_nonzeroCoordinateSet (p0 : Fin l) : IsOpen (NonzeroCoordinateSet p0) := isOpen_ne_fun (continuous_apply p0) continuous_const

def hh (x : Fin l → ℝ) (g : GL (Fin n) ℝ) (ξ : Fin l → ℝ) : GL (Fin n) ℝ := col l x * (gam n l ξ)⁻¹ * g
def coordinatePartialDeriv (p0 a : Fin l) (b : Fin n) (ξ : Fin l → ℝ) : ℝ := fderiv ℝ (fun ξ => inverseRowEntry p0 ξ b) ξ (Pi.single a 1)
def mm (p0 a : Fin l) (b : Fin n) (ξ : Fin l → ℝ) : ℝ := ξ p0 * coordinatePartialDeriv p0 a b ξ
def RowReplacedPoint (p0 : Fin l) (ξ : Fin l → ℝ) : V n := uv (rowReplacedIdentity₂ l (inverseRowEntry p0 ξ))

theorem ext_smooth (b : Fin n) : ContDiff ℝ ∞ (fun ξ : Fin l → ℝ => ext ξ b) := by
  unfold ext
  split_ifs
  · exact contDiff_apply ℝ ℝ _
  · exact contDiff_const

theorem contDiffOn_inverseRowEntry (p0 : Fin l) (b : Fin n) : ContDiffOn ℝ ∞ (fun ξ : Fin l → ℝ => inverseRowEntry p0 ξ b) (NonzeroCoordinateSet p0) := by
  have h : ContDiffOn ℝ ∞ (fun ξ : Fin l → ℝ => (ξ p0)⁻¹) (NonzeroCoordinateSet p0) := (contDiff_apply ℝ ℝ p0).contDiffOn.inv fun ξ h => h
  unfold inverseRowEntry
  split_ifs
  · exact h
  · exact (ext_smooth b).neg.contDiffOn.mul h

theorem contDiffOn_mm (p0 a : Fin l) (b : Fin n) : ContDiffOn ℝ ∞ (mm p0 a b) (NonzeroCoordinateSet p0) :=
  (contDiff_apply ℝ ℝ p0).contDiffOn.mul
    (((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_nonzeroCoordinateSet p0)).1 (contDiffOn_inverseRowEntry p0 b)).2.clm_apply contDiffOn_const)

theorem hasLineDerivAt_inverseRowEntry (p0 a : Fin l) (b : Fin n) (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) :
    HasLineDerivAt ℝ (fun ξ => inverseRowEntry p0 ξ b) (coordinatePartialDeriv p0 a b ξ) ξ (Pi.single a 1) :=
  ((((contDiffOn_inverseRowEntry p0 b).differentiableOn (by simp)).differentiableAt ((isOpen_nonzeroCoordinateSet p0).mem_nhds h)).hasFDerivAt).hasLineDerivAt _

theorem hasLineDerivAt_RR (p0 a : Fin l) (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) :
    HasLineDerivAt ℝ (RowReplacedPoint (n := n) p0) (uv (singleRowMatrix₃ l fun b => coordinatePartialDeriv p0 a b ξ)) ξ (Pi.single a 1) := by
  unfold HasLineDerivAt
  refine hasDerivAt_pi.2 fun c => hasDerivAt_pi.2 fun d => ?_
  by_cases hc : c.val + 1 = l
  · simp only [RowReplacedPoint, uv, rowReplacedIdentity₂, singleRowMatrix₃, of_apply, hc, if_true]
    exact hasLineDerivAt_inverseRowEntry p0 a d ξ h
  · simp only [RowReplacedPoint, uv, rowReplacedIdentity₂, singleRowMatrix₃, of_apply, hc, if_false]
    exact hasDerivAt_const _ _

theorem continuousOn_RR (p0 : Fin l) : ContinuousOn (RowReplacedPoint (n := n) p0) (NonzeroCoordinateSet p0) := by
  refine continuousOn_pi.2 fun c => continuousOn_pi.2 fun d => ?_
  by_cases hc : c.val + 1 = l
  · simp only [RowReplacedPoint, uv, rowReplacedIdentity₂, of_apply, hc, if_true]
    exact (contDiffOn_inverseRowEntry p0 d).continuousOn
  · simp only [RowReplacedPoint, uv, rowReplacedIdentity₂, of_apply, hc, if_false]
    exact continuousOn_const

section bump
variable {F : (Fin l → ℝ) → ℂ} (p0 : Fin l) (hp : p0.val + 1 = l)

theorem bump_supp (hF : Bump l F) : tsupport F ⊆ Metric.closedBall (e0 l) (1 / 2) :=
  closure_minimal (fun ξ hξ => by rw [mem_closedBall_iff_norm]; exact hF.2 ξ hξ) Metric.isClosed_closedBall

theorem bump_cs (hF : Bump l F) : HasCompactSupport F :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) (bump_supp hF)

theorem bump_d (hF : Bump l F) (v : Fin l → ℝ) : Bump l fun ξ => fderiv ℝ F ξ v := by
  refine ⟨(contDiff_infty_iff_fderiv.1 hF.1).2.clm_apply contDiff_const, fun ξ hξ => ?_⟩
  have h1 : fderiv ℝ F ξ ≠ 0 := fun h => hξ (by show fderiv ℝ F ξ v = 0; rw [h]; rfl)
  have := bump_supp hF (support_fderiv_subset ℝ h1)
  rwa [mem_closedBall_iff_norm] at this

include hp
theorem bump_U (hF : Bump l F) : tsupport F ⊆ NonzeroCoordinateSet p0 := fun ξ hξ => by
  have := bump_supp hF hξ
  rw [mem_closedBall_iff_norm] at this
  have := (box p0 hp ξ this).1
  exact ne_of_gt (by linarith)

theorem bump_mul (hF : Bump l F) (u : (Fin l → ℝ) → ℝ) (hu : ContDiffOn ℝ ∞ u (NonzeroCoordinateSet p0)) : Bump l fun ξ => F ξ * (u ξ : ℂ) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun ξ => ?_, fun ξ hξ => hF.2 ξ (left_ne_zero_of_mul hξ)⟩
  by_cases h : ξ ∈ NonzeroCoordinateSet p0
  · exact hF.1.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (hu.contDiffAt ((isOpen_nonzeroCoordinateSet p0).mem_nhds h)))
  · have h1 : ξ ∉ tsupport F := fun h' => h (bump_U p0 hp hF h')
    have h2 : F =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (h2.mono fun η h => by simp [h])
end bump

section main
variable (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l) {F : (Fin l → ℝ) → ℂ} {Φ : GL (Fin n) ℝ → ℂ}
  (x : Fin l → ℝ) (g : GL (Fin n) ℝ)
include hL hp

theorem vl_hh_eq_mulL (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) : vl (hh x g ξ) = mulL (col l x : GL (Fin n) ℝ).val g.val (RowReplacedPoint p0 ξ) := by
  rw [mulL_apply]
  show uv (col l x * (gam n l ξ)⁻¹ * g : GL (Fin n) ℝ).val = uv ((col l x : GL (Fin n) ℝ).val * rowReplacedIdentity₂ l (inverseRowEntry p0 ξ) * g.val)
  rw [Units.val_mul, Units.val_mul, gam_inv L hL p0 hp ξ h]

theorem hh_inv_mul_col_mul_singleRowMatrix_mul (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) (v : Fin n → ℝ) :
    (hh x g ξ).inv * ((col l x : GL (Fin n) ℝ).val * singleRowMatrix₃ l v * g.val) = g.inv * singleRowMatrix₃ l (fun b => ξ p0 * v b) * g.val := by
  have e : (hh x g ξ).inv = g.inv * rowReplacedIdentity₂ l (ext ξ) * (col l x : GL (Fin n) ℝ).inv := by
    show ((hh x g ξ)⁻¹).val = _
    rw [hh, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, gam_val L hL p0 hp ξ h, Matrix.mul_assoc]
    rfl
  have e2 : rowReplacedIdentity₂ l (ext ξ : Fin n → ℝ) * singleRowMatrix₃ l v = singleRowMatrix₃ l (fun b => ξ p0 * v b) := by
    rw [rowReplacedIdentity_mul_singleRowMatrix L hL, ext_L L hL p0 hp]
    ext a b; simp [singleRowMatrix₃]
  calc _ = g.inv * rowReplacedIdentity₂ l (ext ξ) * ((col l x : GL (Fin n) ℝ).inv * (col l x : GL (Fin n) ℝ).val) * singleRowMatrix₃ l v * g.val := by
        rw [e]; simp only [Matrix.mul_assoc]
    _ = g.inv * (rowReplacedIdentity₂ l (ext ξ) * singleRowMatrix₃ l v) * g.val := by rw [Units.inv_val, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2]

theorem comp_cont (hΦ : IsSmoothOnRealGroup Φ) : ContinuousOn (fun ξ => Φ (hh x g ξ)) (NonzeroCoordinateSet p0) := by
  obtain ⟨Φ', H⟩ := rep_one hΦ
  have h1 : ContinuousOn (fun ξ => mulL (col l x : GL (Fin n) ℝ).val g.val (RowReplacedPoint p0 ξ)) (NonzeroCoordinateSet p0) :=
    (mulL _ _).continuous.comp_continuousOn (continuousOn_RR p0)
  have h2 := H.sm.continuousOn.comp h1 (fun ξ hξ => by rw [← vl_hh_eq_mulL L hL p0 hp x g ξ hξ]; exact mem_U _)
  refine h2.congr fun ξ hξ => ?_
  rw [H.eq, vl_hh_eq_mulL L hL p0 hp x g ξ hξ]; rfl

theorem K_cont (hF : Bump l F) (hΦ : IsSmoothOnRealGroup Φ) : Continuous fun ξ => F ξ * Φ (hh x g ξ) :=
  (hF.1.continuous.continuousOn.mul (comp_cont L hL p0 hp x g hΦ)).continuous_of_tsupport_subset (isOpen_nonzeroCoordinateSet p0)
    ((tsupport_mul_subset_left (f := F) (g := fun ξ => Φ (hh x g ξ))).trans (bump_U p0 hp hF))

omit hL hp in
theorem K_cs (hF : Bump l F) : HasCompactSupport fun ξ => F ξ * Φ (hh x g ξ) := (bump_cs hF).mul_right

theorem comp_line (hΦ : IsSmoothOnRealGroup Φ) (a : Fin l) (ξ : Fin l → ℝ) (h : ξ ∈ NonzeroCoordinateSet p0) :
    HasLineDerivAt ℝ (fun ξ => Φ (hh x g ξ)) (∑ c, ∑ d, ((∑ e, g.inv c L * g.val e d * mm p0 a e ξ : ℝ) : ℂ) *
      wd [(c, d)] Φ (hh x g ξ)) ξ (Pi.single a 1) := by
  obtain ⟨Φ', H⟩ := rep_one hΦ
  have h1 : HasDerivAt (fun t : ℝ => mulL (col l x : GL (Fin n) ℝ).val g.val (RowReplacedPoint p0 (ξ + t • Pi.single a 1)))
      (mulL (col l x : GL (Fin n) ℝ).val g.val (uv (singleRowMatrix₃ l fun b => coordinatePartialDeriv p0 a b ξ))) 0 :=
    (mulL _ _).hasFDerivAt.comp_hasDerivAt 0 (hasLineDerivAt_RR p0 a ξ h)
  have hc : Continuous fun t : ℝ => ξ + t • (Pi.single a 1 : Fin l → ℝ) := by fun_prop
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • (Pi.single a 1 : Fin l → ℝ) ∈ NonzeroCoordinateSet p0 :=
    ((isOpen_nonzeroCoordinateSet p0).preimage hc).mem_nhds (by simpa using h)
  have h3 : HasDerivAt (fun t : ℝ => vl (hh x g (ξ + t • Pi.single a 1)))
      (mulL (col l x : GL (Fin n) ℝ).val g.val (uv (singleRowMatrix₃ l fun b => coordinatePartialDeriv p0 a b ξ))) 0 :=
    h1.congr_of_eventuallyEq (h2.mono fun t ht => vl_hh_eq_mulL L hL p0 hp x g _ ht)
  have h4 := H.chain h3
  rw [zero_smul, add_zero, mulL_apply] at h4
  have h5 := H.expand (hh x g ξ) ((col l x : GL (Fin n) ℝ).val * singleRowMatrix₃ l (fun b => coordinatePartialDeriv p0 a b ξ) * g.val)
  rw [hh_inv_mul_col_mul_singleRowMatrix_mul L hL p0 hp x g ξ h] at h5
  simp only [mul_row_mul_apply L hL] at h5
  have h6 : HasDerivAt (fun t : ℝ => Φ (hh x g (ξ + t • Pi.single a 1))) (fderiv ℝ Φ' (vl (hh x g ξ))
      (uv ((col l x : GL (Fin n) ℝ).val * singleRowMatrix₃ l (fun b => coordinatePartialDeriv p0 a b ξ) * g.val))) 0 := h4
  rw [h5] at h6
  exact h6

theorem K_line (hF : Bump l F) (hΦ : IsSmoothOnRealGroup Φ) (a : Fin l) (ξ : Fin l → ℝ) :
    HasLineDerivAt ℝ (fun ξ => F ξ * Φ (hh x g ξ)) (fderiv ℝ F ξ (Pi.single a 1) * Φ (hh x g ξ) +
      ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ))) ξ (Pi.single a 1) := by
  by_cases h : ξ ∈ NonzeroCoordinateSet p0
  · have h1 : HasLineDerivAt ℝ F (fderiv ℝ F ξ (Pi.single a 1)) ξ (Pi.single a 1) :=
      ((hF.1.differentiable (by simp)) ξ).hasFDerivAt.hasLineDerivAt _
    have h2 : HasDerivAt (fun t : ℝ => F (ξ + t • Pi.single a 1) * Φ (hh x g (ξ + t • Pi.single a 1)))
        (fderiv ℝ F ξ (Pi.single a 1) * Φ (hh x g (ξ + (0 : ℝ) • Pi.single a 1)) + F (ξ + (0 : ℝ) • Pi.single a 1) *
          ∑ c, ∑ d, ((∑ e, g.inv c L * g.val e d * mm p0 a e ξ : ℝ) : ℂ) * wd [(c, d)] Φ (hh x g ξ)) 0 :=
      HasDerivAt.mul h1 (comp_line L hL p0 hp x g hΦ a ξ h)
    rw [zero_smul, add_zero] at h2
    have e : ∑ c, ∑ d, ∑ e, ((g.inv c L * g.val e d : ℝ) : ℂ) * ((F ξ * (mm p0 a e ξ : ℂ)) * wd [(c, d)] Φ (hh x g ξ)) =
        F ξ * ∑ c, ∑ d, ((∑ e, g.inv c L * g.val e d * mm p0 a e ξ : ℝ) : ℂ) * wd [(c, d)] Φ (hh x g ξ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [e]
    exact h2
  · have h1 : ξ ∉ tsupport F := fun h' => h (bump_U p0 hp hF h')
    have h2 : F =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    have h3 : (fun ξ => F ξ * Φ (hh x g ξ)) =ᶠ[𝓝 ξ] fun _ => 0 := h2.mono fun η h => by simp [h]
    have h4 : HasLineDerivAt ℝ (fun ξ => F ξ * Φ (hh x g ξ)) ((0 : (Fin l → ℝ) →L[ℝ] ℂ) (Pi.single a 1)) ξ (Pi.single a 1) :=
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) ξ).congr_of_eventuallyEq h3).hasLineDerivAt (Pi.single a 1)
    convert h4 using 1
    rw [fderiv_of_notMem_tsupport ℝ h1, image_eq_zero_of_notMem_tsupport h1]
    simp
end main
end GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
