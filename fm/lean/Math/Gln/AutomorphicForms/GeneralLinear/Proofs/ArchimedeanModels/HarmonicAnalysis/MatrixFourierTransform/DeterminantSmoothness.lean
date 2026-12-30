import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.Decay
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff Nat Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TracePairingFourierBound
open GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem contDiff_matrix_det₄ : ContDiff ℝ ∞ (fun x : Mx n 𝕜 => (Matrix.of x).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ 𝕜 (σ i) i)

def InvertibleMatrices₃ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Mx n 𝕜) := {x | IsUnit (of x)}

lemma mem_invertibleMatrices_iff (x : Mx n 𝕜) : x ∈ InvertibleMatrices₃ n 𝕜 ↔ (of x).det ≠ 0 := by
  simp [InvertibleMatrices₃, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma isOpen_invertibleMatrices₂ : IsOpen (InvertibleMatrices₃ n 𝕜) := by
  have : InvertibleMatrices₃ n 𝕜 = (fun x : Mx n 𝕜 => (of x).det) ⁻¹' {0}ᶜ := by ext x; simp [mem_invertibleMatrices_iff]
  rw [this]
  exact isOpen_compl_singleton.preimage contDiff_matrix_det₄.continuous

lemma contDiffAt_norm_of_ne_zero₂ {z : 𝕜} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : 𝕜 => ‖z‖) z := by
  have e : (fun z : 𝕜 => ‖z‖) = fun z : 𝕜 => Real.sqrt (RCLike.reCLM z ^ 2 + RCLike.imCLM z ^ 2) := by
    funext z
    simp only [RCLike.reCLM_apply, RCLike.imCLM_apply]
    rw [sq, sq, ← RCLike.norm_sq_eq_def, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine ContDiffAt.sqrt ?_ ?_
  · exact ((RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.pow 2).add ((RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.pow 2)
  · simp only [RCLike.reCLM_apply, RCLike.imCLM_apply]
    rw [sq, sq, ← RCLike.norm_sq_eq_def]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz)

lemma contDiff_toComplex : ContDiff ℝ ∞ (cc : 𝕜 → ℂ) := by
  unfold cc
  exact (Complex.ofRealCLM.contDiff.comp (RCLike.reCLM (K := 𝕜)).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (RCLike.imCLM (K := 𝕜)).contDiff).mul contDiff_const)

lemma cc_ne {z : 𝕜} (hz : z ≠ 0) : cc z ≠ 0 := by
  intro h
  apply hz
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [cc] at h1 h2
  exact RCLike.ext (by simpa using h1) (by simpa using h2)

lemma contDiffAt_zpow_of_ne_zero (i : ℤ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ i) z := by
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · simp only [zpow_natCast]; exact contDiffAt_id.pow k
  · simp only [_root_.zpow_neg, zpow_natCast]; exact (contDiffAt_id.pow k).inv (pow_ne_zero k hz)

def ll (x : Mx n 𝕜) : ℝ := Real.log (md (of x).det)
def gg (i : ℤ) (x : Mx n 𝕜) : ℂ := (cc (of x).det / ‖(of x).det‖) ^ i

lemma contDiffOn_ll : ContDiffOn ℝ ∞ (ll : Mx n 𝕜 → ℝ) (InvertibleMatrices₃ n 𝕜) := by
  intro x hx
  have hx0 := (mem_invertibleMatrices_iff x).1 hx
  have h1 : ContDiffAt ℝ ∞ (fun x : Mx n 𝕜 => ‖(of x).det‖) x :=
    ContDiffAt.comp x (g := fun z : 𝕜 => ‖z‖) (contDiffAt_norm_of_ne_zero₂ hx0) contDiff_matrix_det₄.contDiffAt
  unfold ll md
  exact ((h1.pow _).log (pow_ne_zero _ (norm_ne_zero_iff.2 hx0))).contDiffWithinAt

lemma contDiffAt_angular_factor_of_invertible (i : ℤ) {x : Mx n 𝕜} (hx : x ∈ InvertibleMatrices₃ n 𝕜) : ContDiffAt ℝ ∞ (gg i : Mx n 𝕜 → ℂ) x := by
  have hx0 := (mem_invertibleMatrices_iff x).1 hx
  have h1 : ContDiffAt ℝ ∞ (fun x : Mx n 𝕜 => ‖(of x).det‖) x :=
    ContDiffAt.comp x (g := fun z : 𝕜 => ‖z‖) (contDiffAt_norm_of_ne_zero₂ hx0) contDiff_matrix_det₄.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x : Mx n 𝕜 => ((‖(of x).det‖ : ℝ) : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x h1
  have h3 : ContDiffAt ℝ ∞ (fun x : Mx n 𝕜 => cc (of x).det) x := contDiff_toComplex.contDiffAt.comp x contDiff_matrix_det₄.contDiffAt
  have hn : ((‖(of x).det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx0
  exact ContDiffAt.comp x (g := fun z : ℂ => z ^ i) (contDiffAt_zpow_of_ne_zero i (div_ne_zero (cc_ne hx0) hn)) (by simp only [div_eq_mul_inv]; exact h3.mul (h2.inv hn))

lemma extendZero_character_det_eq (i : ℤ) (s : ℂ) (x : Mx n 𝕜) :
    ex0 (fun g => ch (i, s) (dt g)) x = (if x ∈ InvertibleMatrices₃ n 𝕜 then gg i x else 0) * cexp (s * ll x) := by
  by_cases h : IsUnit (of x)
  · have hd : (dt h.unit).val = (of x).det := by simp [dt]
    have hU : x ∈ InvertibleMatrices₃ n 𝕜 := h
    simp only [ex0, h, dif_pos, ch, hd, hU, if_true, gg, ll]
  · have hU : x ∉ InvertibleMatrices₃ n 𝕜 := h
    simp [ex0, h, hU]

def bb (β : Mx n 𝕜 → ℂ) (i : ℤ) (x : Mx n 𝕜) : ℂ := β x * (if x ∈ InvertibleMatrices₃ n 𝕜 then gg i x else 0)

lemma tsupport_bb_subset (β : Mx n 𝕜 → ℂ) (i : ℤ) : tsupport (bb β i) ⊆ tsupport β := tsupport_mul_subset_left

lemma contDiff_bb (β : Mx n 𝕜 → ℂ) (i : ℤ) (hβ : ContDiff ℝ ∞ β) (hs : tsupport β ⊆ InvertibleMatrices₃ n 𝕜) : ContDiff ℝ ∞ (bb β i) := by
  refine contDiff_of_contDiffAt_tsupport fun x hx => ?_
  have hU := hs (tsupport_bb_subset β i hx)
  refine hβ.contDiffAt.mul ((contDiffAt_angular_factor_of_invertible i hU).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_invertibleMatrices₂.mem_nhds hU] with y hy
  simp [hy]

lemma phi_eq (β : Mx n 𝕜 → ℂ) (i : ℤ) (t : ℝ) (x : Mx n 𝕜) :
    β x * ex0 (fun g => ch (i, I * t) (dt g)) x = bb β i x * cexp (I * t * ll x) := by
  rw [extendZero_character_det_eq, bb]; ring

end GeneralLinearForms.Proofs₂.TracePairingFourierBound
