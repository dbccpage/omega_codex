import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U mulL mulL_apply)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ex_add (X : Matrix (Fin n) (Fin n) 𝕜) (s t : ℝ) : ex X (s + t) = ex X s * ex X t := by
  apply Units.ext
  simp only [ex, IsUnit.unit_spec, Units.val_mul]
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left _ |>.smul_right _), ← add_smul]
  push_cast; rfl

def ac (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (m : V 𝕜 n) : V 𝕜 n := uv ((ex X t).val * Matrix.of m)

theorem ac_zero (X : Matrix (Fin n) (Fin n) 𝕜) (m : V 𝕜 n) : ac X 0 m = m := by
  unfold ac; rw [ex_zero]; simp; rfl

theorem ac_ac (X : Matrix (Fin n) (Fin n) 𝕜) (s t : ℝ) (m : V 𝕜 n) : ac X s (ac X t m) = ac X (s + t) m := by
  unfold ac; rw [ex_add, Units.val_mul, Matrix.mul_assoc]; rfl

theorem ac_der (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (m : V 𝕜 n) : HasDerivAt (fun s => ac X s m) (uv (X * Matrix.of (ac X t m))) t := by
  have h0 : HasDerivAt (fun s : ℝ => vl (ex X s)) (uv X) (t - t) := by rw [sub_self]; exact ex_deriv X
  have h1 := h0.comp_sub_const t t
  have h2 := (mulL 1 (Matrix.of (ac X t m))).hasFDerivAt.comp_hasDerivAt t h1
  have e : (fun s => ac X s m) = (mulL 1 (Matrix.of (ac X t m))) ∘ fun s : ℝ => vl (ex X (s - t)) := by
    funext s
    rw [Function.comp, mulL_apply, Matrix.one_mul]
    have := ac_ac X (s - t) t m
    rw [sub_add_cancel] at this
    rw [← this]; rfl
  rw [e]
  have e2 : uv (X * Matrix.of (ac X t m)) = mulL 1 (Matrix.of (ac X t m)) (uv X) := by
    rw [mulL_apply, Matrix.one_mul]; rfl
  rw [e2]
  exact h2

theorem ac_cont (X : Matrix (Fin n) (Fin n) 𝕜) : Continuous fun p : ℝ × V 𝕜 n => ac X p.1 p.2 := by
  have h1 : Continuous fun s : ℝ => ac X s (uv 1) := continuous_iff_continuousAt.2 fun t => (ac_der X t _).continuousAt
  have h2 : Continuous fun p : ℝ × V 𝕜 n => (Matrix.of (ac X p.1 (uv 1)) : Matrix (Fin n) (Fin n) 𝕜) * Matrix.of p.2 :=
    Continuous.matrix_mul (h1.comp continuous_fst) continuous_snd
  refine h2.congr fun p => ?_
  have : (Matrix.of (ac X p.1 (uv 1)) : Matrix (Fin n) (Fin n) 𝕜) = (ex X p.1).val := by
    show (ex X p.1).val * 1 = _
    rw [Matrix.mul_one]
  rw [this]; rfl

theorem ac_U (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) {m : V 𝕜 n} (hm : m ∈ U 𝕜 n) : ac X t m ∈ U 𝕜 n := by
  show (Matrix.of (ac X t m)).det ≠ 0
  have : Matrix.of (ac X t m) = (ex X t).val * Matrix.of m := rfl
  rw [this, Matrix.det_mul]
  exact mul_ne_zero (mem_U (ex X t)) hm

def ExponentialOrbitSet (X : Matrix (Fin n) (Fin n) 𝕜) (K : Set (V 𝕜 n)) : Set (V 𝕜 n) := (fun p : ℝ × V 𝕜 n => ac X p.1 p.2) '' (Set.Icc (-1) 1 ×ˢ K)

theorem isCompact_exponentialOrbitSet (X : Matrix (Fin n) (Fin n) 𝕜) {K : Set (V 𝕜 n)} (hK : IsCompact K) : IsCompact (ExponentialOrbitSet X K) :=
  (isCompact_Icc.prod hK).image (ac_cont X)

theorem KK_subset_U (X : Matrix (Fin n) (Fin n) 𝕜) {K : Set (V 𝕜 n)} (hK : K ⊆ U 𝕜 n) : ExponentialOrbitSet X K ⊆ U 𝕜 n := by
  rintro _ ⟨p, hp, rfl⟩
  exact ac_U X _ (hK hp.2)

theorem mem_KK_of_ac_mem (X : Matrix (Fin n) (Fin n) 𝕜) {K : Set (V 𝕜 n)} {t : ℝ} (ht : |t| ≤ 1) {m : V 𝕜 n} (h : ac X t m ∈ K) : m ∈ ExponentialOrbitSet X K := by
  refine ⟨(-t, ac X t m), ⟨⟨by linarith [(abs_le.1 ht).2], by linarith [(abs_le.1 ht).1]⟩, h⟩, ?_⟩
  show ac X (-t) (ac X t m) = m
  rw [ac_ac, neg_add_cancel, ac_zero]

end GeneralLinearForms.Proofs₂.ConvolutionDerivatives
