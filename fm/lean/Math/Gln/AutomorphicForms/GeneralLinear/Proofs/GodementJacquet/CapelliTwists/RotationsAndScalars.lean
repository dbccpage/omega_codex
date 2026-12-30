import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RotationScalarDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives

variable {n : ℕ}

theorem wd_one (p : Fin n × Fin n) (f : GL (Fin n) ℝ → ℂ) : wd [p] f = elementaryLieDerivative (MonoidHom.id _) p.1 p.2 f := rfl

theorem ex_val (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : (ex X t).val = NormedSpace.exp (t • X) := rfl

theorem exp_orth (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1 := by
  rw [← Matrix.exp_transpose, hA, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)),
    add_neg_cancel, NormedSpace.exp_zero]

theorem exp_det (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) : (NormedSpace.exp A).det = 1 := by
  have h1 : (NormedSpace.exp A).det * (NormedSpace.exp A).det = 1 := by
    have := congrArg Matrix.det (exp_orth A hA)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have h2 : 0 ≤ (NormedSpace.exp A).det := by
    have e : NormedSpace.exp A = NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
    rw [e, Matrix.det_mul]; exact mul_self_nonneg _
  nlinarith [h1, h2]

theorem skew (a b : Fin n) (t : ℝ) :
    (t • (single a b (1 : ℝ) - single b a 1))ᵀ = -(t • (single a b (1 : ℝ) - single b a 1)) := by
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, ← smul_neg, neg_sub]

theorem rot_ex {f : GL (Fin n) ℝ → ℂ} (hr : IsSpecialOrthogonalInvariant (MonoidHom.id _) f) (a b : Fin n) (x : GL (Fin n) ℝ) (t : ℝ) :
    f (x * ex (single a b 1 - single b a 1) t) = f x := by
  have hA := skew a b t
  refine hr (ex (single a b 1 - single b a 1) t) ?_ ?_ x
  · rw [ex_val]; exact exp_orth _ hA
  · rw [ex_val]; exact exp_det _ hA

theorem sym {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hr : IsSpecialOrthogonalInvariant (MonoidHom.id _) f) (a b : Fin n) :
    wd [(a, b)] f = wd [(b, a)] f := by
  obtain ⟨Φ, H⟩ := rep_one hf
  funext x
  have hd := H.chain (curve1 x (single a b 1 - single b a 1))
  have hc : HasDerivAt (fun t : ℝ => f (x * ex (single a b 1 - single b a 1) t)) 0 0 := by
    simp only [rot_ex hr]; exact hasDerivAt_const _ _
  have h0 : fderiv ℝ Φ (vl x) (uv (x.val * (single a b 1 - single b a 1))) = 0 := by
    have := hd.unique hc
    simpa [ex_zero] using this
  have e : uv (x.val * (single a b 1 - single b a 1)) = uv (x.val * single a b 1) - uv (x.val * single b a 1) := by
    rw [Matrix.mul_sub]; rfl
  rw [wd_one, wd_one]
  calc elementaryLieDerivative (MonoidHom.id _) a b f x = fderiv ℝ Φ (vl x) (uv (x.val * single a b 1)) := H.dEq a b x
    _ = fderiv ℝ Φ (vl x) (uv (x.val * single b a 1)) := by rw [← sub_eq_zero, ← map_sub, ← e]; exact h0
    _ = elementaryLieDerivative (MonoidHom.id _) b a f x := (H.dEq b a x).symm

def wu (u : ℝ) : ℝˣ := if h : 0 < u then Units.mk0 u h.ne' else 1

theorem coe_wu_of_pos {u : ℝ} (h : 0 < u) : (wu u : ℝ) = u := by simp [wu, h]

def zc (x : GL (Fin n) ℝ) (u : ℝ) : GL (Fin n) ℝ := x * GeneralLinearGroup.scalar (Fin n) (wu u)

theorem zc_val_eq_smul (x : GL (Fin n) ℝ) {u : ℝ} (h : 0 < u) : (zc x u).val = u • x.val := by
  rw [zc, Units.val_mul, GeneralLinearGroup.coe_scalar, coe_wu_of_pos h, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]

theorem zc_inv_mul_eq_inv_smul_one (x : GL (Fin n) ℝ) {u : ℝ} (h : 0 < u) : (zc x u).inv * x.val = u⁻¹ • 1 := by
  have h1 : (zc x u).inv * (zc x u).val = 1 := (zc x u).inv_val
  rw [zc_val_eq_smul x h, Matrix.mul_smul] at h1
  calc (zc x u).inv * x.val = u⁻¹ • (u • ((zc x u).inv * x.val)) := by
        rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    _ = u⁻¹ • 1 := by rw [h1]

theorem sum_scalar_mul_eq_trace (s : ℝ) (w : Fin n → Fin n → ℂ) :
    ∑ c, ∑ d, ((((s • (1 : Matrix (Fin n) (Fin n) ℝ)) c d : ℝ) : ℂ) * w c d) = (s : ℂ) * ∑ c, w c c := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd; simp [Matrix.one_apply_ne (Ne.symm hd)]
  · simp

theorem scal {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (h1 : St_r1) (hs : ∀ x, ∑ a, wd [(a, a)] f x = 0)
    (x y : GL (Fin n) ℝ) (t : ℝ) (ht : 0 < t) (hy : y.val = t • 1) : f (x * y) = f x := by
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u => f (zc x u)) 0 (Set.Ioi 0) s := by
    intro s hs0
    have hs0 : (0 : ℝ) < s := hs0
    have hz : ∀ᶠ u in 𝓝 s, (zc x u).val = (zc x s).val + (u - s) • x.val := by
      filter_upwards [lt_mem_nhds hs0] with u hu
      rw [zc_val_eq_smul x hu, zc_val_eq_smul x hs0, ← add_smul, add_sub_cancel]
    have hder := (h1 n f hf).2.2.2.2 (zc x) x.val s hz
    rw [zc_inv_mul_eq_inv_smul_one x hs0, sum_scalar_mul_eq_trace s⁻¹ (fun c d => wd [(c, d)] f (zc x s)), hs, mul_zero] at hder
    exact hder.hasDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℂ)) (C := 0) hd
    (fun _ _ => by simp) (convex_Ioi 0) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 ht)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at key
  have e1 : zc x 1 = x := Units.ext (by rw [zc_val_eq_smul x one_pos, one_smul])
  have e2 : x * y = zc x t := Units.ext (by rw [Units.val_mul, hy, zc_val_eq_smul x ht, Matrix.mul_smul, mul_one])
  rw [e2, key, e1]

theorem main : ConverseTheoremPreliminaries.St_r1 → St_so := by
  intro h1 n f hf
  exact ⟨fun hr a b => sym hf hr a b, fun hs x y t ht hy => scal hf h1 hs x y t ht hy⟩

end GeneralLinearForms.GodementJacquet.RotationScalarDerivatives
