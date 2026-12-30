import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.NonstationaryPhaseDirac

open Filter Set Arakelov.Hodge Arakelov.Hodge.Ext Topology ComplexConjugate
open Complex (I)
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Pack
open Loc Ops
variable {n : ℕ} {X : Type} [TopologicalSpace X] {M : Kahler n X}

theorem chain {F : ℂ → ℂ} {F' z : ℂ} (h : HasDerivAt F F' z) (w : Cov n) : (fderiv ℝ F z).comp w = F' • w := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; ext1 v; simp [mul_comm]

theorem cov_zero {w : Cov n} (h : ∀ k, w (bs k) = 0) : w = 0 := by
  ext1 v
  have : v = ∑ i, ((v i).re • bs (i, false) + (v i).im • bs (i, true)) := by
    ext k; simp [bs, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  rw [this]; simp only [map_sum, map_add, map_smul, h]; simp

theorem df_real (L : M.Local) {f : X → ℝ} (hf : M.Fn (f ·)) (x v) : M.df (f ·) x v = (M.df (f ·) x v).re := by
  let F : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have := (L.comp (F := F) hf fun _ => F.contDiff.contDiffAt).2 x
  rw [F.fderiv] at this
  exact congr($this v)

theorem symbol_ne (w : RealCoordinateIndex n → Cov n) (re : ∀ j v, w j v = (w j v).re) (t : ℝ) (li : t = 0 → LinearIndependent ℝ w) (h : ℝ) (s : RealCoordinateIndex n → ℝ) (e : h ^ 2 + ∑ j, s j ^ 2 = 1) :
    (h : ℂ) ^ 2 - dot (∑ j, (2 * Real.pi * I * s j : ℂ) • w j) (∑ j, (2 * Real.pi * I * s j : ℂ) • w j) + t ^ 2 ≠ 0 := by
  intro z
  let u k : ℝ := ((∑ j, s j • w j) (bs k)).re
  have hu k : (∑ j, s j • w j) (bs k) = u k := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    simp only [_root_.sum_apply, _root_.smul_apply, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun j _ => by rw [re j, Complex.conj_ofReal]
  have e1 k : (∑ j, (2 * Real.pi * I * s j : ℂ) • w j) (bs k) = 2 * Real.pi * I * u k := by
    rw [← hu]; simp [_root_.sum_apply, Finset.mul_sum, mul_assoc]
  have e2 : h ^ 2 + ∑ k, (2 * Real.pi * u k) ^ 2 + t ^ 2 = 0 := by
    rw [← Complex.ofReal_eq_zero, ← z, dot, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [e1]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (2 * Real.pi * u k : ℂ) ^ 2 * Complex.I_mul_I
  have p := Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (2 * Real.pi * u k)
  have h0 : h ^ 2 = 0 := by nlinarith [sq_nonneg h, sq_nonneg t]
  have t0 : t ^ 2 = 0 := by nlinarith [sq_nonneg h, sq_nonneg t]
  have u0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (2 * Real.pi * u k)).1 (by linarith : ∑ k, (2 * Real.pi * u k) ^ 2 = 0)
  have s0 := Fintype.linearIndependent_iff.1 (li (pow_eq_zero_iff two_ne_zero |>.1 t0)) s (cov_zero fun k => by simpa [hu, Real.pi_ne_zero] using u0 k (Finset.mem_univ _))
  simp [h0, s0] at e

def sph (n : ℕ) : Set (ℝ × (RealCoordinateIndex n → ℝ)) := {s | s.1 ^ 2 + ∑ j, s.2 j ^ 2 = 1}

theorem sph_le {s} (h : s ∈ sph n) : |s.1| ≤ 1 ∧ ∀ j, |s.2 j| ≤ 1 := by
  have e : s.1 ^ 2 + ∑ j, s.2 j ^ 2 = 1 := h
  refine ⟨(sq_le_one_iff_abs_le_one _).1 ?_, fun j => (sq_le_one_iff_abs_le_one _).1 ?_⟩
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (s.2 k)]
  · linarith [Finset.single_le_sum (s := Finset.univ) (fun k _ => sq_nonneg (s.2 k)) (Finset.mem_univ j), sq_nonneg s.1]

theorem sph_compact : IsCompact (sph n) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun s h =>
    mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨(sph_le h).1, (pi_norm_le_iff_of_nonneg zero_le_one).2 (sph_le h).2⟩)

theorem size_pos (m : RealCoordinateIndex n → ℤ) : 0 < size m := Real.sqrt_pos.2 (by positivity)

def pt (m : RealCoordinateIndex n → ℤ) : ℝ × (RealCoordinateIndex n → ℝ) := ((size m)⁻¹, fun j => (size m)⁻¹ * m j)

theorem pt_mem (m : RealCoordinateIndex n → ℤ) : pt m ∈ sph n := by
  have : size m ^ 2 = 1 + ∑ j, (m j : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  change (size m)⁻¹ ^ 2 + ∑ j, ((size m)⁻¹ * m j) ^ 2 = 1
  simp only [mul_pow, ← Finset.mul_sum]
  rw [← mul_one_add, ← this, ← mul_pow, inv_mul_cancel₀ (size_pos m).ne', one_pow]

def cf (k : (RealCoordinateIndex n × RealCoordinateIndex n) ⊕ Bool) (s : ℝ × (RealCoordinateIndex n → ℝ)) : ℂ := k.elim (fun i => -(2 * Real.pi * I * s.2 i.1 * (2 * Real.pi * I * s.2 i.2))) fun b => cond b (s.1 ^ 2) 1

theorem continuous_coefficient₂ (k) : Continuous (cf (n := n) k) := by
  rcases k with i | _ | _ <;> unfold cf <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false] <;> fun_prop

end Pack
open Pack Ops

theorem Pack.packets : St_packets := by
  intro n X _ _ _ _ _ M J T L O Q hQ y θ a hy hθ ha li r
  let g (k : (RealCoordinateIndex n × RealCoordinateIndex n) ⊕ Bool) (x : X) : ℂ := k.elim (fun i => dot (M.df (y i.1 ·) x) (M.df (y i.2 ·) x)) fun b => cond b 1 (θ x ^ 2)
  have hg k : M.Fn (g k) := by
    rcases k with i | _ | _
    · exact dot_fn J T (ι_df (hy _)) (ι_df (hy _))
    · exact congr_mem (mul_mem hθ hθ) fun x => by simp [g, smul_smul, pow_two, -Complex.coe_smul]
    · exact congr_mem (one_mem _) fun x => by simp [g]
  let q s x := ∑ k, cf k s * g k x
  let η (s : ℝ × (RealCoordinateIndex n → ℝ)) x := ∑ j, (2 * Real.pi * I * s.2 j : ℂ) • M.df (y j ·) x
  have eq s x : q s x = s.1 ^ 2 - dot (η s x) (η s x) + θ x ^ 2 := by
    have : dot (η s x) (η s x) = ∑ i : RealCoordinateIndex n × RealCoordinateIndex n, (2 * Real.pi * I * s.2 i.1 * (2 * Real.pi * I * s.2 i.2)) * dot (M.df (y i.1 ·) x) (M.df (y i.2 ·) x) := by
      simp only [η, dot, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [q, this, Fintype.sum_sum_type, Fintype.sum_bool, cf, g, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, neg_mul, Finset.sum_neg_distrib]
    ring
  have ne s (hs : s ∈ sph n) x : q s x ≠ 0 := eq s x ▸ symbol_ne _ (fun j => df_real L (hy j) x) _ (li x) _ _ hs
  have qc : Continuous fun z : (ℝ × (RealCoordinateIndex n → ℝ)) × X => q z.1 z.2 :=
    continuous_finsetSum _ fun k _ => ((continuous_coefficient₂ k).comp continuous_fst).mul ((L.cont (hg k)).comp continuous_snd)
  obtain ⟨P, hP⟩ := (sph_compact.prod isCompact_univ).exists_bound_of_continuousOn (qc.continuousOn.inv₀ fun z hz => ne _ hz.1 _)
  obtain ⟨C, hC⟩ := (sph_compact (n := n)).exists_bound_of_continuousOn (continuous_pi continuous_coefficient₂).continuousOn
  let p m : X → ℂ := Inv.inv ∘ q (pt m)
  have hp m := L.comp (F := Inv.inv) (lin (cf · (pt m)) hg).1 fun x => contDiffAt_inv ℝ (ne _ (pt_mem m) x)
  let ε (m : RealCoordinateIndex n → ℤ) : X → ℂ := Complex.exp ∘ fun x => ∑ j, (2 * Real.pi * I * m j) * y j x
  have hε (m : RealCoordinateIndex n → ℤ) := L.comp (F := Complex.exp) (lin (fun j => 2 * Real.pi * I * m j) hy).1 fun x => Complex.contDiff_exp.contDiffAt
  have eη (m : RealCoordinateIndex n → ℤ) x : ((pt m).1 : ℂ) • ∑ j, (2 * Real.pi * I * m j : ℂ) • M.df (y j ·) x = η (pt m) x := by
    simp only [η, Finset.smul_sum, smul_smul, pt]
    exact Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
  obtain ⟨b, b', h1, h2, e⟩ := Fam.main (θ := θ) (ε := ε) (p := p) J hQ hθ (fun m => (hε m).1) (fun m => (hp m).1) (fun m x => ∑ j, (2 * Real.pi * I * m j : ℂ) • M.df (y j ·) x)
    (fun m x => by rw [(hε m).2, chain (Complex.hasDerivAt_exp _), (lin _ hy).2]; rfl)
    (fun u hu => (hu.family_clifford_mul L O (fun k m => cf k (pt m)) C (fun k m => (norm_le_pi_norm (cf · (pt m)) k).trans (hC _ (pt_mem m))) hg).inv.inv.neg.congr fun m x => by
      rw [(hp m).2, chain (hasDerivAt_inv (ne _ (pt_mem m) x)), (lin _ hg).2, map_smul, LinearMap.smul_apply, smul_smul, neg_smul, pow_two, mul_inv]; rfl)
    (fun m => (pt m).1) (fun m => by simpa using (sph_le (pt_mem m)).1)
    (fun u hu => (hu.family_clifford_mul L O (fun j m => 2 * Real.pi * I * (pt m).2 j) (‖2 * Real.pi * I‖ * 1) (fun j m => norm_mul_le_of_le le_rfl (by simpa using (sph_le (pt_mem m)).2 j)) hy).congr fun m x => by rw [eη])
    (fun m x h => by
      have := eq (pt m) x
      rw [h, Complex.ofReal_zero, zero_pow two_ne_zero, add_zero] at this
      rw [eη, ← this]; exact inv_mul_cancel₀ (ne _ (pt_mem m) x))
    r (fun m => ⟨_, smul_mem' (hε m).1 a.2⟩) (.base a ha)
  have n1 m x : ‖ε m x‖ ≤ 1 := by simp [ε, Complex.norm_exp]
  have n2 m x : ‖p m x‖ ≤ P := hP (pt m, x) ⟨pt_mem m, trivial⟩
  obtain ⟨C1, k1⟩ := Fam.bound L O n1 n2 h1 h1
  obtain ⟨C2, k2⟩ := Fam.bound L O n1 n2 h2 h2
  refine ⟨max C1 C2, fun m => ⟨b m, b' m, fun x => ⟨le_max_of_le_left (k1 m x), le_max_of_le_right (k2 m x), ?_⟩⟩⟩
  have : ε m x • a.1 x = ((pt m).1 : ℂ) ^ r • ((Q ^ r) (b m) + b' m).1 x := congr(($(e m)).1 x)
  rw [mul_smul, show Complex.exp _ = ε m x by simp [ε, Finset.mul_sum, mul_assoc], this, smul_smul, ← mul_pow]
  simp [pt, (size_pos m).ne']

end GeneralLinearForms.KahlerHodge
