import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerIdentity

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext
open Complex (I)

noncomputable section
namespace GeneralLinearForms.KahlerHodge
namespace DifferentialAdjoint
variable {n : ℕ} {X : Type} [TopologicalSpace X] {M : Kahler n X} (O : M.Ops)

theorem ext {a b : M.Ω} (h : ∀ x, a.1 x = b.1 x) : a = b := Subtype.ext (funext h)
theorem mul_at (a b : M.Ω) (x) : (a * b).1 x = a.1 x * b.1 x := rfl
theorem add_at (a b : M.Ω) (x) : (a + b).1 x = a.1 x + b.1 x := rfl
theorem sub_at (a b : M.Ω) (x) : (a - b).1 x = a.1 x - b.1 x := rfl
theorem neg_at (a : M.Ω) (x) : (-a).1 x = -a.1 x := rfl
theorem smul_at (c : ℂ) (b : M.Ω) (x) : (c • b).1 x = c • b.1 x := rfl
theorem pow_at (j : ℕ) (x) : (M.k ^ j).1 x = om n ^ j := by rw [← M.k_eq x]; rfl
theorem fn_at {f} (h : M.Fn f) (a : M.Ω) (x) : (⟨_, h⟩ * a : M.Ω).1 x = f x • a.1 x := by rw [mul_at, smul_one_mul]

abbrev ml (a : M.Ω) : Module.End ℂ M.Ω := LinearMap.mulLeft ℂ a
abbrev s (z : ℂ) : Module.End ℂ M.Ω := (O.S z).toLinearMap
def D' : Module.End ℂ M.Ω := s O I * M.D * s O (-I)
def δ : Module.End ℂ M.Ω := D' O * O.Λ - O.Λ * D' O
theorem D'_apply (a) : D' O a = O.S I (M.D (O.S (-I) a)) := rfl

theorem scalarAction_scalarAction (z z' a) : O.S z (O.S z' a) = O.S (z' * z) a := ext fun x => by rw [O.S_eq, O.S_eq, O.S_eq, scale_scale]
theorem S1 (a) : O.S 1 a = a := ext fun x => by rw [O.S_eq, scale, one_smul, Ext.map_id]
theorem S_fn {f} (h : M.Fn f) (z) : O.S z ⟨_, h⟩ = ⟨_, h⟩ := ext fun x => by rw [O.S_eq, map_smul, map_one]
theorem scalarAction_I_neg_I (a) : O.S I (O.S (-I) a) = a := by rw [scalarAction_scalarAction]; simpa using S1 O a
theorem scalarAction_neg_I_I (a) : O.S (-I) (O.S I a) = a := by rw [scalarAction_scalarAction]; simpa using S1 O a
theorem sD (z) : s O z * M.D = ((z.re : ℂ) • M.D + (z.im : ℂ) • D' O) * s O z := LinearMap.ext (O.turn z)
theorem sD' (z) : s O z * D' O = ((z.re : ℂ) • D' O - (z.im : ℂ) • M.D) * s O z := LinearMap.ext fun a => by
  have := O.turn (-1) (O.S (-1) (O.S z a))
  change O.S z (D' O a) = (z.re : ℂ) • D' O (O.S z a) - (z.im : ℂ) • M.D (O.S z a)
  rw [D'_apply, scalarAction_scalarAction, mul_comm, ← scalarAction_scalarAction, O.turn z, map_add, map_smul, map_smul, D'_apply, scalarAction_scalarAction O I I, scalarAction_scalarAction, scalarAction_scalarAction, scalarAction_scalarAction, Complex.I_mul_I, mul_comm z]
  simp only [scalarAction_scalarAction] at this
  rw [show -I * z * -I = z * -1 by linear_combination z * Complex.I_mul_I, this]
  simp [sub_eq_add_neg]
include O in
theorem DD : M.D * M.D = 0 := LinearMap.ext O.sq
theorem DD' : D' O * D' O = 0 := LinearMap.ext fun a => by rw [Module.End.mul_apply, D'_apply, D'_apply, scalarAction_neg_I_I, O.sq, map_zero]; rfl
theorem D'D : D' O * M.D = -(M.D * D' O) := by
  have h := sD O (1 + I)
  have z : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have i : s O (1 + I) * s O (1 + I)⁻¹ = 1 := LinearMap.ext fun a => (scalarAction_scalarAction ..).trans (by rw [inv_mul_cancel₀ z]; exact S1 O a)
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, zero_add, Complex.ofReal_one, one_smul] at h
  have : (M.D + D' O) * (M.D + D' O) = 0 := by
    rw [← mul_one (_ * _), ← i, ← mul_assoc, mul_assoc _ _ (s O (1 + I)), ← h, ← mul_assoc, ← h, mul_assoc _ M.D M.D, DD O, mul_zero, zero_mul]
  rwa [add_mul, mul_add, mul_add, DD O, DD', zero_add, add_zero, add_comm, add_eq_zero_iff_eq_neg] at this

variable (T : St_top n)
include T O

theorem ΛS (z a) : O.Λ (O.S z a) = (z * conj z) • O.S z (O.Λ a) := ext fun x => by rw [O.Λ_eq, O.S_eq, T.lam_scale, smul_at, O.S_eq, O.Λ_eq]
theorem Sk (z) : O.S z M.k = (z * conj z) • M.k := ext fun x => by rw [O.S_eq, smul_at, M.k_eq, T.scaleKahlerForm]
theorem differential_kahler_mul (a) : M.D (M.k * a) = M.k * M.D a := by rw [O.leibniz, M.closed, Sk O T]; simp
theorem differential_kahlerForm_pow_mul (j : ℕ) (a) : M.D (M.k ^ j * a) = M.k ^ j * M.D a := by
  induction j with
  | zero => simp
  | succ j h => rw [pow_succ', mul_assoc, differential_kahler_mul O T, h, mul_assoc]
theorem D'k (a) : D' O (M.k * a) = M.k * D' O a := by simp [D'_apply, Sk O T, differential_kahler_mul O T]
theorem D'_pow (j : ℕ) : D' O (M.k ^ j) = 0 := by
  induction j with
  | zero => rw [pow_zero, D'_apply, map_one, show M.D 1 = 0 by simpa using O.leibniz 1 1, map_zero]
  | succ j h => rw [pow_succ', D'k O T, h, mul_zero]
theorem vol (j : ℕ) : δ O (M.k ^ j) = 0 := by
  change D' O (O.Λ _) - O.Λ (D' O _) = 0
  rw [D'_pow O T, map_zero, sub_zero]
  cases j with
  | zero => rw [show O.Λ (M.k ^ 0) = 0 from ext fun x => by rw [O.Λ_eq, pow_at]; simp [lam, LinearMap.sum_apply], map_zero]
  | succ j => rw [show O.Λ (M.k ^ (j + 1)) = ((j + 1) * (n - j) : ℂ) • M.k ^ j from ext fun x => by rw [O.Λ_eq, pow_at, T.lam_pow, smul_at, pow_at], map_smul, D'_pow O T, smul_zero]

theorem laplace (z) (h : z ≠ 0) : Commute (O.S z).toLinearMap (M.D * δ O + δ O * M.D) := by
  have e : (z.re : ℂ) * z.re + z.im * z.im = z * conj z := by rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; rfl
  exact turn (e ▸ mul_ne_zero h (by simpa)) (sD O z) (sD' O z) (e ▸ LinearMap.ext (ΛS O T z)) (DD O) (DD' O) (D'D O)

variable (L : M.Local)
include L

omit T in
theorem D_df {f} (h : M.Fn f) (a) : M.D (M.D ⟨_, h⟩ * a) = -(M.D ⟨_, h⟩ * M.D a) := by
  rw [O.leibniz, O.sq, show O.S (-1) (M.D ⟨_, h⟩) = -M.D ⟨_, h⟩ from ext fun x => by rw [O.S_eq, neg_at, L.d_fn, par_ι], zero_mul, zero_add, neg_mul]

theorem Λδ : O.Λ * δ O = δ O * O.Λ := by
  let H := ml M.k * O.Λ - O.Λ * ml M.k
  have Ha (a) : H a = M.k * O.Λ a - O.Λ (M.k * a) := rfl
  have Hx (a x) : (H a).1 x = num (a.1 x) - (n : ℂ) • a.1 x := by
    rw [Ha, sub_at, mul_at, O.Λ_eq, O.Λ_eq, mul_at, M.k_eq, T.adjointLefschetzKahlerFormMul]; abel
  have Hd {f} (h : M.Fn f) (a) : H (M.D ⟨_, h⟩ * a) = M.D ⟨_, h⟩ * a + M.D ⟨_, h⟩ * H a := ext fun x => by
    rw [Hx, add_at, mul_at, mul_at, Hx, L.d_fn, T.num_ι, mul_sub, mul_smul_comm]; abel
  have Hf {f} (h : M.Fn f) : H ⟨_, h⟩ = -((n : ℂ) • ⟨_, h⟩) := ext fun x => by rw [Hx]; simp [num]
  have H1 : H 1 = -((n : ℂ) • 1) := ext fun x => by rw [Hx]; simp [num]
  have HD (a) : H (M.D a) = M.D (H a) + M.D a := by
    refine L.induction (fun a => H (M.D a) = M.D (H a) + M.D a) (fun f h => ?_) (fun a b p q => ?_) (fun f h a p => ?_) a
    · have := Hd h 1
      rw [mul_one, H1] at this
      rw [this, Hf, map_neg, map_smul, mul_neg, mul_smul_comm, mul_one, add_comm]
    · simp only [map_add, p, q]; abel
    · rw [Hd, map_add, D_df O L, D_df O L, map_neg, Hd, p, mul_add]; abel
  have HS (z : ℂ) (e : z * conj z = 1) (a) : H (O.S z a) = O.S z (H a) := by
    have := ΛS O T z (M.k * a)
    rw [map_mul, Sk O T, e, one_smul, one_smul] at this
    rw [Ha, Ha, this, ΛS O T, e, one_smul, map_sub, map_mul (O.S z), Sk O T, e, one_smul]
  refine second (L := ml M.k) (H := H) (N := n + 1) rfl (LinearMap.ext fun a => ext fun x => ?_) (LinearMap.ext fun a => ?_) (LinearMap.ext fun a => (D'k O T a).symm) ?_
  · change (H (O.Λ a)).1 x - (O.Λ (H a)).1 x = -((2 : ℂ) • (O.Λ a).1 x)
    rw [Hx, O.Λ_eq, O.Λ_eq, Hx, T.num_lam, map_sub, map_smul]; abel
  · change H (D' O a) - D' O (H a) = D' O a
    rw [D'_apply, D'_apply, HS _ (by simp), HD, HS _ (by simp), map_add, add_sub_cancel_left]
  · have (j : ℕ) (a x) : ((O.Λ ^ j) a).1 x = (lam ^ j : Module.End ℂ _) (a.1 x) := by
      induction j with
      | zero => rfl
      | succ j h => rw [pow_succ', pow_succ', Module.End.mul_apply, O.Λ_eq, h]; rfl
    exact LinearMap.ext fun a => ext fun x => by rw [this, T.nil]; rfl

theorem exists_con {f} (h : M.Fn f) : ∃ c : Module.End ℂ M.Ω, (∀ a x, (c a).1 x = con (M.df f x) (a.1 x)) ∧ (∀ a, δ O (⟨_, h⟩ * a) = ⟨_, h⟩ * δ O a - c a) ∧ ∀ a, δ O (-c a) = c (δ O a) := by
  let e := O.S I (M.D ⟨_, h⟩)
  let c := O.Λ * ml e - ml e * O.Λ
  have ca (a) : c a = O.Λ (e * a) - e * O.Λ a := rfl
  have cx (a x) : (c a).1 x = con (M.df f x) (a.1 x) := by
    have : ((M.df f x).comp (I • .id ℝ _)).comp (I • .id ℝ _) = -M.df f x := by ext1 v; simp [smul_smul]
    rw [ca, sub_at, O.Λ_eq, mul_at, mul_at, O.Λ_eq, O.S_eq, L.d_fn, scale, map_ι, T.lam_ι, this]
    simp [con]
  have Df (a) : D' O (⟨_, h⟩ * a) = e * a + ⟨_, h⟩ * D' O a := by rw [D'_apply, map_mul, S_fn, O.leibniz, S_fn, map_add, map_mul, map_mul, scalarAction_I_neg_I, S_fn]; rfl
  have Λf (a) : O.Λ (⟨_, h⟩ * a) = ⟨_, h⟩ * O.Λ a := ext fun x => by rw [O.Λ_eq, fn_at, fn_at, O.Λ_eq, map_smul]
  refine ⟨c, cx, fun a => ?_, fun a => ?_⟩
  · change D' O (O.Λ _) - O.Λ (D' O _) = _ * (D' O (O.Λ _) - O.Λ (D' O _)) - _
    rw [Λf, Df, Df, map_add, Λf, ca, mul_sub]; abel
  · have := anti (D := D' O) (c := c) (δ := δ O) rfl rfl (LinearMap.ext fun a => ?_) (LinearMap.ext fun a => ext fun x => ?_) (Λδ O T L)
    · rw [map_neg, neg_eq_iff_add_eq_zero]; exact LinearMap.congr_fun this a
    · change D' O (e * a) + e * D' O a = 0
      rw [D'_apply, map_mul, scalarAction_neg_I_I, D_df O L, map_neg, map_mul, D'_apply, neg_add_cancel]
    · change (O.Λ (c a)).1 x = (c (O.Λ a)).1 x
      rw [O.Λ_eq, cx, cx, O.Λ_eq]
      exact LinearMap.congr_fun (T.lam_con _).eq _

end DifferentialAdjoint
open DifferentialAdjoint

theorem s_adjoint : St_adjoint := fun n X _ _ _ _ _ M J T L O μ V => by
  have := V.finite
  refine ⟨δ O, fun a => ?_, fun f h a x => ?_, vol O T n, laplace O T⟩
  swap
  · obtain ⟨c, cx, p, -⟩ := exists_con O T L h
    rw [LinearMap.add_apply, LinearMap.add_apply, p, O.leibniz, S_fn, add_at, add_at, add_at, sub_at, fn_at, fn_at, mul_at, L.d_fn, cx, smul_add]; abel
  have int (a b : M.Ω) : Integrable (fun x => ip (a.1 x) (b.1 x)) μ := (L.cont (O.innerProductMem a b)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have add (a a' b : M.Ω) : M.inn μ (a + a') b = M.inn μ a b + M.inn μ a' b :=
    .trans (by simp only [Kahler.inn, add_at, ← ExteriorInnerProduct.exteriorInnerLinear_apply, map_add, LinearMap.add_apply]) (integral_add (int ..) (int ..))
  have sub (a b b' : M.Ω) : M.inn μ a (b - b') = M.inn μ a b - M.inn μ a b' :=
    .trans (by simp only [Kahler.inn, sub_at, ← ExteriorInnerProduct.exteriorInnerLinear_apply, map_sub]) (integral_sub (int ..) (int ..))
  have neg (a b : M.Ω) : M.inn μ (-a) b = M.inn μ a (-b) := by simp only [Kahler.inn, neg_at, ← ExteriorInnerProduct.exteriorInnerLinear_apply, map_neg, LinearMap.neg_apply]
  have one (b) : M.inn μ 1 (δ O b) = 0 := by
    obtain ⟨κ, tr⟩ := T.trace
    have this (x : X) : ip ((1 : M.Ω).1 x) ((δ O b).1 x) = -κ * top ((M.D (M.k ^ (n - 1) * O.S (-I) b)).1 x) := by
      refine (J.one _).trans ?_
      change Ext.const ((D' O (O.Λ b)).1 x - (O.Λ (D' O b)).1 x) = _
      rw [D'_apply, D'_apply, ΛS O T, smul_at, O.S_eq, O.S_eq, map_sub, map_smul, scale, const_map, const_map, O.const, O.Λ_eq, tr, differential_kahlerForm_pow_mul O T, mul_at, pow_at]
      simp
    simp only [Kahler.inn, this]
    rw [integral_const_mul, V.stokes, mul_zero]
  have key {f} (h : M.Fn f) : ∃ c : Module.End ℂ M.Ω, (∀ a b, M.inn μ (M.D ⟨_, h⟩ * a) b = M.inn μ a (c b)) ∧ (∀ b, M.inn μ 1 (c b) = M.inn μ ⟨_, h⟩ (δ O b)) ∧ ∀ a, δ O (-c a) = c (δ O a) := by
    obtain ⟨g, dg⟩ := L.comp (F := Complex.conjCLE) h fun _ => Complex.conjCLE.contDiff.contDiffAt
    obtain ⟨c, cx, p, q⟩ := exists_con O T L g
    refine ⟨c, fun a b => ?_, fun b => ?_, q⟩
    · simp only [Kahler.inn, mul_at, L.d_fn h, J.adj, cx, dg, ContinuousLinearEquiv.fderiv, cj]
    · rw [show c b = ⟨_, g⟩ * δ O b - δ O (⟨_, g⟩ * b) by rw [p b, sub_sub_cancel], sub, one, sub_zero]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [fn_at g, ← ExteriorInnerProduct.exteriorInnerLinear_apply, ← ExteriorInnerProduct.exteriorInnerLinear_apply, map_smul, LinearMap.map_smulₛₗ₂]
      rfl
  refine L.induction (fun a => ∀ b, M.inn μ (M.D a) b = M.inn μ a (δ O b)) (fun f h b => ?_) (fun a a' p q b => ?_) (fun f h a p b => ?_) a
  · obtain ⟨c, u, v, -⟩ := key h
    rw [← v, ← u, mul_one]
  · rw [map_add, add, add, p, q]
  · obtain ⟨c, u, -, v⟩ := key h
    rw [D_df O L, ← mul_neg, u, neg, p, v, u]

end GeneralLinearForms.KahlerHodge
