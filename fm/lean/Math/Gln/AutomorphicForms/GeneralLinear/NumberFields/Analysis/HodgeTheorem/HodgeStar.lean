import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Hodge
variable {n : ℕ}

theorem exteriorInner_add_right (a b c : Ext (E n)) : ip a (b + c) = ip a b + ip a c := by simp [ip, mul_add, Finset.sum_add_distrib]
theorem exteriorInner_smul_right (a b : Ext (E n)) (z : ℂ) : ip a (z • b) = z * ip a b := by
  simp only [ip, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem exteriorInner_conj_symm (a b : Ext (E n)) : conj (ip a b) = ip b a := by simp [ip, mul_comm]
theorem exteriorInner_add_left (a b c : Ext (E n)) : ip (a + b) c = ip a c + ip b c := by rw [← exteriorInner_conj_symm, exteriorInner_add_right, map_add, exteriorInner_conj_symm, exteriorInner_conj_symm]
theorem exteriorInner_smul_left (a b : Ext (E n)) (z : ℂ) : ip (z • a) b = conj z * ip a b := by rw [← exteriorInner_conj_symm, exteriorInner_smul_right, map_mul, exteriorInner_conj_symm]
theorem exteriorInner_zero_right (a : Ext (E n)) : ip a 0 = 0 := by simp [ip]
theorem exteriorInner_self_nonneg (a : Ext (E n)) : ∃ t : ℝ, 0 ≤ t ∧ ip a a = t :=
  ⟨∑ r ∈ Finset.range (2 * n + 1), (r.factorial : ℝ)⁻¹ * ∑ l : Fin r → RealCoordinateIndex n, ‖pair (.ofFn (bs ∘ l)) a‖ ^ 2, by positivity, by simp [ip, Complex.conj_mul']⟩

theorem con_mul (w : Cov n) (a b) : con w (a * b) = con w a * b + scale (-1) a * con w b := by
  simp [con, contract_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

theorem ι_vol (ht : St_top n) (w : Cov n) : ι w * om n ^ n = 0 := by
  rw [← ((show Commute (om n) (ι w) from ht.central _).pow_left n).eq, ht.vol_mul]; simp

theorem ι_eq_zero (hi : ExteriorInnerProductProperties n) (ht : St_top n) {w : Cov n} (h : con w (om n ^ n) = 0) : ι w = 0 := by
  have c := hi.car w (cj w) (om n ^ n)
  rw [ι_vol ht, h, map_zero, mul_zero, sub_zero] at c
  have d : dot w (cj w) = 0 := (smul_eq_zero.1 c.symm).resolve_right fun e => ht.ne (by rw [top, e, exteriorInner_zero_right])
  refine hi.definite _ ?_
  have := hi.adj w 1 (ι w * 1)
  rw [hi.car, hi.one, show dot (cj w) w = dot w (cj w) by simp [dot, mul_comm], d] at this
  simpa using this

theorem top_scale (ht : St_top n) (a : Ext (E n)) : top (scale 2 a) = 2 ^ (2 * n) * top a := by
  have h := ht.top_map ((2 : ℂ) • .id ℝ (E n))
  have k := h (om n ^ n)
  change top (scale 2 _) = _ at k
  rw [map_pow, ht.scaleKahlerForm, smul_pow, top, exteriorInner_smul_right] at k
  rw [scale, h, ← mul_right_cancel₀ ht.ne k, pow_mul, map_ofNat, sq]

variable {X : Type} [TopologicalSpace X] {M : Kahler n X}

theorem k_pow (x) : (M.k ^ n).1 x = om n ^ n := by rw [← M.k_eq x]; rfl

theorem par_par (O : M.Ops) (a) : O.S (-1) (O.S (-1) a) = a := Subtype.ext (funext fun x => by simp [O.S_eq])

theorem d_par (O : M.Ops) (a) : M.D (O.S (-1) a) = -O.S (-1) (M.D a) := Subtype.ext (funext fun x => by
  rw [O.turn]
  change (M.D _).1 x = -(((-1 : ℂ).re : ℂ) • (M.D _).1 x + ((-1 : ℂ).im : ℂ) • (O.S _ _).1 x)
  generalize (M.D _).1 x = y, (O.S _ _).1 x = z
  simp)

theorem d_pow (O : M.Ops) (m : ℕ) : M.D (M.k ^ m) = 0 := by
  induction m with
  | zero => simpa using O.leibniz 1 1
  | succ m ih => rw [pow_succ, O.leibniz, ih, M.closed]; simp

theorem isDeg {p q a} (h : M.IsType p q a) : M.IsDeg (p + q) a := fun x => by rw [h, map_ofNat, pow_add]

theorem isDeg_sum {κ : Type} {s : Finset κ} {a : κ → M.Ω} {r} (h : ∀ t ∈ s, M.IsDeg r (a t)) : M.IsDeg r (∑ t ∈ s, a t) := fun x => by
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t m => h t m x

theorem star_fn (hi : ExteriorInnerProductProperties n) (ht : St_top n) (z : ℂ) (c : Ext (E n)) : top (((top (om n ^ n))⁻¹ • ((conj z • 1) * om n ^ n)) * c) = ip (z • 1) c := by
  have := ht.ne
  rw [exteriorInner_smul_left, hi.one, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, ht.vol_mul]
  simp only [top, exteriorInner_smul_right] at this ⊢
  field_simp

theorem star_ι (hi : ExteriorInnerProductProperties n) (ht : St_top n) (w : Cov n) {a b : Ext (E n)} (h : ∀ c, top (b * c) = ip a c) (c) :
    top (((-1 : ℂ) • con (cj w) (scale (-1) b)) * c) = ip (ι w * a) c := by
  have := ht.top_con (cj w) (scale (-1) b * c)
  rw [con_mul, top, exteriorInner_add_right, scale_scale, neg_mul_neg, one_mul, scale_one] at this
  rw [hi.adj, ← h, smul_mul_assoc, top, exteriorInner_smul_right, top]
  linear_combination -this

theorem exists_star (hi : ExteriorInnerProductProperties n) (ht : St_top n) (l : M.Local) (O : M.Ops) (a : M.Ω) : ∃ b : M.Ω, ∀ x c, top (b.1 x * c) = ip (a.1 x) c := by
  have cj' {f} (h : M.Fn f) := l.comp (F := Complex.conjCLE) h fun _ => Complex.conjCLE.contDiff.contDiffAt
  revert a
  apply l.induction
  · intro f h
    refine ⟨⟨_, M.Ω.smul_mem (M.Ω.mul_mem (cj' h).1 (M.k ^ n).2) (top (om n ^ n))⁻¹⟩, fun x c => ?_⟩
    rw [← star_fn hi ht, ← k_pow (M := M) x]
    rfl
  · rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun x c => ?_⟩
    change top ((u.1 x + v.1 x) * c) = ip (a.1 x + b.1 x) c
    rw [add_mul, exteriorInner_add_left, ← hu, ← hv, top, exteriorInner_add_right]; rfl
  · rintro f h a ⟨b, hb⟩
    have m : (fun x => ι (cj (M.df f x))) ∈ M.Ω := by
      have e : (M.D ⟨_, (cj' h).1⟩).1 = fun x => ι (cj (M.df f x)) := funext fun x => by
        rw [l.d_fn (cj' h).1, (cj' h).2, ContinuousLinearEquiv.fderiv]; rfl
      exact e ▸ (M.D ⟨_, (cj' h).1⟩).2
    refine ⟨⟨_, M.Ω.smul_mem (O.con_mem _ (O.S (-1) b) m) (-1 : ℂ)⟩, fun x c => ?_⟩
    have := star_ι hi ht (M.df f x) (hb x) c
    rw [← l.d_fn h, ← O.S_eq] at this
    exact this

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem conj_inn_symm (a b : M.Ω) : conj (M.inn μ a b) = M.inn μ b a := by simp only [Kahler.inn, ← integral_conj, exteriorInner_conj_symm]

theorem integrable (l : M.Local) (O : M.Ops) (v : M.Volume μ) (a b : M.Ω) : Integrable (fun x => ip (a.1 x) (b.1 x)) μ :=
  have := v.finite
  (l.cont (O.innerProductMem a b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def innerLinear (l : M.Local) (O : M.Ops) (v : M.Volume μ) (a : M.Ω) : M.Ω →ₗ[ℂ] ℂ where
  toFun := M.inn μ a
  map_add' b c := (integral_congr_ae (.of_forall fun _ => exteriorInner_add_right ..)).trans (integral_add (integrable l O v a b) (integrable l O v a c))
  map_smul' _ _ := (integral_congr_ae (.of_forall fun _ => exteriorInner_smul_right ..)).trans (integral_const_mul ..)

theorem eq_zero_of_inn_self_eq_zero (hi : ExteriorInnerProductProperties n) (l : M.Local) (O : M.Ops) (v : M.Volume μ) {a : M.Ω} (h : M.inn μ a a = 0) : a = 0 := by
  have := v.pos
  choose t pos e using fun x => exteriorInner_self_nonneg (a.1 x)
  have i := (integrable l O v a a).re
  have c := Complex.continuous_re.comp (l.cont (O.innerProductMem a a))
  simp only [Kahler.inn, e, Function.comp_def, Complex.ofReal_re, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_eq_zero] at h i c
  have z := (c.ae_eq_iff_eq μ continuous_zero).1 ((integral_eq_zero_iff_of_nonneg pos i).1 h)
  exact Subtype.ext (funext fun x => hi.definite _ (by rw [e, congrFun z x]; simp))

end GeneralLinearForms.KahlerHodge.Hodge
