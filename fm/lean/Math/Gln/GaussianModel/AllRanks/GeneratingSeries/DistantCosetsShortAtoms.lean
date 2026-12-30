import Gln.GaussianModel.AllRanks.GeneratingSeries.Expansion
import Gln.GaussianModel.AllRanks.GeneratingSeries.Theta
import Gln.GaussianModel.AllRanks.Chart.Tails

noncomputable section

namespace Grand.Series

open Limit Tube 𝔸 Matrix Converse MeasureTheory
open Test (toComplex transform)
open scoped SchwartzMap FourierTransform ComplexConjugate

variable {n k M : ℕ} [NeZero M] {ι : Type} [Fintype ι] {s e : Bool} {T : ℝ}

theorem coe_tens_probe (Φ : 𝓢(Euc ι, ℂ)) (s m) : ⇑(tens Φ (probe s M m)) = fun x => probe s M m (finite x) * Φ (real x) := (level_testFunction (NeZero.ne M) m s).coe_tens Φ
theorem level_tens_probe_dvd (Φ : 𝓢(Euc ι, ℂ)) (s m) : (tens Φ (probe s M m)).level ∣ M := (level_testFunction (NeZero.ne M) m s).dvd Φ

theorem seminorm_tens_probe_le (Φ : 𝓢(Euc ι, ℂ)) (s m l) : (tens Φ (probe s M m)).seminorm l ≤ Schwartz.size l Φ := Test.seminorm_le_iff.2 fun y => by
  rw [show (tens Φ (probe s M m)).slice y = probe s M m y • Φ by ext; simp [coe_tens_probe], Schwartz.size_smul]
  refine mul_le_of_le_one_left (Schwartz.size_nonneg _ _) ?_
  cases s <;> simp only [probe, cond, coset, char] <;> split_ifs <;> simp
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 NeZero.one_le))

omit [NeZero M] in
theorem probe_eq_prod_columns (s) (m : ι × Fin k → ℤ) (y) : probe s M m y = ∏ c, probe s M (fun i => m (i, c)) fun i => y (i, c) := by
  classical
  have mem (q) (y : ι × Fin k → 𝔸f) : y ∈ lattice _ q ↔ ∀ c, (fun i => y (i, c)) ∈ lattice ι q := by simpa only [mem_lattice, Prod.forall] using forall_comm
  cases s <;> simp only [probe, cond, coset, char, Finset.prod_ite_zero, Finset.mem_univ, true_implies]
  · exact if_congr (mem _ _) Finset.prod_const_one.symm rfl
  refine if_congr (mem _ _) ?_ rfl
  have (t : Finset (Fin k)) (f : Fin k → 𝔸f) : (psi (0, ∑ c ∈ t, f c) : ℂ) = ∏ c ∈ t, (psi (0, f c) : ℂ) := by
    induction t using Finset.cons_induction with
    | empty => simp [Prod.mk_zero_zero]
    | cons c t _ ih => rw [Finset.sum_cons, Finset.prod_cons, ← ih, ← coe_psi_add]; simp
  rw [Finset.prod_mul_distrib, ← this, dotProduct, Fintype.sum_prod_type_right, Fin.prod_const, Fintype.card_prod, Fintype.card_fin, pow_mul, inv_pow]; rfl

def partOf (e : Bool) : ℂ →L[ℝ] ℝ := bif e then Complex.imCLM else Complex.reCLM

variable (M) in
def columnRealImagPart (s : Bool) (m : ι → ℤ) (e : Bool) (φ : Test ι ℝ) : Test ι ℝ := Test.map (partOf e) (tens ((toComplex φ).slice 0) (probe s M m))

theorem level_columnRealImagPart (s) (m : ι → ℤ) (e φ) : (columnRealImagPart M s m e φ).level ∣ M := (Test.level_map_dvd _ _).trans (level_tens_probe_dvd _ s m)

theorem seminorm_columnRealImagPart (s) (m : ι → ℤ) (e φ l) : (columnRealImagPart M s m e φ).seminorm l ≤ φ.seminorm l := by
  grw [columnRealImagPart, Test.seminorm_map_le, seminorm_tens_probe_le, Test.seminorm_le_iff.1 le_rfl, toComplex, Test.seminorm_map_le]
  cases e <;> simp [partOf]

theorem tens_prodTest (φ : Fin k → Test ι ℝ) (s m) : tens ((prodTest φ).slice 0) (probe s M m) =
    ∑ e : Fin k → Bool, (∏ c, bif e c then Complex.I else 1) • prodTest fun c => columnRealImagPart M s (fun i => m (i, c)) (e c) (φ c) := by
  ext x
  simp only [coe_tens_probe, Test.slice_apply, prodTest_apply, probe_eq_prod_columns s m, Test.sum_apply, Test.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun c e => (bif e then Complex.I else 1) * (columnRealImagPart M s (fun i => m (i, c)) e (φ c) fun i => x (i, c) : ℂ)]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [Fintype.sum_bool, columnRealImagPart, Test.map_apply, partOf, cond, Complex.imCLM_apply, Complex.reCLM_apply]
  rw [one_mul, add_comm, mul_comm Complex.I, Complex.re_add_im, coe_tens_probe]; rfl

theorem Expansion.probe {Φ : 𝓢(Euc (ι × Fin k), ℂ)} (E : Expansion 1 (Test.cell Φ 0 1)) (s m) :
    Test.Sums (fun j => E.coeff j • tens ((prodTest (E.fn j)).slice 0) (probe s M m)) M (tens Φ (probe s M m)) :=
  sums_of E.counted E.negligible (fun _ => level_tens_probe_dvd _ s m)
    (fun l => (Uniformly.prodTest E.uniformly l).imp fun _ a j => (seminorm_tens_probe_le _ s m l).trans (Test.seminorm_le_iff.1 (a j) 0)) fun x => by
      simpa [coe_tens_probe, Test.cell_apply, mul_left_comm] using (E.hasSum (𝔸.vec (real x) 0)).mul_left (Series.probe s M m (finite x))

theorem transform_char (Φ : 𝓢(Euc ι, ℂ)) {m ξ} (z : transform (tens Φ (probe true M m)) ξ ≠ 0) : finite ξ - ratToFinite (frac M m) ∈ lattice ι M := by
  classical
  refine mem_lattice.2 fun i => ?_
  let y : ι → 𝔸f := Pi.single i (algebraMap ℚ 𝔸f (M : ℚ)⁻¹)
  have mem : y ∈ lattice ι (M : ℚ)⁻¹ := mem_lattice.2 fun j => by
    simp only [y, Pi.single_apply]; split_ifs; exacts [algebraMap_mem_multiples.2 ⟨1, by simp⟩, zero_mem _]
  have key : (psi (0, (ratToFinite (frac M m) - finite ξ) ⬝ᵥ y) : ℂ) = 1 := (mul_eq_right₀ z).1 <| by
    rw [Test.transform_apply, ← integral_const_mul]
    refine Eq.trans (congrArg _ (funext fun x => ?_)) (integral_add_right_eq_self _ (𝔸.vec 0 y))
    have : ξ ⬝ᵥ 𝔸.vec 0 y = (0, finite ξ ⬝ᵥ y) := by ext <;> simp [dotProduct, Prod.fst_sum, Prod.snd_sum]
    rw [coe_tens_probe]
    simp only [probe, cond, char, map_add, finite_vec, real_vec, add_zero, add_mem_cancel_right mem, dotProduct_add, this, sub_dotProduct, smul_eq_mul]
    have (a b : 𝔸f) : (psi (0, a + b) : ℂ) = psi (0, a) * psi (0, b) := by rw [← coe_psi_add]; simp
    rw [neg_add, coe_psi_add, sub_eq_add_neg, this, this, show -((0, finite ξ ⬝ᵥ y) : 𝔸) = (0, -(finite ξ ⬝ᵥ y)) by simp]
    split_ifs <;> ring
  rw [Circle.coe_eq_one, psi_finite_eq_one, dotProduct_single, mul_comm, ← Algebra.smul_def, ← mem_multiples_iff (by simp [NeZero.ne M])] at key
  simpa only [Pi.sub_apply, neg_sub] using neg_mem key

theorem toComplex_columnRealImagPart (m : ι → ℤ) (e φ) : ∃ a b : ℂ,
    toComplex (columnRealImagPart M true m e φ) = a • tens ((toComplex φ).slice 0) (probe true M m) + b • tens ((toComplex φ).slice 0) (probe true M (-m)) := by
  obtain ⟨a, b, h⟩ : ∃ a b : ℂ, ∀ z, partOf e z = a * z + b * conj z := by
    cases e
    exacts [⟨2⁻¹, 2⁻¹, fun z => z.re_eq_add_conj.trans (by ring)⟩, ⟨(2 * .I)⁻¹, -(2 * .I)⁻¹, fun z => z.im_eq_sub_conj.trans (by ring)⟩]
  have (y : ι → 𝔸f) : probe true M (-m) y = conj (probe true M m y) := by
    simp only [probe, cond, char, show frac M (-m) = -frac M m by ext; simp [frac]]
    split_ifs <;> simp [conj_psi]
  exact ⟨a, b, Test.ext fun x => (h _).trans (by simp [coe_tens_probe, this])⟩

def formOf (s : Bool) (b : Box n) : Matrix (Fin n) (Fin n) ℝ := bif s then b.center.Q⁻¹ else b.center.Q

def Far {N : Window} (U : Chart n N) (T : ℝ) (φ : Test (Fin n) ℝ) : Bool → Prop
  | false => U.Misses T φ ∧ φ.slice 0 = 0
  | true => U.DualMisses T φ.mirror ∧ φ.mirror.slice 0 = 0

theorem cell_eq {A : Matrix (Fin n) (Fin n) Zhat} {a m} (h : A.map Zhat.subtype *ᵥ (Window.sym M).lift a - ratToFinite (frac M m) ∈ lattice _ M) :
    A.map (Window.sym M).residue *ᵥ a = fun i => (m i : ZMod (M ^ 2)) := funext fun i => by
  have := (Zero.over_sub_mem (M := M) (z := A *ᵥ fun i => (a i).val) (w := fun i => m i)).1 (by
    convert h using 2 <;> ext i
    · simp [Zero.divide, mulVec, dotProduct, Window.lift, Test.cellPoint, Algebra.smul_def, Finset.mul_sum, mul_left_comm, -ZMod.natCast_val]
    · simp [Zero.divide, frac, Algebra.smul_def]) i
  simp only [mulVec, dotProduct, map_sum, map_mul, map_natCast, map_intCast] at this
  simpa [mulVec, dotProduct] using this

theorem finite_mulVec (A : Matrix ι ι 𝔸) (x) : finite (A *ᵥ x) = A.map Prod.snd *ᵥ finite x := funext ((RingHom.snd ℝ 𝔸f).map_mulVec A x)

theorem far_smul_columnRealImagPart {U : Chart n (.sym M)} {l} (lift : IsLift U l) {m} (p : 0 < T) (h : ∀ c, T ≤ quad (formOf s U.box) ((M : ℝ)⁻¹ • zr m + (M : ℝ) • zr c)) (e φ) :
    Far U T (leftGL l • columnRealImagPart M s m e φ) s := by
  classical
  have ne : (M : ℝ) ≠ 0 := by simp [NeZero.ne M]
  have le {t : Fin n → ℤ} (q : (fun i => (t i : ZMod (M ^ 2))) = fun i => (m i : ZMod (M ^ 2))) : T ≤ quad (formOf s U.box) ((M : ℝ)⁻¹ • pt t) := by
    choose c q using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun q i).symm
    refine (h c).trans_eq (congrArg _ (funext fun i => ?_))
    simp [eq_add_of_sub_eq (q i)]; field_simp; ring
  have cell : U.datum.cell = l.1.map (Window.sym M).residue := congrArg Datum.cell lift
  cases s
  · have key (t : Fin n → ℤ) (lt : quad U.box.center.Q ((M : ℝ)⁻¹ • pt t) < T) (u) :
        (leftGL l • columnRealImagPart M false m e φ) ((Window.sym M).point (u, U.datum.cell *ᵥ fun i => t i)) = 0 := by
      rw [Test.act_apply, columnRealImagPart, Test.map_apply, coe_tens_probe]
      refine (congrArg _ (mul_eq_zero_of_left (ite_eq_right fun c => lt.not_ge (le ?_)) _)).trans (map_zero _)
      rw [finite_mulVec, ← map_inv] at c
      rw [← cell_eq (A := l⁻¹.1) c, cell, mulVec_mulVec, ← Matrix.map_mul, l.inv_mul]; simp
    exact ⟨fun t _ => key t, SchwartzMap.ext fun u => by simpa [Window.point, ← Pi.zero_def] using key 0 (by simpa [quad]) u⟩
  · have key (t : Fin n → ℤ) (lt : quad U.box.center.Q⁻¹ ((M : ℝ)⁻¹ • pt t) < T) (u a) (q : a ᵥ* U.datum.cell = fun i => (t i : ZMod (M ^ 2))) :
        (leftGL l • columnRealImagPart M true m e φ).mirror ((Window.sym M).point (u, a)) = 0 := by
      have one {m} (z : transform (tens ((toComplex φ).slice 0) (probe true M m)) ((leftGL l).1ᵀ *ᵥ (Window.sym M).point (u, a)) ≠ 0) :
          (fun i => (t i : ZMod (M ^ 2))) = fun i => (m i : ZMod (M ^ 2)) := by
        have c := transform_char _ z
        rw [finite_mulVec] at c
        rw [← cell_eq (A := l.1ᵀ) c, ← q, cell, transpose_map, mulVec_transpose]
      obtain ⟨α, β, eq⟩ := toComplex_columnRealImagPart (M := M) m e φ
      rw [Test.mirror_apply, show toComplex (leftGL l • columnRealImagPart M true m e φ) = leftGL l • toComplex (columnRealImagPart M true m e φ) from rfl, Test.transform_act, eq]
      have neg : quad (formOf true U.box) ((M : ℝ)⁻¹ • pt (-t)) = quad U.box.center.Q⁻¹ ((M : ℝ)⁻¹ • pt t) := by
        simp [quad, formOf, show pt (-t) = -pt t by ext; simp, mulVec_neg]
      have first := not_not.1 (mt (one (m := m)) fun c => lt.not_ge (le c))
      have second := not_not.1 (mt (one (m := -m)) fun c => lt.not_ge (neg ▸ le (t := -t) (funext fun i => by simp [congrFun c i])))
      simp only [map_add, map_smul, Test.add_apply, Test.smul_apply, first, second, smul_zero, add_zero, Complex.zero_re]
    exact ⟨fun t _ => key t, SchwartzMap.ext fun u => by simpa [Window.point] using key 0 (by simpa [quad]) u 0 (by simp [← Pi.zero_def])⟩

theorem chartTestFunction_prod {U : Chart n (.sym M)} {l} (h : IsLift U l) {φ : Fin k → Test (Fin n) ℝ} (v : ∀ c, (φ c).level ∣ M) :
    chartTestFunction U (prodTest φ) = prodTest fun c => leftGL l • φ c := ext_mat fun X => by
  rw [h.sheet (level_prodTest v), Test.mat_slide, Units.val_one, Matrix.mul_one, map_inv]
  simp only [Test.mat, prodTest_apply, Test.act_apply]; rfl

omit [NeZero M] in
theorem level_act (l : GL (Fin n) Zhat) {φ : Test (Fin n) ℝ} (h : φ.level ∣ M) : (leftGL l • φ).level ∣ M := (Test.level_act_dvd ⟨l, rfl⟩ φ).trans h

theorem slice_act (l : GL (Fin n) Zhat) (φ : Test (Fin n) ℝ) (y) : (leftGL l • φ).slice y = φ.slice (l⁻¹.1.map Zhat.subtype *ᵥ y) := SchwartzMap.ext fun u => by
  rw [Test.slice_apply, Test.act_apply, ← map_inv, leftGL, MonoidHom.mk'_apply, joinGL_mulVec, Units.val_one, one_mulVec]; rfl

theorem seminorm_act (l : GL (Fin n) Zhat) (φ : Test (Fin n) ℝ) (r) : (leftGL l • φ).seminorm r ≤ φ.seminorm r :=
  Test.seminorm_le_iff.2 fun y => slice_act l φ y ▸ Test.seminorm_le_iff.1 le_rfl _

section

open Zero (len)

variable (s) (b : Box n)

theorem formOf_nonneg : (formOf s b).PosSemidef := by cases s; exacts [b.center_le.posDef.posSemidef, b.center_le.posDef.inv.posSemidef]

theorem formOf_le (t) : t ⬝ᵥ t ≤ b.height * quad (formOf s b) t ∧ quad (formOf s b) t ≤ b.height * (t ⬝ᵥ t) := by
  have h := b.center_le
  have e (t : Fin n → ℝ) : quad 1 t = t ⬝ᵥ t := by simp [quad]
  cases s
  · exact ⟨h.lower t, h.upper t⟩
  · exact ⟨by simpa only [inv_one, e] using! quad_inv_le .one h.posDef b.height_pos (fun t => e t ▸ h.upper t) t,
      by simpa only [inv_one, e] using! quad_inv_le h.posDef .one b.height_pos (fun t => e t ▸ h.lower t) t⟩

theorem len_le (x : Fin n × Fin k → ℝ) : len (formOf s b) x ≤ k * n * b.height * ‖x‖ ^ 2 := by
  have := b.height_pos
  calc _ ≤ ∑ _ : Fin k, b.height * (n * (‖x‖ * ‖x‖)) := Finset.sum_le_sum fun c _ => by
        have : ‖fun i => x (i, c)‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm x _
        grw [(formOf_le s b _).2, le_abs_self (_ ⬝ᵥ _), Converse.abs_dot_le, Fintype.card_fin]
        gcongr
    _ = _ := by simp; ring

def weightOf (x : Fin n × Fin k → ℝ) : ℝ := 1 + b.center.q'.trace + len (formOf s b) x

theorem blur_nonneg : 0 ≤ b.center.q'.trace := b.center_le.q'.trace_nonneg

theorem blur_le : b.center.q'.trace ≤ n * (2 * b.height) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans ((b.center.abs_q'_le i i).trans b.center_le.norm_le)).trans (by simp)

theorem weight_weightOf : Weight ((2 * (k * n) + 1) * b.height) (weightOf (k := k) s b) := by
  have o := b.one_le
  have q := blur_nonneg b
  have p (x : Fin n × Fin k → ℝ) := Zero.len_nonneg (formOf_nonneg s b) x
  have r : b.height ≤ (2 * (k * n) + 1) * b.height := le_mul_of_one_le_left b.height_pos.le (by simp; positivity)
  refine ⟨o.trans r, fun x => by rw [weightOf]; linarith [p x], fun x => ?_, fun {x y} h => ?_⟩
  · have := p x
    grw [weightOf, ← r, ← le_div_iff₀' two_pos, pi_norm_le_iff_of_nonneg (by positivity)]
    rintro ⟨i, c⟩
    have u := ((Finset.single_le_sum (fun j _ => mul_self_nonneg (x (j, c))) (Finset.mem_univ i)).trans (formOf_le s b _).1).trans
      (mul_le_mul_of_nonneg_left (Zero.le_len (formOf_nonneg s b) x c) b.height_pos.le)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x (i, c)| - 1), abs_mul_abs_self (x (i, c))]
  · have u : len (formOf s b) x ≤ 2 * len (formOf s b) y + 2 * len (formOf s b) (y - x) := by
      simp only [len, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => le_of_eq_of_le (congrArg _ (by ext; simp)) (quad_sub_le (formOf_nonneg s b) _ _)
    have v := len_le s b (y - x)
    have w := (le_mul_of_one_le_left (norm_nonneg (x - y)) (o.trans r)).trans h
    rw [norm_sub_rev] at v
    rw [weightOf, weightOf]
    nlinarith [mul_le_mul h w (norm_nonneg _) zero_le_one, mul_nonneg b.height_pos.le (sq_nonneg ‖x - y‖)]

variable (M) in
theorem least_le (m : Fin n × Fin k → ℤ) : least (weightOf s b) M m ≤ 1 + n * (2 * b.height) + k * n * b.height * M ^ 2 := by
  have := b.height_pos
  have p := NeZero.pos M
  grw [(weight_weightOf s b).least_le M m fun i => -(m i / M ^ 2), weightOf, blur_le, len_le]
  gcongr
  refine (pi_norm_le_iff_of_nonneg M.cast_nonneg).2 fun i => ?_
  have u : (0 : ℝ) ≤ (m i % M ^ 2 : ℤ) := mod_cast Int.emod_nonneg _ (by positivity)
  have v : ((m i % M ^ 2 : ℤ) : ℝ) ≤ M ^ 2 := (Int.cast_le.2 (Int.emod_lt_of_pos (m i) (by positivity : (0 : ℤ) < M ^ 2)).le).trans (by simp)
  rw [show ((M : ℝ)⁻¹ • zr m + (M : ℝ) • zr fun i => -(m i / M ^ 2)) i = (m i % M ^ 2 : ℤ) / M by simp [Int.emod_def]; field_simp; ring,
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

variable (M) in
omit [NeZero M] in
theorem exists_column [NeZero k] (m : Fin n × Fin k → ℤ) : ∃ a, ∀ c,
    least (weightOf s b) M m - (1 + b.center.q'.trace) ≤ k * quad (formOf s b) ((M : ℝ)⁻¹ • zr (fun i => m (i, a)) + (M : ℝ) • zr c) := by
  by_contra! h
  choose c h using h
  have u := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
  rw [← Finset.mul_sum, Fin.sum_const, nsmul_eq_mul] at u
  exact (lt_of_mul_lt_mul_left u k.cast_nonneg).not_ge (sub_le_iff_le_add'.2 ((weight_weightOf s b).least_le M m fun p => c p.2 p.1))

end

end Grand.Series
