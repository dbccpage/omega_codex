import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.BasicSymbols

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix
open scoped ContDiff

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι : Type} {x : Point n}

def beta (x : Point n) : Fin n → ℂ := x.2.2 ᵥ* (gm x)⁻¹
def tau (x : Point n) (i : Fin n) : ℂ := dualP i x
def rho (x : Point n) : ℝ := len x.2.1 ^ 2 * len (beta x) ^ 2
def rad (x : Point n) : ℝ := (1 + rho x) ^ (4⁻¹ : ℝ)
def dual (x : Point n) : Fin n → ℂ := ((len x.2.1 : ℂ) ^ 2 / (rad x ^ 3 + rho x : ℝ)) • star (beta x)
def perp (x : Point n) : Mat n := 1 - vecMulVec x.2.1 (tau x)
def frame (x : Point n) : Mat n := ((len x.2.1 : ℂ) / rad x) • (perp x * (1 - vecMulVec (dual x) (beta x)))

lemma beta_apply (i) : beta x i = βC i x := (βC_apply x i).symm
lemma beta_gm (hx : x ∈ dom n) : beta x ᵥ* gm x = x.2.2 := by simp [beta, inv_gm hx]
lemma beta_p : beta x ⬝ᵥ x.2.1 = yAt x := by simp only [dotProduct, beta_apply, yAt_eq]
lemma tau_p (hx : x ∈ dom n) : tau x ⬝ᵥ x.2.1 = 1 := sum_dualP hx
lemma tau_eq : tau x = ((len x.2.1 : ℂ) ^ 2)⁻¹ • star x.2.1 := by ext; simp [tau, dualP]
lemma len_dot (s : Fin n → ℂ) : s ⬝ᵥ star s = (len s : ℂ) ^ 2 := by rw [len_sq, dotProduct_comm]; rfl
lemma rho_nonneg (x : Point n) : 0 ≤ rho x := by unfold rho; positivity
lemma one_le_rad (x : Point n) : 1 ≤ rad x := Real.one_le_rpow (by linarith [rho_nonneg x]) (by norm_num)
lemma rad_pos (x : Point n) : 0 < rad x := one_pos.trans_le (one_le_rad x)

lemma outer_mulVec (a b c : Fin n → ℂ) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  simp [vecMulVec_mulVec]

lemma perp_mulVec (s) : perp x *ᵥ s = s - (tau x ⬝ᵥ s) • x.2.1 := by simp [perp, sub_mulVec, outer_mulVec]

lemma tau_perp (hx : x ∈ dom n) (s) : tau x ⬝ᵥ perp x *ᵥ s = 0 := by simp [perp_mulVec, tau_p hx]

lemma frame_mulVec (c) : frame x *ᵥ c = ((len x.2.1 : ℂ) / rad x) • perp x *ᵥ (c - (beta x ⬝ᵥ c) • dual x) := by
  simp only [frame, smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, outer_mulVec]

lemma tau_frame (hx : x ∈ dom n) (c) : tau x ⬝ᵥ frame x *ᵥ c = 0 := by
  simp only [frame_mulVec, dotProduct_smul, tau_perp hx, smul_zero]

lemma norm_le_len (s : Fin n → ℂ) : ‖s‖ ≤ len s := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖s i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i))

lemma size_parts {H} (h : size x ≤ H) : ‖x.2.1‖ ≤ H ∧ ‖x.2.1‖⁻¹ ≤ H ∧ ‖detAt x‖ + ‖detAt x‖⁻¹ + ‖yAt x‖ ≤ H := by
  unfold size at h
  have : 0 ≤ ‖x.2.1‖⁻¹ ∧ 0 ≤ ‖x.2.1‖ ∧ 0 ≤ ‖detAt x‖ + ‖detAt x‖⁻¹ + ‖yAt x‖ := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma one_le_len {H} (hx : x ∈ dom n) (h : size x ≤ H) : 1 ≤ H * len x.2.1 := by
  obtain ⟨a, b, -⟩ := size_parts h
  exact ((inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hx.1)).1 b).trans
    (mul_le_mul_of_nonneg_left (norm_le_len _) ((norm_nonneg _).trans a))

lemma Natural.le_rho {H l} (h : Natural H l x) : l ^ 4 ≤ 2 * (H ^ 2 + H ^ 4) * (1 + rho x) := by
  have a : ‖beta x‖ ≤ H * len x.2.1 * len (beta x) :=
    (norm_le_len _).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_len h.mem h.size))
  have b := h.far; simp only [← beta_apply] at b
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2) (sq_nonneg H)
  have b := pow_le_pow_left₀ (sq_nonneg _) b 2
  have := mul_nonneg (sq_nonneg H) (rho_nonneg x)
  unfold rho at *; nlinarith [sq_nonneg (H * (1 - ‖beta x‖)), sq_nonneg (H ^ 2)]

variable [Scale ι] {s t : Pt ι n → Fin n → ℂ}

@[fun_prop] lemma IsVectorSymbol.star (a : IsVectorSymbol s) : IsVectorSymbol fun z => star (s z) := fun i => (a i).bar true

def tS (z : Pt ι n) : Fin n → ℂ := tau z.2.1
def lS (z : Pt ι n) : ℂ := len z.2.1.2.1
def bS (z : Pt ι n) : Fin n → ℂ := (lam z.1 : ℂ)⁻¹ ^ 2 • beta z.2.1
def onB (z : Pt ι n) (s : Fin n → ℂ) : ℂ := beta z.2.1 ⬝ᵥ s

lemma aS_nat (z : Pt ι n) (s) : aS z ⬝ᵥ nat z s = onB z s := by
  simp [aS, nat, onB, beta, dotProduct_mulVec, smul_vecMul]

@[fun_prop] lemma HasSymbolNaturalCoords.onB (a : HasSymbolNaturalCoords s) : Sym fun z => onB z (s z) := (sym_a.dot a).congr fun _ _ => (aS_nat ..).symm

@[fun_prop] lemma sym_b : IsVectorSymbol (bS (ι := ι) (n := n)) := (sym_a.vecMul sym_i).congr fun z _ => by
  simp only [bS, aS, iS, beta, vecMul_smul, smul_vecMul, smul_smul, sq]

lemma pos_len : Pos fun z : Pt ι n => len z.2.1.2.1 ^ 2 :=
  ⟨(sym_p.dot sym_p.star).congr (by simp [len_dot, pS]), fun _ m => pow_pos (len_pos m.1) 2,
    fun H => ⟨H ^ 2, fun _ w => mul_pow H _ 2 ▸ one_le_pow₀ (one_le_len w.1.mem w.1.size)⟩⟩

@[fun_prop] lemma sym_t : IsVectorSymbol (tS (ι := ι) (n := n)) := (sym_p.star.smul pos_len.inv).congr (by simp [tS, tau_eq, pS])

@[fun_prop] lemma sym_l : Sym (lS (ι := ι) (n := n)) := (pos_len.rpow (2 : ℕ)⁻¹).congr fun z m => by
  rw [Real.pow_rpow_inv_natCast (len_pos m.1).le two_ne_zero]; rfl

lemma sym_rho : Sym fun z : Pt ι n => (rho z.2.1 : ℂ) / (lam z.1 : ℂ) ^ 4 :=
  ((sym_l.pow 2).mul (sym_b.dot sym_b.star)).congr fun z _ => by simp [bS, lS, len_dot, rho]; ring

lemma pos_rho {u : Point n → ℝ} (o : ∀ x, 1 ≤ u x) (s : Sym fun z : Pt ι n => (u z.2.1 : ℂ) / (lam z.1 : ℂ) ^ 4) :
    Pos fun z : Pt ι n => (u z.2.1 + rho z.2.1) / lam z.1 ^ 4 :=
  ⟨(s.add sym_rho).congr (by simp [add_div]),
    fun z _ => div_pos (by linarith [o z.2.1, rho_nonneg z.2.1]) (pow_pos (lam_pos _) _),
    fun H => ⟨2 * (H ^ 2 + H ^ 4), fun z w => by
      rw [← mul_div_assoc, one_le_div (pow_pos (lam_pos _) _)]; exact w.1.le_rho.trans (by gcongr; exact o _)⟩⟩

lemma sym_rad (a : ℝ) : Sym fun z : Pt ι n => (((rad z.2.1 / lam z.1) ^ a : ℝ) : ℂ) :=
  ((pos_rho (u := fun _ => 1) (fun _ => le_rfl) ((sym_k.pow 4).congr (by simp [kS]))).rpow (((4 : ℕ) : ℝ)⁻¹ * a)).congr fun z _ => by
    have := rho_nonneg z.2.1; have p := (lam_pos z.1).le
    rw [Real.rpow_mul (by positivity), Real.div_rpow (x := 1 + _) (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast p four_ne_zero]; rfl

def dS (z : Pt ι n) : ℂ := (lam z.1 : ℂ) ^ 4 / (rad z.2.1 ^ 3 + rho z.2.1 : ℝ)
def qS (z : Pt ι n) : ℂ := rad z.2.1 / lam z.1

@[fun_prop] lemma sym_q : Sym (qS (ι := ι) (n := n)) := (sym_rad 1).congr (by simp [qS])

@[fun_prop] lemma sym_d : Sym (dS (ι := ι) (n := n)) :=
  (pos_rho (u := (rad · ^ 3)) (fun x => one_le_pow₀ (one_le_rad x))
    (((sym_q.pow 3).mul sym_k).congr fun _ _ => by simp [qS, kS]; ring)).inv.congr (by simp [dS])

lemma den_ne (x : Point n) : ((rad x ^ 3 + rho x : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by have := rad_pos x; have := rho_nonneg x; positivity)

lemma nat_dual : HasSymbolNaturalCoords fun z : Pt ι n => dual z.2.1 :=
  IsVectorSymbol.congr (s := fun z => (lS z ^ 2 * dS z) • iS z *ᵥ star (bS z)) (by fun_prop) fun z _ => by
    simp only [nat, dual, lS, dS, iS, bS, star_smul, smul_mulVec, mulVec_smul, smul_smul]
    congr 1; simp; field_simp [lam_ne z.1]

lemma sym_rest (c : Fin n → ℂ) : IsVectorSymbol fun z : Pt ι n => (gm z.2.1)⁻¹ *ᵥ (c - (beta z.2.1 ⬝ᵥ c) • dual z.2.1) := fun k => by
  have b := (sym_b (ι := ι) (n := n)).star
  have a := sym_a (ι := ι) (n := n)
  refine (sym_d.mul (((sym_q.pow 3).mul (sym_i.mulVec (.const c) k)).add ((sym_l.pow 2).mul (Sym.sum univ fun i =>
    Sym.sum univ fun j => Sym.sum univ fun m => (((Sym.const (c i)).mul (b j)).mul (a m)).mul
      (sym_at (.minor true i j k m)))))).congr fun z _ => ?_
  have e : ∑ i, ∑ j, ∑ m, c i * star (bS z) j * aS z m * AtomFamily₂ (.minor true i j k m) z = (lam z.1 : ℂ)⁻¹ ^ 4 *
      (((gm z.2.1)⁻¹ *ᵥ c) k * (beta z.2.1 ⬝ᵥ star (beta z.2.1)) - beta z.2.1 ⬝ᵥ c * ((gm z.2.1)⁻¹ *ᵥ star (beta z.2.1)) k) := by
    simp only [mulVec, dotProduct, sum_mul_sum, ← sum_sub_distrib]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : star (bS z) j = (lam z.1 : ℂ)⁻¹ ^ 2 * star (beta z.2.1) j := by simp [bS]
    rw [this]; generalize star (beta z.2.1) j = w
    simp only [beta, vecMul, dotProduct, sum_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by simp [aS, AtomFamily₂, atom, mat, gm]; ring
  have := den_ne z.2.1
  simp only [e, len_dot]
  simp [mulVec_sub, mulVec_smul, dual, dS, qS, lS, iS, smul_mulVec, -Complex.ofReal_add]
  field_simp [lam_ne z.1]; simp [rho]; ring

lemma HasSymbolNaturalCoords.perp (a : HasSymbolNaturalCoords s) : HasSymbolNaturalCoords fun z => perp z.2.1 *ᵥ s z := by
  simp only [perp_mulVec]; exact a.sub (nat_p.smul (sym_t.dot a.sym))

lemma HasSymbolNaturalCoords.small (a : HasSymbolNaturalCoords s) : IsVectorSymbol fun z => (lam z.1 : ℂ) • Tail.perp z.2.1 *ᵥ s z := fun i =>
  (Sym.sum univ fun j => (sym_t j).mul (Sym.sum univ fun k => Sym.sum univ fun m =>
    ((a k).mul (nat_p m)).mul (sym_at (.minor false i j k m)))).congr fun z h => by
    have e (u w : Fin n → ℂ) (j) : ∑ k, ∑ m, u k * w m * AtomFamily₂ (.minor false i j k m) z =
        ((gm z.2.1 *ᵥ u) i * (gm z.2.1 *ᵥ w) j - (gm z.2.1 *ᵥ u) j * (gm z.2.1 *ᵥ w) i) / lam z.1 := by
      simp only [mulVec, dotProduct, sum_mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [AtomFamily₂, atom, mat, gm]; ring
    simp only [e, gm_nat h, perp_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    conv_lhs => rw [← one_mul (s z i), ← tau_p h]
    simp only [dotProduct, sum_mul, ← sum_sub_distrib, mul_sum, tS, pS]
    exact sum_congr rfl fun _ _ => by field_simp [lam_ne z.1]

theorem nat_frame (c : IsVectorSymbol t) : HasSymbolNaturalCoords fun z => frame z.2.1 *ᵥ t z := by
  have one (c : Fin n → ℂ) : HasSymbolNaturalCoords fun z : Pt ι n => frame z.2.1 *ᵥ c := by
    simp only [frame_mulVec, ← mulVec_smul]
    refine HasSymbolNaturalCoords.perp (((sym_rest c).smul (sym_l.mul (sym_rad (-1)))).congr fun z _ => ?_)
    simp only [nat, mulVec_smul, smul_smul]; congr 1; simp [lS, Real.rpow_neg_one]; ring
  convert HasSymbolNaturalCoords.sum fun j => (one (Pi.single j 1)).smul (c j) using 2 with z
  simp only [← mulVec_smul, ← mulVec_sum]; congr 1; ext; simp [Pi.single_apply]

theorem HasSymbolNaturalCoords.exists_frame (a : HasSymbolNaturalCoords s) : ∃ t, IsVectorSymbol t ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n → frame z.2.1 *ᵥ t z = Tail.perp z.2.1 *ᵥ s z := by
  refine ⟨_, (a.small.smul ((sym_q.mul sym_l).mul pos_len.inv)).add
    (sym_b.star.smul ((sym_l.mul ((sym_rad (-1)).pow 2)).mul a.perp.onB)), fun z h => ?_⟩
  have e : Tail.perp z.2.1 *ᵥ Tail.perp z.2.1 *ᵥ s z = Tail.perp z.2.1 *ᵥ s z := by rw [perp_mulVec, tau_perp h]; simp
  refine Eq.trans ?_ e
  generalize Tail.perp z.2.1 *ᵥ s z = w
  rw [frame_mulVec, ← mulVec_smul]; congr 1
  have := den_ne z.2.1; have := Complex.ofReal_ne_zero.2 (rad_pos z.2.1).ne'; have := Complex.ofReal_ne_zero.2 (len_pos h.1).ne'
  simp [bS, qS, lS, Tail.onB, dual, len_dot, Real.rpow_neg_one, -Complex.ofReal_add]
  have r : ((rad z.2.1 ^ 3 + rho z.2.1 : ℝ) : ℂ) = rad z.2.1 ^ 3 + len z.2.1.2.1 ^ 2 * len (beta z.2.1) ^ 2 := by simp [rho]
  generalize ((rad z.2.1 ^ 3 + rho z.2.1 : ℝ) : ℂ) = D at *
  match_scalars <;> field_simp [lam_ne z.1]; rw [r]; ring

def naturalFields (ι n) [Scale ι] : Set (Pt ι n → Point n) := .range fun ξ z => natAt (lam z.1) z.2.1 ξ

def tames (ι n) [Scale ι] : Set (Pt ι n → Point n) := .range fun ξ z => tameAt (lam z.1) z.2.1 ξ

def mirror (x : Point n) : Flat n →ₗ[ℂ] Point n where
  toFun v := mk (vecMulVec (frame x *ᵥ (v ∘ .inl)) x.2.2) (frame x *ᵥ (v ∘ .inr)) 0
  map_add' _ _ := by apply point_ext₂ <;> simp [Pi.add_comp, mulVec_add, add_vecMulVec]
  map_smul' _ _ := by apply point_ext₂ <;> simp [Pi.smul_comp, mulVec_smul]

lemma mirror_apply (v) : mirror x v = mk (vecMulVec (frame x *ᵥ (v ∘ .inl)) x.2.2) (frame x *ᵥ (v ∘ .inr)) 0 := rfl

def mirrors (ι n) : Set (Pt ι n → Point n) := .range fun v z => mirror z.2.1 v

variable {ξ : Pt ι n → Point n}

lemma IsPointSymbol.rough (h : IsPointSymbol ξ) : Span (naturalFields ι n) fun z => natAt (lam z.1) z.2.1 (ξ z) :=
  h.span (fun z => natAt _ z.2.1) fun η => .mem ⟨η, rfl⟩

lemma IsPointSymbol.tame (h : IsPointSymbol ξ) : Span (tames ι n) fun z => tameAt (lam z.1) z.2.1 (ξ z) :=
  h.span (fun z => tameAt _ z.2.1) fun η => .mem ⟨η, rfl⟩

lemma mirror_rough (v : Flat n) : Span (naturalFields ι n) fun z => mirror z.2.1 v :=
  (IsPointSymbol.mk (IsVectorSymbol.outer (nat_frame (.const (v ∘ .inl))) sym_a) (nat_frame (.const (v ∘ .inr))) (.const 0)).rough.congr
    fun z h => by apply point_ext₂ <;> simp [mirror_apply, mul_vecMulVec, gm_nat h, aS, lam_ne]

theorem spans (η : Point n) : Span (tames ι n ∪ mirrors ι n) fun z => natAt (lam z.1) z.2.1 η := by
  set S := tames ι n ∪ mirrors ι n
  have tame {A s t} (a : SymM (ι := ι) (n := n) A) (b : IsVectorSymbol s) (c : IsVectorSymbol t) :=
    (IsPointSymbol.mk a b c).tame.trans (T := S) fun _ m => .mem (.inl m)
  have mir {s t : Pt ι n → Fin n → ℂ} (a : HasSymbolNaturalCoords s) (b : HasSymbolNaturalCoords t) :
      Span S fun z => mk (vecMulVec (perp z.2.1 *ᵥ s z) z.2.1.2.2) (perp z.2.1 *ᵥ t z) 0 := by
    obtain ⟨u, a, e⟩ := a.exists_frame; obtain ⟨w, b, f⟩ := b.exists_frame
    refine (Span.sum univ fun j : Period n => (Span.mem (.inr ⟨Pi.single j 1, rfl⟩)).smul
      (c := fun z => Sum.elim (u z) (w z) j) (j.rec a b)).congr fun z h => ?_
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
    simp [mirror_apply, e z h, f z h]
  have col (c : Fin n → ℂ) : HasSymbolNaturalCoords fun z : Pt ι n => gS z *ᵥ c :=
    (IsVectorSymbol.const c).congr fun z h => by simp [nat, gS, inv_gm h, smul_mulVec, mulVec_smul]
  have second {s} (a : HasSymbolNaturalCoords s) : Span S fun z => mk 0 (s z) 0 := by
    have c := sym_t.smul (sym_t.dot a.sym)
    refine ((mir (a.sub a) a).add (tame (sym_p.outer c) (c.vecMul sym_g).neg (.const 0))).congr fun z h => ?_
    apply point_ext₂ <;> simp [pS, tS, gS, vecMulVec_mul, perp_mulVec, smul_mulVec, outer_mulVec, tau_p h, vecMul_smul, smul_vecMul, lam_ne]
  have first {s} (a : HasSymbolNaturalCoords s) (t : Fin n → ℂ) : Span S fun z => mk ((lam z.1 : ℂ) • vecMulVec (s z) t) 0 0 := by
    let w (z : Pt ι n) := t ᵥ* (gm z.2.1)⁻¹ - (t ⬝ᵥ (gm z.2.1)⁻¹ *ᵥ dual z.2.1) • beta z.2.1
    have sw : IsVectorSymbol w := fun i => ((IsVectorSymbol.const t).dot (sym_rest (Pi.single i 1))).congr fun z _ => by
      simp [w, dotProduct_mulVec, mul_comm]
    have u := (IsVectorSymbol.const t).dot (nat_dual (ι := ι))
    refine ((mir (a.smul u) (a.smul ((u.mul nat_p.onB).sub ((IsVectorSymbol.const t).dot nat_p)))).add
      (tame (a.small.outer sw) ((IsVectorSymbol.const t).smul (sym_t.dot a.sym)) (.const 0))).congr fun z h => ?_
    have e : s z = perp z.2.1 *ᵥ s z + (tS z ⬝ᵥ s z) • z.2.1.2.1 := by simp [perp_mulVec, tS]
    conv_lhs => rw [e]
    apply point_ext₂ <;> simp [w, nat, pS, onB, mulVec_smul, smul_mulVec, outer_mulVec, vecMulVec_mul, sub_vecMul, smul_vecMul,
      beta_gm h, inv_gm h, add_vecMulVec]
    · simp only [vecMulVec_sub, vecMulVec_smul]; module
    · rw [dotProduct_mulVec t _ z.2.1.2.1]; module
  refine (((Span.sum univ fun j => first (col (Pi.single j 1)) (η.1 j)).add (second (col η.2.1))).add
    (tame (.const 0) (.const 0) (.const η.2.2))).congr fun z _ => ?_
  apply point_ext₂ <;> simp [Prod.snd_sum, Prod.fst_sum, gS, smul_mulVec]
  ext; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, gm, mul_assoc, lam_ne]

end FormsAsCovers.Infinity.Tail
