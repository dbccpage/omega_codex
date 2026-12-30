import Gln.GaussianModel.AllRanks.GeneratingSeries.RapidDecay
import Gln.GaussianModel.AllRanks.Limit.BoundedSums
import Gln.GaussianModel.AllRanks.Chart.Heights

noncomputable section
namespace Grand.Zero
open Matrix Filter Topology 𝔸 Limit Tube Series
open scoped Kronecker
variable {n k M : ℕ} {ι B : Type} [NormedAddCommGroup B] {H b : ι → ℝ} {Q : ι → Matrix (Fin n) (Fin n) ℝ}

def len (Q : Matrix (Fin n) (Fin n) ℝ) (t : Fin n × Fin k → ℝ) : ℝ := ∑ c, quad Q fun i => t (i, c)

theorem len_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef) (t : Fin n × Fin k → ℝ) : 0 ≤ len Q t := Finset.sum_nonneg fun _ _ => quad_nonneg h _

theorem le_len {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef) (t : Fin n × Fin k → ℝ) (c) : (quad Q fun i => t (i, c)) ≤ len Q t :=
  Finset.single_le_sum (f := fun c => quad Q fun i => t (i, c)) (fun _ _ => quad_nonneg h _) (Finset.mem_univ c)

theorem len_mul_le {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef) (t : Fin n × Fin k → ℝ) {γ : Fin k → Fin k → ℝ} {R : ℝ} (l : ∀ i j, |γ i j| ≤ R) :
    (len Q fun p => ∑ c, t (p.1, c) * γ c p.2) ≤ (k * R) ^ 2 * len Q t := by
  obtain ⟨P, rfl⟩ := exists_gram h
  have (c : Fin k) (i : Fin n) : (∑ j, P i j * ∑ d, t (j, d) * γ d c) ^ 2 ≤ (∑ d, (∑ j, P i j * t (j, d)) ^ 2) * (k * R ^ 2) := by
    simp only [Finset.mul_sum, ← mul_assoc (P i _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using Finset.sum_le_card_nsmul .univ (γ · c ^ 2) (R ^ 2) fun d _ => sq_le_sq.2 ((l d c).trans (le_abs_self R))
  simp only [len, quad_gram, dotProduct, mulVec, ← sq]
  refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => this c i).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_comm (γ := Fin n), Fin.sum_const]; ring

structure Short (H b : ι → ℝ) (Q : ι → Matrix (Fin n) (Fin n) ℝ) : Prop where
  counted : Counted H
  nonneg (i) : 0 ≤ b i
  posDef (i) : (Q i).PosDef
  lower : ∃ R, Bounded H R ∧ ∀ i t, t ⬝ᵥ t ≤ R i * quad (Q i) t
  spans : ∃ c > 0, ∀ i R, Spans (Q i) R → c ≤ R
  height : ∃ C : ℕ, ∀ i R, 2 ≤ R → Spans (Q i) R → b i ≤ R → |H i| ≤ R ^ C

theorem counted_int (κ : Type) [Fintype κ] : Counted fun t : κ → ℤ => ‖t‖ := by
  classical
  refine .of_card (3 ^ Fintype.card κ) (Fintype.card κ) fun T l s h => ?_
  have : s ⊆ Fintype.piFinset fun _ => .Icc (-⌊T⌋) ⌊T⌋ := fun t m => Fintype.mem_piFinset.2 fun i =>
    Finset.mem_Icc.2 (abs_le.1 (Int.le_floor.2 (by simpa [Int.norm_eq_abs] using (norm_le_pi_norm t i).trans ((le_abs_self _).trans (h t m)))))
  grw [Finset.card_le_card this, ← mul_pow]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  gcongr
  have := Int.floor_nonneg.2 (zero_le_two.trans l)
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  linarith [Int.floor_le T]

theorem spans_len {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosSemidef) {t : Fin n × Fin k → ℤ} (r : ∀ v, v ᵥ* of (fun i c => (t (i, c) : ℚ)) = 0 → v = 0) :
    Spans Q (len Q (pt t)) := by
  set T : Matrix (Fin n) (Fin k) ℚ := of fun i c => t (i, c)
  have := (vecMul_injective_iff.1 ((injective_iff_map_eq_zero T.vecMulLinear).2 r)).rank_matrix
  have e := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range T.col)
  rw [← rank_eq_finrank_span_cols, this, Fintype.card_fin] at e
  obtain ⟨f, m, -, l⟩ := e
  choose c m using m
  obtain rfl := funext m
  refine ⟨of fun i j => t (i, c j), fun z => ?_, fun j => le_len h (pt t) (c j)⟩
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit (A := (of fun i j => t (i, c j)).map Int.cast) |>.1 l)).ne_zero
    (by rw [← Int.cast_det, z, Int.cast_zero])

theorem Short.bounded (S : Short H b Q) : ∃ C D : ℕ, Summable (fun p : {p : ι × (Fin n × Fin k → ℤ) // Spans (Q p.1) (len (Q p.1) (pt p.2))} =>
    (big (b p.1.1 + len (Q p.1.1) (pt p.1.2)) ^ D)⁻¹) ∧ ∀ i L, 0 ≤ L → Spans (Q i) L → big (H i) ≤ big (b i + L) ^ C := by
  obtain ⟨C, h⟩ := S.height
  obtain ⟨R, r, l⟩ := S.lower
  have a : Bounded (fun p : {p : ι × ℝ // 0 ≤ p.2 ∧ Spans (Q p.1) p.2} => b p.1.1 + p.1.2) (H ·.1.1) := ⟨C, fun p => h _ _ (two_le_big _)
    (p.2.2.mono ((le_add_of_nonneg_left (S.nonneg _)).trans (le_big _))) ((le_add_of_nonneg_right p.2.1).trans (le_big _))⟩
  obtain ⟨C, c⟩ := a.exists_big_le
  have z (i) := len_nonneg (k := k) (S.posDef i).posSemidef
  have a := a.comp fun p : {p : ι × (Fin n × Fin k → ℤ) // Spans (Q p.1) (len (Q p.1) (pt p.2))} => ⟨(p.1.1, len (Q p.1.1) (pt p.1.2)), z .., p.2⟩
  refine ⟨C, Exists.imp (fun _ s => ⟨s, fun i L p q => c ⟨(i, L), p, q⟩⟩) (((S.counted.prod (counted_int _) (T := fun p => |H p.1| + ‖p.2‖)
    (Bounded.self.of_le (by simp)) (Bounded.self.of_le (by simp))).comp Subtype.val_injective).mono (a.abs.add ?_))⟩
  refine (((r.comp _).trans a).abs.mul .self).of_nonneg (fun _ => norm_nonneg _) fun ⟨⟨i, t⟩, _⟩ => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (S.nonneg i) (z ..)))).2 fun p => ?_
  have : ‖t p‖ ≤ pt t p ^ 2 := by rw [Int.norm_eq_abs, ← sq_abs, pt]; exact_mod_cast Int.le_self_sq |t p|
  exact this.trans <| ((sq_le_dot (fun i => pt t (i, p.2)) p.1).trans (l i _)).trans <| mul_le_mul (le_abs_self _)
    ((le_len (S.posDef i).posSemidef ..).trans (le_add_of_nonneg_left (S.nonneg i))) (quad_nonneg (S.posDef i).posSemidef _) (abs_nonneg _)

theorem sparse_ineq {b L L' c T H f A : ℝ} {C D E K : ℕ} (b0 : 0 ≤ b) (o : 0 ≤ L') (p : 0 < c) (t : 0 ≤ T) (f0 : 0 ≤ f) (l : c ≤ L) (a : L ≤ T * L')
    (h : big H ≤ big (b + L) ^ C) (e : D + C * E ≤ K) (d : big (b + L') ^ (2 * K) * f ≤ A * big H ^ E) : f ≤ (big (b + L) ^ D)⁻¹ * (((1 + 2 / c) * T) ^ K * |A|) := by
  have w2 := two_le_big (b + L')
  have w := le_big (b + L')
  have v := big_pos (b + L)
  have v' := big_pos H
  have : big (b + L) ≤ (1 + 2 / c) * T * big (b + L') ^ 2 := calc
    _ ≤ 1 * L + 2 / c * big (b + L') * c := by rw [mul_right_comm, div_mul_cancel₀ _ p.ne']; exact max_le (by linarith) (by rw [abs_of_nonneg] <;> linarith)
    _ ≤ big (b + L') * (T * big (b + L')) + 2 / c * big (b + L') * (T * big (b + L')) := by
      have : L ≤ T * big (b + L') := a.trans (by gcongr; linarith)
      gcongr <;> linarith
    _ = _ := by ring
  rw [le_inv_mul_iff₀ (big_pow_pos ..)]
  refine le_of_mul_le_mul_right ?_ (pow_pos v (C * E))
  rw [mul_right_comm, ← pow_add]
  refine (mul_le_mul_of_nonneg_right ((big_pow_le _ e).trans (pow_le_pow_left₀ v.le this _)) f0).trans ?_
  rw [mul_pow _ (big _ ^ 2), ← pow_mul, mul_assoc _ _ f, mul_assoc _ |A|, pow_mul _ C]
  exact mul_le_mul_of_nonneg_left (d.trans (by gcongr; exact le_abs_self A)) (by positivity)

theorem Short.tsum_le (S : Short H b Q) (k : ℕ) {X : Type} {L : ι → X → ℝ} (L0 : ∀ i x, 0 ≤ L i x) {F : ι → X → B}
    (d : Rapid (H ·.1) (fun p : ι × X => b p.1 + L p.1 p.2) fun p => F p.1 p.2) : ∀ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧
    ∀ i, ∀ T ≥ 0, ∀ {τ : Type} (x : τ → X) {e : τ → Matrix (Fin n) (Fin k) ℚ}, e.Injective →
      (∀ t, F i (x t) ≠ 0 → (∀ v, v ᵥ* e t = 0 → v = 0) ∧ ∃ Z : Fin n × Fin k → ℤ, of (fun a c => (Z (a, c) : ℚ)) = e t ∧ len (Q i) (pt Z) ≤ T * L i (x t)) →
      ‖∑' t, F i (x t)‖ ≤ c i * T ^ K := by
  obtain ⟨C, D, u, h⟩ := S.bounded (k := k)
  obtain ⟨c, p, l⟩ := S.spans
  obtain ⟨E, d⟩ := d
  refine (eventually_ge_atTop (D + C * E)).mono fun K le => ?_
  obtain ⟨A, d⟩ := d (2 * K)
  obtain ⟨w, u, w0, w1⟩ : ∃ w : ι × (Fin n × Fin k → ℤ) → ℝ, Summable w ∧ (∀ p, 0 ≤ w p) ∧
      ∀ i t, Spans (Q i) (len (Q i) (pt t)) → w (i, t) = (big (b i + len (Q i) (pt t)) ^ D)⁻¹ :=
    ⟨Set.indicator {p | Spans (Q p.1) (len (Q p.1) (pt p.2))} fun p => (big (b p.1 + len (Q p.1) (pt p.2)) ^ D)⁻¹, summable_subtype_iff_indicator.1 u,
      Set.indicator_nonneg fun _ _ => (inv_big_pow_pos ..).le, fun _ _ h => Set.indicator_of_mem (by exact h) _⟩
  refine ⟨fun i => (∑' t, w (i, t)) * ((1 + 2 / c) ^ K * |A|), u.prod.mul_right _, fun i T T0 τ x e inj k => ?_⟩
  choose r Z eZ lZ using fun t : Function.support fun t => F i (x t) => k t t.2
  have j : Z.Injective := fun s t q => Subtype.ext (inj (by rw [← eZ, ← eZ, q]))
  have sp (t) := spans_len (S.posDef i).posSemidef (t := Z t) (eZ t ▸ r t)
  rw [← tsum_subtype_support]
  refine (tsum_of_norm_bounded (((u.prod_factor i).comp_injective j).hasSum.mul_right (((1 + 2 / c) * T) ^ K * |A|)) fun t => ?_).trans ?_
  · rw [Function.comp_apply, w1 i _ (sp t)]
    exact sparse_ineq (S.nonneg i) (L0 ..) p T0 (norm_nonneg _) (l i _ (sp t)) (lZ t) (h i _ (len_nonneg (S.posDef i).posSemidef _) (sp t)) le (d (i, x t))
  · refine (mul_le_mul_of_nonneg_right (tsum_comp_le_tsum_of_inj (u.prod_factor i) (fun _ => w0 _) j) (by positivity)).trans_eq ?_
    simp only [mul_pow]; ring

structure HasHeights (H : ι → ℝ) (x : ι → Coord n) : Prop where
  counted : Counted H
  shape : ∃ R, Bounded H R ∧ ∀ i, (x i).ShapeLE (R i)
  least : ∃ C : ℕ, ∀ i γ R, 2 ≤ R → ((x i).act γ).HeightLE R → |H i| ≤ R ^ C

namespace HasHeights
variable {x : ι → Coord n} {Δ : ℝ}

theorem proper (h : HasHeights H x) (i) : (x i).Proper := (h.shape.choose_spec.2 i).proper

theorem comp {κ : Type} (h : HasHeights H x) {e : κ → ι} (i : e.Injective) : HasHeights (H <| e ·) (x <| e ·) :=
  ⟨h.1.comp i, let ⟨_, a, b⟩ := h.2; ⟨_, a.comp e, fun _ => b _⟩, h.3.imp fun _ c _ => c _⟩

theorem height (h : HasHeights H x) (Δ : ℝ) : ∃ C : ℕ, ∀ i R, 2 ≤ R → (x i).q'.trace ≤ R →
    Spaced (x i).Q R ∧ 1 ≤ Δ * (x i).density ∨ Spans (x i).Q R ∧ (x i).density ≤ Δ → |H i| ≤ R ^ C := by
  obtain ⟨C, c⟩ := Coord.exists_shapeLE n
  obtain ⟨D, d⟩ := h.least
  obtain ⟨E, e⟩ := (show Bounded id fun R : ℝ => max (max R Δ ^ C) (max R (n * R)) ^ D from
    (((Bounded.self.max (.const Δ)).pow C).max (Bounded.self.max ((Bounded.const _).mul .self))).pow D).exists_le
  refine ⟨E, fun i R r b s => le_trans ?_ ((e R).trans_eq (by rw [id, big_eq r]))⟩
  have p := h.proper i
  have := Coord.density_pos p.posDef
  obtain ⟨γ, s⟩ := c (x i) (max R Δ) p (le_max_of_le_left r) <| .inr <| s.imp
    (fun s => ⟨s.1.mono p.posDef.posSemidef (le_max_left ..), s.2.trans (by gcongr; simp)⟩) fun s => ⟨s.1.mono (le_max_left ..), le_max_of_le_right s.2⟩
  refine d i γ _ (by simp [r]) ⟨s.mono (le_max_left ..), fun ξ => ?_⟩
  rw [Coord.q'_act]
  exact (quad_le_of_diag p.q' (fun j => (Finset.single_le_sum (f := (x i).q'.diag) (fun _ _ => p.q'.diag_nonneg) (Finset.mem_univ j)).trans b) ξ).trans
    (mul_le_mul_of_nonneg_right (by simp) (dot_nonneg ξ))

variable [NeZero n]

theorem _root_.Grand.Zero.exists_le_of_spans (n) [NeZero n] (D : ℝ) : ∃ c > 0, ∀ (Q : Matrix (Fin n) (Fin n) ℝ) R, Q.PosDef → 1 ≤ D * Q.det → Spans Q R → c ≤ R := by
  obtain ⟨C, _, c⟩ := exists_round n
  obtain ⟨ε, p, e⟩ := Metric.eventually_nhds_iff.1 ((show Continuous fun R => |D| * (C * R) ^ n by fun_prop).tendsto 0 |>.eventually_lt_const (u := 1) (by simp [NeZero.ne n]))
  refine ⟨ε, p, fun Q R q d s => not_lt.1 fun l => ?_⟩
  have r : 0 ≤ R := (quad_nonneg q.posSemidef _).trans (s.choose_spec.2 0)
  obtain ⟨γ, c⟩ := c Q q
  have := det_le_of_le (c := C * R) .one (B := (ofInt γ.1)ᵀ * Q * ofInt γ.1) (by simpa using q.posSemidef.conjTranspose_mul_mul_same (ofInt γ.1)) (by simpa using (c R r).2 s)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← sq, det_ofInt_sq, one_mul, det_one, mul_one, Fintype.card_fin] at this
  exact (e (y := R) (by simpa [abs_of_nonneg r])).not_ge (d.trans (mul_le_mul (le_abs_self D) this q.det_pos.le (abs_nonneg D)))

theorem sparse (h : HasHeights H x) (d : ∀ i, (x i).density ≤ Δ) : Short H (x · |>.q'.trace) (x · |>.Q) where
  counted := h.1
  nonneg i := (h.proper i).q'.trace_nonneg
  posDef i := (h.proper i).posDef
  lower := h.shape.imp fun _ s => ⟨s.1, fun i => (s.2 i).lower⟩
  spans := (exists_le_of_spans n (Δ ^ 2)).imp fun _ c => ⟨c.1, fun i R => c.2 _ R (h.proper i).posDef <| by
    have p := (h.proper i).posDef
    exact (Coord.density_sq p).ge.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Coord.density_pos p).le (d i) 2) p.det_pos.le)⟩
  height := (h.height Δ).imp fun _ c i R r s b => c i R r b (.inr ⟨s, d i⟩)

theorem dense (h : HasHeights H x) (d : ∀ i, 1 ≤ Δ * (x i).density) : Short H (x · |>.q'.trace) fun i => (x i).Q⁻¹ where
  counted := h.1
  nonneg i := (h.proper i).q'.trace_nonneg
  posDef i := (h.proper i).posDef.inv
  lower := h.shape.imp fun R s => ⟨s.1, fun i t => by
    have p := (h.proper i).posDef
    have e : (x i).Q *ᵥ (x i).Q⁻¹ *ᵥ t = t := by rw [mulVec_mulVec, mul_nonsing_inv _ p.det_pos.ne'.isUnit, one_mulVec]
    have a := dot_sq_le p.posSemidef t ((x i).Q⁻¹ *ᵥ t)
    rw [quad.eq_1 _ (_ *ᵥ t), e, dotProduct_comm (_ *ᵥ t), ← quad] at a
    have q := quad_nonneg p.inv.posSemidef t
    by_contra! l
    nlinarith [mul_le_mul_of_nonneg_right ((s.2 i).upper t) q, mul_nonneg (s.2 i).pos.le q]⟩
  spans := (exists_le_of_spans n (Δ ^ 2)).imp fun _ c => ⟨c.1, fun i R => c.2 _ R (h.proper i).posDef.inv <| by
    have p := (h.proper i).posDef
    simpa [le_mul_inv_iff₀ p.det_pos] using Coord.det_le p (d i)⟩
  height := (h.height Δ).imp fun _ c i R r s b => c i R r b (.inl ⟨s.spaced_inv (h.proper i).posDef, d i⟩)

end Grand.Zero.HasHeights
