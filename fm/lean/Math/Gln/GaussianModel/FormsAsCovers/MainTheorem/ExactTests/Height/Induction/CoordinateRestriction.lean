import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.ProjectiveRelation

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open Filter Finset Scope
open Real (exp log exp_pos)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
open PowerSeries (coeff)
open scoped Matrix
variable {P I : Type} [Divisors P] {k j : ℕ} {S : Scope P I} {c e K : ℝ} {G y : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}
  (F : Flags c S.z S.W {q | 0 < G q} g Θ) {N : Fin k → Fin k → I → P → ℂ} {s : Finset (Fin k)} {n : Fin k} {D E : ℕ → P → ℝ}

def share (j : Fin k) (q : P) := ‖((g q)⁻¹ *ᵥ F.p q) j‖ ^ 2 / sqLen ((g q)⁻¹ *ᵥ F.p q)
def defect (s : Finset (Fin k)) (q : P) := gap (part s (F.α q)) ((g q)⁻¹ *ᵥ F.p q)

structure Close (y : P → ℝ) (s : Finset (Fin k)) (e : ℝ) (D : ℕ → P → ℝ) : Prop where
  pos : 0 < e
  one : e ≤ 1
  le : S.Δ ≤ D
  band : ∀ᶠ x in S.filter, 8 * (e * D (S.l x.1) x.2) ≤ S.W x.2
  infinite : ∀ᶠ x in S.filter, 0 < S.z x.2 → defect F s x.2 ≤ exp (-(e * (S.l x.1 + per S D x.1 x.2))) ∧ ∀ j ∉ s, share F j x.2 ≤ exp (-S.l x.1)
  finite : ∀ᶠ x in S.filter, S.z x.2 = 0 → (∀ j ∉ s, F.X j x.2 < y x.2) ∧
    ∀ j ∈ s, F.x s x.2 - F.x {j} x.2 + (y x.2 - F.X j x.2) < e * D (S.l x.1) x.2 → ∃ i ∈ s, i ≠ j ∧ F.x {j} x.2 + F.X j x.2 ≤ F.x {i} x.2 + F.X i x.2

def total (N : Fin k → Fin k → I → P → ℂ) (y : P → ℝ) (s : Finset (Fin k)) (j : ℕ) : S.A :=
  coeff j (chern (S.greens.a 1) (plane F s) (S.cl fun _ => y) (mixed S.greens.a (rows F s) (.of fun a b => S.co (N a b))))

theorem share_mem (j q) : share F j q ∈ Set.Icc 0 1 := ⟨div_nonneg (sq_nonneg _) zero_le_sqLen, div_le_one_of_le₀ (le_sqLen j) zero_le_sqLen⟩
theorem defect_nonneg (s q) : 0 ≤ defect F s q := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_sqLen zero_le_sqLen)

theorem filter_res (le : D ≤ S.Δ) : (S.restrict D).filter ≤ S.filter := fun _ h => eventually_res le (Eventually.mono h fun _ h _ => h)

theorem cut (grows : S.Δ ∈ growing P) (pos : 0 ≤ S.Δ) (m : E ∈ growing P) {x} (h : ∀ D ∈ growing P, 0 ≤ D → ∀ le : D ≤ S.Δ,
    (∀ l p, 0 < D l p → 0 < E l p) ∨ (∀ l p, 0 < D l p → E l p < S.Δ l p) → (res le).A x = 0) : x = 0 :=
  have g := growing_inf grows (growing_sup m (zero_mem _)); have p : 0 ≤ S.Δ ⊓ (E ⊔ 0) := le_inf pos le_sup_right
  eq_zero_of_res g p inf_le_left (sub_le_self _ p) (sub_nonneg.2 inf_le_left) (add_sub_cancel ..).ge (h _ g p _ (.inl (by simp))) (h _ (sub_mem grows g) (sub_nonneg.2 inf_le_left) _ (.inr (by simp +contextual)))

variable {F}

theorem Close.res (h : Close F y s e D) (le : E ≤ S.Δ) : Close (S := S.restrict E) F y s e D := ⟨h.1, h.2, le.trans h.3, filter_res le h.4, filter_res le h.5, filter_res le h.6⟩

variable (h : F.Frozen N y)
include h

theorem frozen_res (le : E ≤ S.Δ) : Flags.Frozen (S := S.restrict E) F N y :=
  ⟨h.1.imp fun _ h => ⟨⟨h.1.1, h.1.2, h.1.3⟩, fun k => filter_res le (h.2 k)⟩, fun a b k => filter_res le (h.2 a b k), h.3, h.4, h.5, h.6⟩

theorem total_res (le : E ≤ S.Δ) : (res le).A (total F N y s j) = total (S := S.restrict E) F N y s j := by
  simp only [total, map_coeff, mixed, map_sum, map_mul, (res le).a, map_one, rows, Matrix.of_apply, (res le).cl (moderate_const h.div), (res le).cl (moderate_const (F.div_x s)),
    fun a b => (res le).co (h.1.choose_spec.1.1 a b), fun a b => (res le).co (F.coord_A s a b).mem, id]

variable (on : ∀ n q, 0 < S.Δ n q → S.z q < G q)
include on

theorem close : ∀ᶠ x in S.filter, 8 * |y x.2 - F.η x.2| ≤ S.W x.2 ∧ (S.z x.2 = 0 → y x.2 = F.η x.2) := by
  obtain ⟨C, le⟩ := h.close
  filter_upwards [deep (S := S) (q := fun _ q => 0 < G q → |y q - F.η q| ≤ C * S.z q) fun _ => Eventually.mono le fun _ k q _ d p => k q p d, edge on, beyond fun _ => 8 * C] with x le p big
  exact ⟨by linarith [le p], fun z => by simpa [z, sub_eq_zero] using le p⟩

theorem rough : ∀ᶠ x in S.filter, ∀ j, 0 < S.z x.2 → |exp ((F.X j x.2 - y x.2) / S.z x.2) - share F j x.2| ≤ exp (-S.l x.1) / 8 * share F j x.2 + exp (-(S.W x.2 / S.z x.2) / 2) :=
  eventually_all.2 fun j => Scope.eventually_iff.2 <| .of_forall fun _ i _ => by
    filter_upwards [h.near j (exp (-S.l i) / 8) (by positivity)] with _ near q _ p d z using near q (z.trans (on _ _ p)) z d

omit on in
theorem is_share (j) : HasNearValues (S.co (N j j)) fun _ q => share F j q := ⟨_, h.1.choose_spec.1.1 j j, rfl, by simpa only [ray_diag] using! h.tiny j j⟩

theorem is_defect (ne : s.Nonempty) : HasNearValues (rows F s * Matrix.of fun a b => S.co (N a b)).trace fun _ q => defect F s q := by
  simp only [defect, ← gap_eq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine .sum fun a => .sum fun b => ⟨_, mul_mem (F.coord_A s a b).mem (h.1.choose_spec.1.1 b a), co_mul (F.coord_A s a b).mem (h.1.choose_spec.1.1 b a), tiny_mono (h.tiny b a) ((edge on).mono fun x p z => ?_)⟩
  dsimp; grw [F.A_eq p z ne, ← mul_sub, norm_mul, ray_le, one_mul]

theorem Close.ring (k : Close F y s e D) (ne : s.Nonempty) : (rows F s * Matrix.of fun a b => S.co (N a b)).trace = 0 ∧ (∀ j ∉ s, S.co (N j j) = 0) ∧ ∑ j ∈ s, S.co (N j j) = 1 := by
  have zero j (o : j ∉ s) := ((is_share h j).near (g := 0) (tiny_of_exp one_pos 1 0 (k.infinite.mono fun x k z => by simpa [abs_of_nonneg (share_mem F j _).1] using (k z).2 j o))).eq .zero
  refine ⟨((is_defect h on ne).near (g := 0) (tiny_of_exp k.pos 1 0 ((k.infinite.and inside).mono fun x w z => ?_))).eq .zero, zero,
    (sum_subset (subset_univ s) fun j _ => zero j).trans (((HasNearValues.sum (is_share h)).congr ((edge on).mono fun x p z => ?_)).eq .one)⟩
  · simpa [abs_of_nonneg (defect_nonneg F s _)] using (w.1 z).1.trans (Real.exp_le_exp.2 (show _ ≤ -(e * S.l x.1) by
      linarith [mul_pos k.pos (show 0 < per S D x.1 x.2 from div_pos (w.2.trans_le (k.le _ _)) z)]))
  simp only [share, ← Complex.ofReal_sum, ← sum_div]
  rw [← sqLen, div_self (part_univ (v := (g x.2)⁻¹ *ᵥ _) ▸ part_pos (ne.mono (subset_univ s)) fun j => ((F.ne p z).2 j).2).ne']; rfl

theorem Close.single (w : Close F y {n} e D) : S.filter = ⊥ := by
  rw [← eventually_false_iff_eq_bot]
  filter_upwards [w.infinite, w.finite, close h on, edge on, inside, late (k / e)] with ⟨i, q⟩ inf fin near p pos big
  replace pos := mul_pos w.pos (pos.trans_le (w.le _ _))
  obtain z | z := (z_nonneg (S := S) q).eq_or_lt'
  · obtain ⟨j, top⟩ := (F.η_max p z).1
    obtain rfl : j = n := by_contra fun ne => ((fin z).1 j (by simpa)).ne (top.trans (near.2 z).symm)
    simpa using (fin z).2 j (mem_singleton_self j) (by linarith [near.2 z, top])
  have ne := (F.ne p z).2
  have same : defect F {n} q = share F n q := by simp [defect, gap, share, sqLen_part, dotProduct, part, mul_pow, mul_div_mul_left, (ne n).1]
  have le j : share F j q ≤ exp (-k) := by
    rw [div_le_iff₀ w.pos] at big
    obtain rfl | o := eq_or_ne j n
    · exact same ▸ (inf z).1.trans (Real.exp_le_exp.2 (by linarith [show 0 < e * per S D i q from mul_div_assoc e _ _ ▸ div_pos pos z]))
    exact ((inf z).2 j (by simpa)).trans (Real.exp_le_exp.2 (neg_le_neg (big.trans (mul_le_of_le_one_right (by simp) w.one))))
  have := sum_le_sum (s := univ) fun j _ => le j
  simp only [share, ← sum_div] at this
  rw [← sqLen, div_self (part_univ (v := (g q)⁻¹ *ᵥ _) ▸ part_pos ⟨n, mem_univ n⟩ fun j => (ne j).2).ne'] at this
  simp [Real.exp_neg, le_mul_inv_iff₀ (exp_pos _)] at this; linarith [Real.add_one_le_exp k]

section
variable (w : Close F y (insert n s) e D) (ne : s.Nonempty) (off : n ∉ s) (fair : ∀ᶠ x in S.filter, 2 * (F.x (insert n s) x.2 - F.x s x.2) ≤ e * (S.l x.1 * S.z x.2 + D (S.l x.1) x.2))
include w ne off fair

theorem Close.term : ∀ᶠ x in S.filter, 0 < S.z x.2 → letI δ := exp (-(e * (S.l x.1 + per S D x.1 x.2)) / 4)
    letI t := exp ((F.x {n} x.2 - F.x s x.2) / S.z x.2 + (F.X n x.2 - y x.2) / S.z x.2); |defect F s x.2 - t| ≤ 4 * δ + exp (-S.l x.1) ∧ defect F s x.2 ≤ 2 * t + 5 * δ := by
  filter_upwards [w.infinite, w.band, fair, rough h on, edge on, inside, beyond (4 * e * S.l ·)] with ⟨i, q⟩ inf band fair near p pos big z
  dsimp only at *
  have pD : 0 < per S D i q := div_pos (pos.trans_le (w.le _ _)) z
  have eD : per S D i q * S.z q = D (S.l i) q := div_mul_cancel₀ _ z.ne'
  have := w.pos; have pδ := exp_pos (-(e * (S.l i + per S D i q)) / 4)
  have one : exp (-(e * (S.l i + per S D i q)) / 4) ≤ 1 := by rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
  have pow (m : ℕ) := (Real.exp_nat_mul (-(e * (S.l i + per S D i q)) / 4) m).symm
  generalize exp (-(e * (S.l i + per S D i q)) / 4) = δ at *
  have ps := part_pos ne fun j => ((F.ne p z).2 j).1; have pp := part_univ (v := (g q)⁻¹ *ᵥ _) ▸ part_pos ⟨n, mem_univ n⟩ fun j => ((F.ne p z).2 j).2
  have sum : sqLen (part (insert n s) (F.α q)) = ‖F.α q n‖ ^ 2 + sqLen (part s (F.α q)) := by simp [sqLen_part, off]
  replace fair : δ ^ 2 * (‖F.α q n‖ ^ 2 + sqLen (part s (F.α q))) ≤ sqLen (part s (F.α q)) := by
    rw [← sum, ← div_le_one ps, mul_div_assoc, ← exp_plane p z (insert_nonempty ..) ne, pow, ← Real.exp_add, Real.exp_le_one_iff, ← le_neg_iff_add_nonpos_left, div_le_iff₀ z]
    rw [← eD] at fair; push_cast; linarith
  have tail : exp (-(S.W q / S.z q) / 2) ≤ δ ^ 3 := by
    rw [pow, Real.exp_le_exp]; rw [← eD] at band; push_cast
    linarith [(le_div_iff₀ z).2 (show 2 * (e * (S.l i + per S D i q)) * S.z q ≤ S.W q by linarith [show 0 ≤ e * (per S D i q * S.z q) by positivity]), show 0 ≤ e * (S.l i + per S D i q) by positivity]
  have dot : part (insert n s) (F.α q) ⬝ᵥ (g q)⁻¹ *ᵥ F.p q = F.α q n * ((g q)⁻¹ *ᵥ F.p q) n + part s (F.α q) ⬝ᵥ (g q)⁻¹ *ᵥ F.p q := by
    simp only [dotProduct, part, ite_mul, zero_mul, sum_ite_mem_eq, sum_insert off]
  have small := (inf z).1.trans_eq (.trans (congrArg _ (by push_cast; ring)) (pow 4).symm)
  rw [defect, gap, dot, sum, div_le_iff₀ (by positivity)] at small
  obtain ⟨r, pr, er⟩ : ∃ r > 0, r ^ 2 = sqLen (part s (F.α q)) * sqLen ((g q)⁻¹ *ᵥ F.p q) := ⟨_, by positivity, Real.sq_sqrt (by positivity)⟩
  replace small := le_of_sq_le_sq (b := δ * r) (small.trans (by rw [mul_pow, er]; nth_grw 2 [← fair]; exact le_of_eq (by ring))) (by positivity)
  have le : defect F s q ≤ 1 := gap_le
  have main : |defect F s q - ‖F.α q n‖ ^ 2 / sqLen (part s (F.α q)) * share F n q| ≤ 3 * δ := by
    rw [defect, gap, ← er, ← div_pow] at le ⊢; rw [share, div_mul_div_comm, ← er, ← mul_pow, ← norm_mul, ← div_pow]
    generalize part s _ ⬝ᵥ _ = a, F.α q n * _ = b at *
    have diff : |‖a‖ / r - ‖b‖ / r| ≤ δ := by rw [← sub_div, abs_div, abs_of_pos pr, div_le_iff₀ pr]; exact small.trans' (by simpa [add_comm] using abs_norm_sub_norm_le a (-b))
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [abs_le.1 diff, (sq_le_one_iff₀ (by positivity)).1 le]) diff (abs_nonneg _) (by simp)
  replace near := (near n z).trans (add_le_add le_rfl tail)
  rw [Real.exp_add, exp_plane p z (singleton_nonempty n) ne, sqLen_part (s := {n}), sum_singleton]
  have pR : 0 ≤ ‖F.α q n‖ ^ 2 / sqLen (part s (F.α q)) := by positivity
  have lR : ‖F.α q n‖ ^ 2 / sqLen (part s (F.α q)) * δ ^ 2 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one ps]; linarith [mul_pos (pow_pos pδ 2) ps]
  have pe := exp_pos (-S.l i); have le' : exp (-S.l i) ≤ 1 := by simp
  generalize ‖F.α q n‖ ^ 2 / _ = R, exp ((F.X n q - y q) / _) = b, exp (-S.l i : ℝ) = ε at *
  have pr := mul_nonneg pR (share_mem F n q).1
  have four := mul_le_mul_of_nonneg_left (show R * share F n q ≤ 4 by linarith [abs_le.1 main]) pe.le
  have a := mul_le_mul_of_nonneg_left (abs_le.1 near).1 pR; have b := mul_le_mul_of_nonneg_left (abs_le.1 near).2 pR
  replace lR := mul_le_mul_of_nonneg_left lR pδ.le; replace le' := mul_le_mul_of_nonneg_left le' pr; replace main := abs_le.1 main
  exact ⟨abs_le.2 ⟨by linarith only [main.1, b, lR, four, pe], by linarith only [main.2, a, lR, four, pe]⟩, by linarith only [main.2, a, lR, le', pr]⟩

theorem Close.shell : ∀ᶠ x in S.filter, 0 < S.z x.2 → |defect F s x.2 - exp ((F.x {n} x.2 - F.x s x.2) / S.z x.2 + (F.X n x.2 - y x.2) / S.z x.2)| ≤ 5 * exp (-(e / 4) * S.l x.1) := by
  filter_upwards [w.term h on ne off fair, inside] with ⟨i, q⟩ t pos z
  have pD : 0 < e * per S D i q := mul_pos w.pos (div_pos (pos.trans_le (w.le _ _)) z)
  grw [(t z).1, show -(e * (S.l i + per S D i q)) / 4 ≤ -(e / 4) * S.l i by linarith, show -(S.l i : ℝ) ≤ -(e / 4) * S.l i by nlinarith [w.one, (S.l i).cast_nonneg (α := ℝ)]]; linarith

theorem Close.bound : ∀ᶠ x in S.filter, F.x {n} x.2 - F.x s x.2 + (F.X n x.2 - y x.2) ≤ 2 * S.z x.2 := by
  filter_upwards [w.shell h on ne off fair, w.finite, fair, edge on, inside] with ⟨i, q⟩ t fin fair p pos
  obtain z | z := (z_nonneg (S := S) q).eq_or_lt'
  · by_contra! big
    have le : F.X n q ≤ y q := h.le n q
    have top : F.x (insert n s) q = _ := (plane_insert p z ne).trans (max_eq_left (by linarith))
    simp only [z] at fair big
    obtain ⟨j, m, o, le⟩ := (fin z).2 n (mem_insert_self ..) (by dsimp; linarith)
    have : F.x {j} q ≤ F.x s q := F.x_max p z ne ▸ le_sup' (fun j => F.x {j} q) (mem_of_mem_insert_of_ne m o)
    linarith [h.le j q]
  rw [← div_le_iff₀ z, add_div, ← Real.exp_le_exp]
  have one : exp (-(e / 4) * S.l i) ≤ 1 := by have := w.pos; simp; positivity
  have six : 6 ≤ exp 2 := .trans (by norm_num [sum_range_succ, Nat.factorial]) (Real.sum_le_exp_of_nonneg zero_le_two 4)
  linarith [abs_le.1 (t z), show defect F s q ≤ 1 from gap_le]

theorem Close.next (le : E ≤ S.Δ) (small : ∀ᶠ x in S.filter, 0 < E (S.l x.1) x.2 → e * E (S.l x.1) x.2 ≤ low S (F.x {n} - F.x s) (fun _ => F.X n - y) (S.l x.1) x.2) :
    Close (S := S.restrict E) F y s (e / 8) E := by
  have pe := w.pos
  replace small : ∀ᶠ x in (S.restrict E).filter, 0 < e * E (S.l x.1) x.2 ∧ e * E (S.l x.1) x.2 ≤ e * D (S.l x.1) x.2 ∧
      F.X n x.2 - y x.2 + max (F.x {n} x.2 - F.x s x.2 - S.l x.1 * S.z x.2) 0 ≤ -4 * S.l x.1 * S.z x.2 - e * E (S.l x.1) x.2 := eventually_res le <| small.mono fun x k p =>
    ⟨mul_pos pe p, mul_le_mul_of_nonneg_left (le.trans w.le _ _) pe.le, by have := (le_max_iff.1 (k p)).resolve_right (mul_pos pe p).not_ge; dsimp [top, level] at this; rw [one_mul] at this; linarith⟩
  have res {q : I × P → Prop} (k : ∀ᶠ x in S.filter, q x) := k.filter_mono (filter_res le)
  refine ⟨by positivity, by linarith [w.one], le_rfl, (small.and (res w.band)).mono fun _ k => by dsimp; linarith [k.1.1, k.1.2.1, k.2], ?_, ?_⟩
  · filter_upwards [small, res (w.term h on ne off fair), res w.infinite, res (rough h on), res (late (56 / e)), res (late 1), res (beyond (8 * S.l ·))] with ⟨i, q⟩ ⟨pos, less, small⟩ t inf near big one far z
    change 0 < S.z q at z; dsimp only at *
    have eE : per S E i q * S.z q = E (S.l i) q := div_mul_cancel₀ _ z.ne'
    have pE : 0 < e * per S E i q := mul_div_assoc e _ _ ▸ div_pos pos z
    have lE : e * per S E i q ≤ e * per S D i q := by simpa only [mul_div_assoc] using! div_le_div_of_nonneg_right less z.le
    have lose {a b C : ℝ} (le : a + C ≤ b + 1) : C * exp a ≤ exp b := by rw [← le_div_iff₀ (exp_pos a), ← Real.exp_sub]; linarith [Real.add_one_le_exp (b - a)]
    rw [div_le_iff₀ pe] at big
    refine ⟨.trans ?_ (lose (C := 7) (a := -(e * (S.l i + per S E i q)) / 4) (b := -(e / 8 * (S.l i + per S E i q))) (by linarith)), fun j o => ?_⟩
    · have : (F.x {n} q - F.x s q) / S.z q + (F.X n q - y q) / S.z q ≤ -3 * S.l i - e * per S E i q := by
        rw [← add_div, div_le_iff₀ z]; rw [← eE] at small; linarith [le_max_left (F.x {n} q - F.x s q - S.l i * S.z q) 0]
      refine (t z).2.trans ?_
      grw [this.trans (show _ ≤ -(e * (S.l i + per S E i q)) / 4 by nlinarith [w.one]), show -(e * (S.l i + per S D i q)) ≤ -(e * (S.l i + per S E i q)) by linarith]; linarith
    obtain rfl | ne := eq_or_ne j n
    · have a : (F.X j q - y q) / S.z q ≤ -4 * S.l i := (div_le_iff₀ z).2 (by linarith [le_max_right (F.x {j} q - F.x s q - S.l i * S.z q) 0])
      have b : -(S.W q / S.z q) / 2 ≤ -4 * S.l i := by linarith [(lt_div_iff₀ z).2 far]
      refine le_trans (b := 4 * exp (-4 * S.l i)) ?_ (lose (by linarith))
      change share (S := S) F j q ≤ _
      linarith [abs_le.1 (near j z), Real.exp_le_exp.2 a, Real.exp_le_exp.2 b, (share_mem F j q).1, mul_le_of_le_one_left (share_mem F j q).1 (show exp (-S.l i) ≤ 1 by simp)]
    exact (inf z).2 j (by simp [o, ne])
  filter_upwards [small, res w.finite, res (edge on), res fair] with ⟨i, q⟩ ⟨pos, less, small⟩ fin p fair z
  change S.z q = 0 at z; dsimp only at *
  rw [z] at fair
  rw [z, mul_zero, mul_zero] at small
  refine ⟨fun j o => (eq_or_ne j n).elim (· ▸ by clear * - small pos; grind) fun ne => (fin z).1 j (by simp [o, ne]), fun j m lt => ?_⟩
  obtain ⟨a, mem, o, le⟩ := (fin z).2 j (mem_insert_of_mem m) (by linarith)
  exact ⟨a, mem_of_mem_insert_of_ne mem (by rintro rfl; linarith [le_max_left (F.x {a} q - F.x s q - 0) 0]), o, le⟩

end

end FormsAsCovers.Summit.Height.Step
