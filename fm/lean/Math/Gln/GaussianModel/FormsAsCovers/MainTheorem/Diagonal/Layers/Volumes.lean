import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Basic
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Bogomolov
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Forms

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Set FormsAsCovers.Blur.True FormsAsCovers.Blur.Flows
open Grand.Variety (ev od tens late Consts Serves exists_move_on)
open FormsAsCovers.Blur.Long (IsRow IsProduct HasVolume HasVolumes)
open scoped Pointwise

section

variable {R α : Type} [OpField R] [DecidableEq α] {N : α → Set R} {a b : α → ℕ} {M M' : Set R}

theorem product_copy (γ : 𝔖) (h : IsProduct N a M) : IsProduct N a ((γ • ·) '' M) := by
  induction h with
  | one => simpa [singleton_one] using .one
  | mul j g _ k ih =>
    convert ih.mul j (γ * g) (fun x m => forall_mem_image.2 fun y n => mul_smul γ g x ▸ (k x m y n).smul γ) using 1
    exact (image_mul (MulSemiringAction.toRingHom 𝔖 R γ)).trans (by simp only [image_image, mul_smul]; rfl)

theorem product_finite (f : ∀ j, (N j).Finite) (h : IsProduct N a M) : M.Finite := by
  induction h with
  | one => exact finite_one
  | mul j _ _ _ ih => exact ((f j).image _).mul ih

theorem product_single (N : α → Set R) (j) : IsProduct N (Pi.single j 1) (N j) := by simpa using IsProduct.one (N := N).mul j 1 (by rintro _ _ _ rfl; exact .symm (.of_fixed smul_one))

theorem product_tens (f : ∀ j, (N j).Finite) (h : IsProduct N a M) (k : IsProduct N b M') : IsProduct N (a + b) (tens M M') := by
  induction h with
  | one =>
    obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.odd (product_finite f k).countable
    rw [zero_add, Grand.Variety.one_tens, show od '' M' = _ from image_congr e]; exact product_copy γ k
  | mul j g _ h ih =>
    obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.even ((f j).image (g • ·)).countable
    replace e (x) (m : x ∈ N j) : ev (g • x) = (γ * g) • x := (e _ ⟨x, m, rfl⟩).trans (mul_smul ..).symm
    rw [add_right_comm, tens, image_mul, image_image, image_congr e, mul_assoc]
    refine ih.mul j _ ?_
    rintro x m _ ⟨_, ⟨y, n, rfl⟩, _, ⟨z, -, rfl⟩, rfl⟩
    rw [← e x m]
    obtain ⟨γ, k⟩ := exists_move_on TestsBoundedBy.even (to_countable {g • x, y})
    exact .symm (.mul (k (g • x) (by simp) ▸ k y (by simp) ▸ (h x m y n).symm.smul γ :) (Grand.Variety.evenEmbedding_apart_oddEmbedding ..).symm)

theorem product_pow (f : ∀ j, (N j).Finite) (h : IsProduct N a M) : ∀ k : ℕ, IsProduct N (k • a) (pow M k)
  | 0 => by simpa [pow] using .one
  | k + 1 => succ_nsmul' a k ▸ product_tens f h (product_pow f h k)

structure Limit (f : Set R → ℕ → ℝ) (C L : ℝ) (A : ℕ → Set R) (N : Set R) (v : ℝ) : Prop where
  tendsto {a : ℕ} : a ≠ 0 → Tendsto (fun m => f (pow (pow N m) a) (a * m)) atTop (𝓝 v)
  layer (a : ℕ) {w : ℝ} : v < w → ∀ᶠ m in atTop, ∀ Y ⊆ A m, Y.Finite → pow N m ⊆ Y → (∀ᶠ k in atTop, f (pow Y k) (k * m) ≤ w) →
    f (tens Y (pow (pow N m) a)) ((a + 1) * m) ≤ v + C * (L / v) * (w - v) / (a + 1)

theorem Limit.exists {f : Set R → ℕ → ℝ} {F : ℕ → Set R → ℕ → ℝ} {C L l u : ℝ} {Ls v : ℕ → ℝ} {A : ℕ → Set R} {N : Set R} (h : ∀ b, Limit (F b) C (Ls b) A N (v b))
    (lim : Tendsto Ls atTop (𝓝 L)) (near : ∀ η > 0, ∀ᶠ b in atTop, ∀ c ≠ 0, ∀ Z ⊆ A c, Z.Finite → |F b Z c - f Z c| ≤ η) (fin : N.Finite) (sub : N ⊆ A 1) (one : 1 ⊆ A 0)
    (mul : ∀ {a b Y Z}, Y ⊆ A a → Z ⊆ A b → tens Y Z ⊆ A (b + a)) (bound : ∀ m ≠ 0, f (pow (pow N m) 1) (1 * m) ∈ Icc l u) (pl : 0 < l) (pL : 0 < L) :
    ∃ v, Limit f (C + 1) L A N v := by
  have pows {m Y} (y : Y ⊆ A m) (k : ℕ) : pow Y k ⊆ A (k * m) := by
    induction k with
    | zero => rwa [zero_mul]
    | succ k ih => exact Nat.succ_mul k m ▸ mul y ih
  replace sub (m) : pow N m ⊆ A m := by simpa using pows sub m
  obtain ⟨x, m, φ, mono, tend⟩ := isCompact_Icc.tendsto_subseq' ((eventually_ne_atTop 0).mono bound).frequently
  have px := pl.trans_le m.1
  have vs : Tendsto v atTop (𝓝 x) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => (near η p).mono fun b k =>
    le_of_tendsto ((((h b).1 one_ne_zero).comp mono.tendsto_atTop).sub tend).abs <| mono.tendsto_atTop.eventually <|
      (eventually_ne_atTop 0).mono fun m ne => k _ (by simpa) _ (pows (sub m) 1) (pow_finite (pow_finite fin _) _)
  refine ⟨x, fun {a} ne => Metric.tendsto_nhds.2 fun η p => ?_, fun a w lt => ?_⟩
  · obtain ⟨b, k, l⟩ := ((near _ (half_pos p)).and (vs.eventually (eventually_abs_sub_lt x (half_pos p)))).exists
    filter_upwards [(((h b).1 ne).sub_const x).abs.eventually_lt_const l, eventually_ne_atTop 0] with m l z
    have := k _ (mul_ne_zero ne z) _ (pows (sub m) a) (pow_finite (pow_finite fin _) _)
    rw [Real.dist_eq]; grind
  obtain ⟨η, p, small⟩ := ((Continuous.tendsto (f := fun η => x + C * (L / x) * (w + η - x) / (a + 1)) (by fun_prop) 0).eventually_lt_const
    (u := x + (C + 1) * (L / x) * (w - x) / (a + 1)) (by have := sub_pos.2 lt; rw [add_zero]; gcongr; simp)).exists_gt
  obtain ⟨b, k, lt, k', le⟩ := ((near η p).and <| (vs.eventually_lt_const lt).and <| (near _ (half_pos (sub_pos.2 small))).and <|
    (vs.add ((((lim.div vs px.ne').const_mul C).mul (vs.const_sub (w + η))).div_const (a + 1))).eventually_le_const (left_lt_add_div_two.2 small)).exists
  filter_upwards [(h b).2 a (lt_add_of_lt_of_pos lt p), eventually_ne_atTop 0] with m layer ne Y y f' l up
  replace layer := layer Y y f' l ((up.and (eventually_ne_atTop 0)).mono fun j i => by linarith [le_of_abs_le (k _ (mul_ne_zero i.2 ne) _ (pows y j) (pow_finite f' _)), i.1])
  have := neg_le_of_abs_le (k' ((a + 1) * m) (by positivity) _ (Nat.succ_mul a m ▸ mul y (pows (sub m) a)) (Grand.Variety.finite_tens f' (pow_finite (pow_finite fin _) _)))
  linarith [layer.trans le]

theorem Room.exists_hasVolume (M : Room R) {X : Set R} {C D s : ℝ} (f : X.Finite) (x : X ⊆ M.sec D)
    (scale : ∀ {k : ℕ} {Z : Set R} {D}, k ≠ 0 → Z ⊆ M.sec D → ∀ t, M.size Z (k * t) = k ^ M.d * M.size (M.root k '' Z) t)
    (h : ∀ B : Set R, B.Finite → B ⊆ M.sec D → ∃ A v, Limit (fun Z c => M.size Z (c * s) / c ^ M.d) C (M.len (D + s)) A X v ∧ ∀ m ≠ 0, pow X m ∪ M.root m ⁻¹' B ⊆ A m) :
    ∃ v, M.HasVolume C D s X v := by
  have flow {m : ℕ} (ne : m ≠ 0) {Z : Set R} {E} (z : Z ⊆ M.sec E) {a : ℕ} (k : a ≠ 0) :
      M.size (M.root m '' Z) (a * s) = a ^ M.d * (M.size Z (↑(a * m) * s) / ↑(a * m) ^ M.d) := by
    rw [Nat.cast_mul, mul_comm (a : ℝ) m, mul_assoc, scale ne z, mul_pow]; field_simp
  obtain ⟨_, v, lim, -⟩ := h X f x
  refine ⟨v, fun {a} k => ((lim.1 k).const_mul _).congr' ((eventually_ne_atTop 0).mono fun m ne => ?_), fun {B w} a fin b lt up => ?_⟩
  · exact (flow ne (M.sec.pow (M.sec.pow x m) a) k).symm.trans (by rw [image_pow]; rfl)
  obtain ⟨A, _, lim', sub⟩ := h B fin b
  obtain rfl := tendsto_nhds_unique (lim.1 one_ne_zero) (lim'.1 one_ne_zero)
  filter_upwards [lim'.2 a lt, up, eventually_ne_atTop 0] with m layer up ne
  obtain ⟨B, rfl⟩ := (M.onto ne).image_surjective B
  have y := union_subset (M.sec.pow x m) ((M.sec.image ne).1 b)
  rw [Room.long, ← image_union] at up ⊢
  rw [← image_pow, ← Grand.Variety.image_tens, ← Nat.cast_succ, flow ne (M.sec.tens y (M.sec.pow (M.sec.pow x m) a)) a.succ_ne_zero]
  refine mul_le_mul_of_nonneg_left ((layer _ ((union_subset_union_right _ (subset_preimage_image ..)).trans (sub m ne))
    ((pow_finite f m).union (fin.of_finite_image (OpHom.injective _).injOn)) subset_union_left ?_).trans_eq (by simp)) (by positivity)
  filter_upwards [up, eventually_ne_atTop 0] with k l z
  refine le_of_eq_of_le (mul_left_cancel₀ (show (k : ℝ) ^ M.d ≠ 0 by positivity) ?_) l
  rw [← flow ne (M.sec.pow y k) z, image_pow]
  exact scale z (M.sec.pow ((M.sec.image ne).2 y) k) _

end

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d} [NeZero d] [Serves K F] (H : HasVolumes X)

local notation "R" => UltraPower F late
local notation "𝔫" => d * Fintype.card σ

variable (X) in
def scaled (t : σ → ℚ) (Z : Set R) (c : ℕ) : ℝ := size X Z ((c : ℝ) • real t) / c ^ 𝔫

include H

open Polynomial in
theorem exists_mixed : ∃ C > 0, ∀ ⦃N Y : Set R⦄ ⦃t v w⦄, IsRow X N → IsRow X Y → N ⊆ Y → Pos t → Tendsto (fun k => scaled X t (pow N k) k) atTop (𝓝 v) →
    (∀ᶠ k in atTop, scaled X t (pow Y k) k ≤ w) → ∀ a : ℕ, ∃ u ≤ v + C * (w - v) / (a + 1),
      HasVolume X ![N, Y] (Pi.single 1 1 + a • Pi.single 0 1) ((a + 1) • t) ((a + 1) ^ 𝔫 * u) := by
  obtain ⟨nodes, sub, C, pos, markov⟩ := Blur.Diagonal.exists_markov 𝔫
  refine ⟨C, pos, fun N Y t v w n y le p lo hi a => ?_⟩
  have rows : ∀ j, IsRow X (![N, Y] j) := Fin.forall_fin_two.2 ⟨n, y⟩
  obtain ⟨c, -, form⟩ := H.form rows fun _ : Unit => p
  let P : ℝ[X] := ∑ f, .C (c f) * ∏ j, Sum.elim ![1 - .X, .X] 1 (f j)
  have vol (i j : ℕ) (ne : i + j ≠ 0) : HasVolume X ![N, Y] (j • Pi.single 1 1 + i • Pi.single 0 1) ((i + j) • t) (↑(i + j) ^ 𝔫 * P.eval (j / ↑(i + j) : ℝ)) := by
    convert form _ (fun _ => i + j) (Function.ne_iff.2 ⟨(), ne⟩) using 1
    · simp
    simp only [P, eval_finsetSum, Finset.mul_sum, eval_mul, eval_C, eval_prod, mul_left_comm _ (c _), ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun f _ => congrArg _ ((Finset.prod_congr rfl fun k _ => ?_).trans (Nat.cast_prod ..).symm)
    have : (i + j : ℝ) ≠ 0 := mod_cast ne
    obtain k | _ := f k
    · fin_cases k <;> simp <;> field_simp; ring
    · simp
  have mem (i j : ℕ) (ne : i + j ≠ 0) : P.eval (j / ↑(i + j) : ℝ) ∈ Icc v w := by
    have top := tendsto_id.atTop_mul_const' (α := ℕ) (Nat.pos_of_ne_zero ne)
    have one {N : Set R} (r : IsRow X N) : ∃ v, Tendsto (fun k => scaled X t (pow N k) k) atTop (𝓝 v) ∧
        Tendsto (fun k => scaled X t (pow (tens (pow N j) (pow N i)) k) (k * (i + j))) atTop (𝓝 v) := by
      have pows := product_pow (fun _ => r.finite) (show IsProduct (fun _ : Unit => N) 1 N from product_single _ ())
      refine ⟨_, tendsto_volume (hasVolume H r p) pows, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => (top.eventually (hasVolume H r p ε q)).mono fun k h => ?_⟩
      rw [scaled, ← long_size]; exact h _ (by simpa only [id, mul_smul, add_smul, add_comm] using product_pow (fun _ => r.finite) (product_tens (fun _ => r.finite) (pows j) (pows i)) k)
    obtain ⟨⟨_, a, b⟩, _, e, f⟩ := And.intro (one n) (one y)
    have fin j := (rows j).finite
    have lim := (tendsto_volume (vol i j ne) (product_pow fin (product_tens fin (product_pow fin (product_single _ 1) j) (product_pow fin (product_single _ 0) i)))).div_const
      (↑(i + j) ^ 𝔫)
    rw [mul_div_cancel_left₀ _ (by positivity)] at lim
    simp only [real_nsmul, smul_smul, div_div, ← mul_pow, ← Nat.cast_mul] at lim
    have graded k : Graded X (pow (tens (pow Y j) (pow Y i)) k) :=
      (isRow_product rows (product_pow fin (product_tens fin (product_pow fin (product_single _ 1) j) (product_pow fin (product_single _ 1) i)) k)).sec
    have inside k : pow (tens (pow Y j) (pow N i)) k ⊆ pow (tens (pow Y j) (pow Y i)) k := by gcongr
    exact ⟨(tendsto_nhds_unique lo a).trans_le (le_of_tendsto_of_tendsto' b lim fun k => div_le_div_of_nonneg_right (((graded k).mono (inside k)).size_le (by gcongr))
      (by positivity)), (le_of_tendsto_of_tendsto' lim f fun k => div_le_div_of_nonneg_right ((graded k).size_le (inside k)) (by positivity)).trans (le_of_tendsto e hi)⟩
  replace mem {x} (m : x ∈ Icc (0 : ℝ) 1) : P.eval x ∈ Icc v w := isClosed_Icc.mem_of_tendsto
    ((P.continuous.tendsto x).comp ((tendsto_nat_floor_mul_div_atTop m.1).comp tendsto_natCast_atTop_atTop)) <| (eventually_ne_atTop 0).mono fun k ne => by
      have e := Nat.sub_add_cancel (Nat.floor_le_of_le (mul_le_of_le_one_left k.cast_nonneg m.2))
      simpa only [e] using! mem _ _ (e.trans_ne ne)
  have zero := mem (left_mem_Icc.2 zero_le_one)
  refine ⟨P.eval (1 / (a + 1 : ℝ)), ?_, by simpa only [one_smul, Nat.cast_add, Nat.cast_one] using vol a 1 (by simp)⟩
  have := markov P.eval ⟨P, natDegree_sum_le_of_forall_le _ _ fun f _ => (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))), fun _ _ => rfl⟩ (w - v) (by linarith [zero.1, zero.2])
    (fun x m => have k := mem (Ioc_subset_Icc_self (sub m)); abs_sub_le_of_le_of_le k.1 k.2 zero.1 zero.2) (1 / (a + 1)) ⟨by positivity, by bound⟩
  · have e := tendsto_volume (vol 1 0 one_ne_zero) (product_pow (rows · |>.finite) (M := N) (by simpa using product_single ![N, Y] 0))
    simp only [add_zero, one_smul, Nat.cast_one, one_pow, one_mul, Nat.cast_zero, zero_div] at e
    rw [tendsto_nhds_unique e lo, mul_one_div] at this
    linarith [le_of_abs_le this]
  · obtain k | _ := f j
    · fin_cases k <;> simp; compute_degree
    · simp

theorem exists_limit : ∃ C > 0, ∀ ⦃N : Set R⦄ ⦃D t⦄, IsRow X N → Pos t → ∃ v, Limit (scaled X t) C (X.len (D + real t)) (fun m => X.𝒜 ((m : ℝ) • D)) N v := by
  obtain ⟨C, pos, mixed⟩ := exists_mixed H
  refine ⟨C + 1, by positivity, fun N D t r p => ?_⟩
  have vol := hasVolume H r p
  generalize volume X t N = v at vol
  have pows := product_pow (fun _ => r.finite) (show IsProduct (fun _ : Unit => N) 1 N from product_single _ ())
  have pv := (len_pos X (t := real t) fun j => Rat.cast_pos.2 (p j)).trans_le (len_le_volume (fun _ => r) vol pows)
  have times {a : ℕ} (ne : a ≠ 0) : HasVolume X (fun _ : Unit => N) (a • 1) (a • t) (a ^ 𝔫 * v) := fun ε q =>
    ((tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero ne)).eventually (vol (ε / a ^ 𝔫) (by positivity))).mono fun m h M k => by
      have z : (0 : ℝ) < a ^ 𝔫 := by positivity
      refine le_of_eq_of_le ?_ ((le_div_iff₀' z).1 (h M (by rwa [id, mul_smul])))
      rw [← abs_of_pos z, ← abs_mul, abs_of_pos z, id, mul_smul, Nat.cast_mul, mul_pow, ← div_div, mul_sub, mul_div_cancel₀ _ z.ne']
  have lim {a : ℕ} (ne : a ≠ 0) {M : ℕ → Set R} (h : ∀ m, IsProduct (fun _ : Unit => N) (m • a • 1) (M m)) : Tendsto (fun m => scaled X t (M m) (m * a)) atTop (𝓝 v) := by
    have := (tendsto_volume (times ne) h).div_const (a ^ 𝔫)
    rw [mul_div_cancel_left₀ _ (by positivity)] at this
    simpa only [real_nsmul, smul_smul, div_div, ← mul_pow, ← Nat.cast_mul, scaled] using this
  have prods (m a : ℕ) : IsProduct (fun _ : Unit => N) (m • a • 1) (pow (pow N m) a) := smul_comm a m (1 : Unit → ℕ) ▸ product_pow (fun _ => r.finite) (pows m) a
  refine ⟨v, fun {a} ne => by simpa only [mul_comm] using lim ne (prods · a), fun a w lt => ?_⟩
  have gap := sub_pos.2 lt
  filter_upwards [H.bogomolov (fun _ => r) (pos_nsmul a.succ_ne_zero p) (times a.succ_ne_zero) (show 0 < (a + 1) ^ 𝔫 * ((w - v) / (a + 1)) by positivity),
    eventually_ne_atTop 0] with m bog ne Y y fin le up
  have row := isRow_product (fun _ => r) (pows m)
  have row' : IsRow X Y := ⟨fin, row.unit.imp fun _ => And.imp_left (le ·), _, y⟩
  have rows : ∀ j, IsRow X (![pow N m, Y] j) := Fin.forall_fin_two.2 ⟨row, row'⟩
  have z : (0 : ℝ) < m ^ 𝔫 := by positivity
  have unit (Z k) : scaled X (m • t) Z k = m ^ 𝔫 * scaled X t Z (k * m) := by
    simp only [scaled, real_nsmul, smul_smul, Nat.cast_mul, mul_pow, ← div_div, mul_div_cancel₀ _ z.ne']
  obtain ⟨u, l, vol⟩ := mixed (v := m ^ 𝔫 * v) (w := m ^ 𝔫 * w) row row' le (pos_nsmul ne p)
    (by simpa only [unit] using (lim ne (product_pow (fun _ => r.finite) (pows m))).const_mul _) (up.mono fun k l => by grw [unit, l]) a
  replace bog := bog (D := (m : ℝ) • D + (a : ℝ) • (m : ℝ) • D) (prods m _) rows (product_tens (rows · |>.finite) (product_single _ 1) (product_pow (rows · |>.finite) (product_single _ 0) a))
    (Grand.Variety.tens_mono le le_rfl) (Grand.Variety.tens_subset.2 fun _ i s j => X.mul_mem ((isIdeal_sec _).copy _ (y i)) ((isIdeal_sec _).copy _ <| by
      clear * - j y le
      induction a generalizing s with
      | zero => simpa [show s = 1 from j] using one_sec
      | succ a ih =>
        obtain ⟨_, i, _, k, rfl⟩ := Grand.Variety.mem_tens.1 j
        rw [Nat.cast_succ, add_comm, add_smul, one_smul]; exact X.mul_mem ((isIdeal_sec _).copy _ (y (le i))) ((isIdeal_sec _).copy _ (ih _ k))))
    (smul_comm (a + 1) m t ▸ vol)
  rw [smul_smul m, mul_comm m, long_size, real_nsmul, show (m : ℝ) • D + (a : ℝ) • (m : ℝ) • D = (↑(a.succ * m) : ℝ) • D by push_cast; module, ← smul_add,
    Blur.Flows.len_smul (by positivity)] at bog
  have := X.len_nonneg (D + real t)
  dsimp only at bog
  grw [l] at bog
  refine le_of_mul_le_mul_left (a := (↑(a.succ * m) ^ 𝔫) ^ 2 * v) ?_ (by positivity)
  rw [scaled]
  generalize e : size X _ _ = x at bog
  rw [show size X (tens Y (pow (pow N m) a)) ((↑((a + 1) * m) : ℝ) • real t) = x from e]
  push_cast [mul_pow] at bog ⊢
  refine sub_nonneg.1 ((sub_nonneg.2 bog).trans_eq ?_)
  field_simp; ring

end FormsAsCovers.Summit.Diagonal.Layers
