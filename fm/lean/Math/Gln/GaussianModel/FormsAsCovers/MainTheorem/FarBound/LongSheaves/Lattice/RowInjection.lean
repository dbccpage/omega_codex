import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.BranchBox

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes
open Filter (atTop eventually_ge_atTop eventually_atTop)
open Tiles.Space (gc mul_mono)
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {u v q : P → ℝ} {j Λ : ℕ} {x ξ : Fˣ} {𝓐 : Set F} {ε : ℝ}

theorem gauge_trans {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {X Y Z : Submodule R N} (l : X ≤ Y ⊔ Z) : G X Z ≤ G Y Z := (G.mono_left l).trans (G.sup_self ..).le

theorem gauge_pure {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {A Y Z D : Submodule R N} (T W) (deep : D ≤ Z) (le : Y ≤ A ⊔ Z) :
    G (A ⊓ Z) D + G W Z ≤ G W (T ⊔ Z) + (G A D + G T Y) := by
  grw [G.triangle W (T ⊔ Z) Z, G.sup_self, G.mono_left (Y := Z) (le_sup_right : T ≤ A ⊔ T), G.sup_left, G.anti_right le, gauge_split G A deep]; apply le_of_eq; ring

variable (r D₀) in
theorem exists_row_le (C : Boxes.Chart S) (M : ℕ) : ∃ c > (0 : ℝ), ∀ k > (0 : ℕ), ∀ B : Bundle S r D₀, B.G (B.row ((M * k) • C.A)) ⊥ ≤ .ofReal (c * (k ^ 2 * B.u)) := by
  obtain ⟨O, le⟩ := D₀.exists_offset one_lt_two; have := S.nonneg C.mem C.mem; have := O.nonneg C.mem
  refine ⟨M ^ 2 * S.dot C.A C.A + 2 * M * O.lin C.A + O.c + 1, by positivity, fun k k0 B => (B.small (nsmul_mem C.mem _)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k0
  have := B.pos; grw [le _ (nsmul_mem C.mem _)]
  simp only [Surface.Offset.square, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul (α := ℝ)]; push_cast
  rw [← sub_nonneg]; ring_nf; positivity

variable (r D₀) in
theorem eventually_narrow {C : Boxes.Chart S} (tame : C.degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ (B : Bundle S r D₀) ⦃Z : ℕ → B.Sub⦄, Monotone Z →
    (∀ t c, B.mul (C.degrees.sec c) (Z t) ≤ Z (t + c)) → Z k ≤ B.row ((M * k) • C.A) → B.G (B.mul 𝓐 (Z 0)) (Z k) ≤ .ofReal (ε * (k ^ 2 * B.u)) := by
  obtain ⟨A, A0, size⟩ := exists_row_le r D₀ C M
  obtain ⟨n, n0, large⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const ε0).eventually_ge_atTop (2 * A))).exists
  obtain ⟨c, tame⟩ := tame (1 + (n : ℝ≥0∞)⁻¹) (ENNReal.lt_add_right (by simp) (by simp))
  filter_upwards [eventually_ge_atTop (n * c), Filter.eventually_gt_atTop 0] with k late k0 B Z mono keeps top
  have le {i} (l : i ≤ n) : Z (i * c) ≤ Z k := mono (by grw [l, late])
  replace size {i} (l : i ≤ n) := (B.G.mono_left ((le l).trans top)).trans (size k k0 B)
  have step (i : ℕ) (l : i ≤ n) : i * B.G (B.mul 𝓐 (Z 0)) (Z k) ≤ B.G (Z (i * c)) ⊥ + i * ((n : ℝ≥0∞)⁻¹ * .ofReal (A * (k ^ 2 * B.u))) := by
    induction i with
    | zero => simp
    | succ i ih =>
    have key : B.G (Z (i * c)) ⊥ + B.G (B.mul 𝓐 (Z 0)) (Z k) ≤ (1 + (n : ℝ≥0∞)⁻¹) * B.G (Z ((i + 1) * c)) ⊥ := by
      grw [B.G.mono ((gc _).monotone_l (mono (i * c).zero_le)) (le (i := i) (by omega)), add_one_mul i, ← B.G.mono_left (keeps (i * c) c)]
      refine le_trans ?_ (tame B.G B.φ _)
      rw [gauge_split B.G (times ..) (bot_le (a := Z (i * c))), inf_eq_right.2 (le_times one)]
    rw [one_add_mul] at key
    grw [Nat.cast_succ, add_one_mul, ih (by omega), add_right_comm, key.trans (add_le_add le_rfl (mul_le_mul' le_rfl (size l)))]; apply le_of_eq; ring
  have := B.pos
  refine (ENNReal.mul_le_mul_iff_right (a := n) (by positivity) (by simp)).1 ((step n le_rfl).trans ?_)
  grw [size le_rfl, ENNReal.mul_inv_cancel_left (by positivity) (by simp), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ k ^ 2 * B.u)])

variable (r D₀) in
theorem eventually_box {f} {X : Cross S f} (tame : X.degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ (B : Bundle S r D₀) ⦃a b⦄, a + b + 1 ≤ M * k →
    B.G (B.mul 𝓐 (X.hi B 0)) (X.hi B 0 ⊔ B.mul 𝓐 (X.lo B a b 0)) ≤ .ofReal (ε * (k ^ 2 * B.u)) := by
  filter_upwards [eventually_narrow r D₀ tame one ((r + 1) ^ 2 * M + 1) ε0] with k narrow B a b le
  have spans : X.Spans r a b (((r + 1) ^ 2 * (a + b + 1)) • X.A) := by simp [Cross.Spans]
  specialize narrow B (Z := fun t => B.row (((r + 1) ^ 2 * (a + b + 1) + t) • X.A)) (fun _ _ _ => B.mono (nsmul_le_nsmul_left X.nonneg (by omega)))
    (fun _ c => (B.mul_row c).trans B.congr) (B.mono (nsmul_le_nsmul_left X.nonneg (by grw [le]; apply le_of_eq; ring)))
  refine le_trans (gauge_trans B.G ?_) ((B.G.anti_right (le_sup_of_le_left (B.row_le_loc X.toChart _ (zero_add _).ge))).trans narrow)
  exact ((gc 𝓐).monotone_l (spans.down B (G := 0) _ (nsmul_nonneg X.nonneg _) (zero_add _).ge)).trans ((gc 𝓐).l_sup.trans_le (sup_le_sup_left le_sup_right _))

def polesPerDepth (r : ℕ) : ℕ := 9 * (r + 1) ^ 2 + r + 2

namespace Crosses
variable (h : Crosses S u v q x ξ) (B : Bundle S r D₀)

local notation "R" => (u + j • v⁺) ⊔ q
set_option quotPrecheck false in
local notation "𝐗" => h.cross Λ

variable (u v q j Λ) in
abbrev contractedBandRow (t n : ℕ) : B.Sub := B.row (t • Λ • v⁺ + n • R⁺)

theorem map_hi (G) (k : ℕ) : ((𝐗).hi B G).map (B.φ x ^ k) = (𝐗).hi B (G + k • u) :=
  (Submodule.map_iSup ..).trans (iSup_congr fun _ => (h.slow.map_row ..).trans (congrArg _ (by module)))

variable (l : j < Λ)
include l

theorem hi_unit (G) (k : ℕ) : (𝐗).hi B (G - k • (𝐗).U) = ((𝐗).hi B G).map (B.φ x ^ k) := by
  rw [h.map_hi]
  apply le_antisymm <;> refine B.loc_le (𝐗).toChart k (sub_nonneg.1 ?_)
  · exact (nsmul_nonneg (h.bounds l).2.2 k).trans_eq (by module)
  refine (nsmul_nonneg (add_nonneg (nsmul_nonneg (posPart_nonneg q) 2) (nsmul_nonneg (posPart_nonneg v) Λ)) k).trans_eq ?_
  simp only [cross]; module

variable [Limit.Divisors P] (ge : (u + j • v⁺) ⊔ q ≤ u + j • v⁺ + 2 • ((u + j • v⁺) ⊔ q)⁺) (r D₀)
include ge

set_option maxHeartbeats 800000 in
theorem exists_tiling (ε0 : 0 < ε) : ∃ e > 0, ∃ t₀, ∀ (B : Bundle S r D₀) (b i t n : ℕ), t₀ ≤ t → t + j * e * i + t₀ ≤ b →
    B.G (contractedBandRow u v q j Λ B t n) ((contractedBandRow u v q j Λ B (t + j * e * i) (n + polesPerDepth r * (Λ * e) * i)).map (B.φ x ^ (Λ * e * i))) +
      B.G ((𝐗).hi B 0) (contractedBandRow u v q j Λ B t ((polesPerDepth r + i) * (Λ * e)) ⊔ (𝐗).lo B (Λ * e * i) b 0) ≤ i * b * .ofReal (((Λ * e : ℕ) * (𝐗).width + ε * e) * B.u) := by
  have mO : R⁺ ∈ S.cone := S.sup_mem h.mem_branch (zero_mem _); have O0 := posPart_nonneg R
  obtain ⟨e, e0, rows⟩ := ((Filter.eventually_gt_atTop 0).and ((𝐗).eventually_gap r D₀ (Λ • ((r + 1) ^ 2 • (𝐗).A + R⁺)) ((2 * (r + 1) ^ 2) • (𝐗).A + r • R⁺) ε0)).exists
  obtain ⟨c, ec⟩ : ∃ c, (r + 1) ^ 2 * (Λ * e + 1 + 1) = c := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, polesPerDepth r * (Λ * e) = 3 * c + r + 2 * (Λ * e) + p := Nat.exists_eq_add_of_le (by
    have : 1 ≤ Λ * e := Nat.mul_pos (by omega) e0
    unfold polesPerDepth; nlinarith [Nat.mul_le_mul_left ((r + 1) ^ 2) this, Nat.mul_le_mul_left r this])
  have less := (((𝐗).band.smul (Λ * e)).mono (n := c) (by nlinarith [Nat.zero_le (r * (r + 2) * (Λ * e + 2))])).2
  have up := sub_le_self (c • (𝐗).A) (nsmul_nonneg (𝐗).U_nonneg (Λ * e))
  obtain ⟨m₀, all⟩ := eventually_atTop.1 ((rows (nsmul_mem (𝐗).mem c) less up (S.congr (nsmul_mem mO (Λ * e + r)) (by rw [← ec]; module))).and
    (rows (add_mem (nsmul_mem (𝐗).mem c) (nsmul_mem mO (Λ * e + r))) (add_mem less (nsmul_mem mO (Λ * e + r))) (add_le_add up le_rfl) (S.congr (zero_mem _) (by rw [← ec]; module))))
  refine ⟨e, e0, m₀ + c, fun B b i => ?_⟩
  have eq (m : ℕ) (a : ℝ) : .ofReal (a * (m * B.u)) = m * ENNReal.ofReal (a * B.u) := by rw [mul_left_comm, ENNReal.ofReal_mul m.cast_nonneg, ENNReal.ofReal_natCast]
  replace all (m l) := And.intro (fun G (flat : G ∈ (𝐗).flat) => (Cross.layer_le B flat (Λ * e) m).trans (le_of_eq_of_le (by rw [Cross.poles, ec]) ((all m l).1 B))) ((all m l).2 B)
  simp only [add_sub_add_right_eq_sub, sub_sub_cancel, map_nsmul S.dot, LinearMap.smul_apply, nsmul_eq_mul (α := ℝ), eq, show S.dot (𝐗).U (Λ • v⁺) = (𝐗).width from rfl] at all
  generalize ENNReal.ofReal _ = A at all ⊢
  induction i with
  | zero => exact fun t n _ _ => add_le_of_nonpos_of_le (by simp [Module.End.one_eq_id]) ((B.G.eq_zero (le_sup_of_le_right (by simp [Cross.lo]))).trans_le bot_le)
  | succ i ih =>
  intro t n low high
  rw [Nat.mul_succ] at high
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show c ≤ t by omega)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ b by omega)
  have first : B.G (contractedBandRow u v q j Λ B (m + c) n) ((contractedBandRow u v q j Λ B (m + c + j * e) (n + polesPerDepth r * (Λ * e))).map (B.φ x ^ (Λ * e))) ≤ m * A := by
    have iter := row_iter B (h.mem_branch (j := j)) (zero_mem _) (Λ * e) n (nsmul_mem (𝐗).fast.1 (m + c))
    rw [← posPart_def, sup_comm (B.row _)] at iter
    rw [h.slow.map_row, ep]
    refine (gauge_trans B.G ((B.mono (add_le_add le_rfl (nsmul_le_nsmul_left O0 (by omega)))).trans (iter.trans (sup_le_sup_left (B.mono (sub_nonneg.1 ?_)) _)))).trans
      ((B.G.mono (B.mono (sub_nonneg.1 ?_)) (B.mono (sub_nonneg.1 ?_))).trans (all m (by omega)).2)
    · exact (add_nonneg (nsmul_nonneg (sub_nonneg.2 ge) (Λ * e)) (nsmul_nonneg O0 (3 * c + p))).trans_eq (by module)
    · exact (nsmul_nonneg (sub_nonneg.2 (𝐗).fast.2.2.2) c).trans_eq (by module)
    exact (add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 (h.bounds l).2.1) c) (nsmul_nonneg O0 (p + n))) (nsmul_nonneg (add_nonneg (add_nonneg (posPart_nonneg (q⁺ + u))
      (sub_nonneg.2 (posPart_mono (le_sup_right : q ≤ R)))) (nsmul_nonneg (posPart_nonneg v) j)) (Λ * e))).trans_eq (by unfold cross; module)
  have second : B.G ((𝐗).hi B 0) ((𝐗).hi B (0 - (Λ * e) • (𝐗).U) ⊔ (contractedBandRow u v q j Λ B (m + c) ((polesPerDepth r + (i + 1)) * (Λ * e)) ⊔ (𝐗).lo B (Λ * e * (i + 1)) (m + m') 0)) ≤ m' * A := by
    refine (gauge_trans B.G (((𝐗).layer_spans B (Λ * e) m).trans (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (B.mono (sub_nonneg.1 ?_)))))
      (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)))).trans ((B.G.anti_right (sup_le_sup ((𝐗).hi_mono B (sub_le_sub_right (sub_le_self _ (nsmul_nonneg (𝐗).z_nonneg _)) _))
        (le_sup_of_le_right (le_sup_of_le_right ((𝐗).hi_mono B (le_of_eq (by module))))))).trans ((all m' (by omega)).1 (0 - m • (𝐗).z) (sub_mem (zero_mem _) ⟨_, (𝐗).fibre.smul m⟩)))
    rw [add_mul (polesPerDepth r), ep, Cross.poles, ec]
    exact (add_nonneg (nsmul_nonneg (sub_nonneg.2 (h.bounds l).2.1) c) (nsmul_nonneg O0 (r + p + (i + 3) * (Λ * e)))).trans_eq (by module)
  refine le_trans ?_ ((add_le_add (add_le_add first second) (ih (m + c + j * e) (n + polesPerDepth r * (Λ * e)) (by omega) (by omega))).trans_eq (by push_cast; ring))
  rw [add_add_add_comm]
  refine add_le_add ((B.G.triangle ..).trans (add_le_add le_rfl ?_)) ((B.G.triangle ..).trans (add_le_add le_rfl ?_))
  · rw [B.G.map_left]; exact B.G.anti_right (map_le_iff_le_comap.1 (by rw [Chain.map_map, ← pow_add]; apply le_of_eq; congr 2 <;> ring))
  rw [B.G.sup_self, h.hi_unit B l, B.G.map_left]
  refine B.G.anti_right (map_le_iff_le_comap.1 ?_)
  simp only [Cross.lo, Submodule.map_sup, ← h.hi_unit B l, h.slow.map_row]
  exact sup_le_sup (B.mono (sub_nonneg.1 ((nsmul_nonneg (sub_nonneg.2 (le_sup_left.trans (le_posPart R))) (Λ * e)).trans_eq (by module))))
    (sup_le_sup ((𝐗).hi_mono B (le_of_eq (by module))) ((𝐗).hi_mono B (sub_le_self _ (nsmul_nonneg (𝐗).U_nonneg _))))

set_option maxHeartbeats 800000 in
theorem eventually_pure (tame : (𝐗).degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ (B : Bundle S r D₀) ⦃t b⦄ (n), k ≤ t → t + 3 * k ≤ b → b ≤ M * k →
    B.G (contractedBandRow u v q j Λ B t n ⊓ B.mul 𝓐 ((𝐗).lo B (2 * k) b 0)) (B.row (t • Λ • v⁺ + (n + 3 * (polesPerDepth r + 1) * k) • R⁺ + k • R)) ≤ .ofReal (ε * (k ^ 2 * B.u)) := by
  obtain ⟨δ, δ0, large⟩ := exists_pos_mul_lt ε0 (4 * M); have O0 := posPart_nonneg R
  obtain ⟨e, e0, t₀, tiling⟩ := h.exists_tiling r D₀ l ge δ0
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop (Λ * e), eventually_box r D₀ tame one (M + 3) (half_pos ε0)] with k late wide narrow B t b n low high top
  have pos : 0 < Λ * e := Nat.mul_pos (by omega) e0; have u0 := B.pos
  obtain ⟨i, lo, hi⟩ : ∃ i, k ≤ Λ * e * i ∧ Λ * e * i ≤ 2 * k := ⟨k / (Λ * e) + 1, (Nat.lt_mul_div_succ k pos).le, by grw [Nat.mul_succ, Nat.mul_div_le]; omega⟩
  have shear : j * e * i ≤ 2 * k := by grw [l.le, hi]
  specialize tiling B b i t (n + (polesPerDepth r + i) * (Λ * e)) (by omega) (by omega)
  have area := (𝐗).area_le B (b := Λ * e * i) (m := b) tame one (zero_mem _)
  have near := narrow B (a := Λ * e * i) (b := b) (by rw [add_mul]; omega)
  have more : B.mul 𝓐 ((𝐗).lo B (2 * k) b 0) ≤ B.mul 𝓐 ((𝐗).lo B (Λ * e * i) b 0) :=
    (gc _).monotone_l (sup_le_sup_right ((𝐗).hi_mono B (sub_le_sub_left (nsmul_le_nsmul_left (𝐗).U_nonneg hi) _)) _)
  have rel : (𝐗).lo B (Λ * e * i) b 0 ≤ B.mul 𝓐 ((𝐗).lo B (Λ * e * i) b 0) := le_times one
  generalize B.mul 𝓐 ((𝐗).lo B (Λ * e * i) b 0) = Z at area near more rel
  have inside (t n) : contractedBandRow u v q j Λ B t n ≤ (𝐗).hi B 0 := B.row_le_loc _ (t + n) (by
    grw [zero_add, add_nsmul, (𝐗).fast.2.2.2, (le_add_of_nonneg_right (posPart_nonneg v)).trans (h.bounds l).1])
  have up {a b} (l : a ≤ b) : contractedBandRow u v q j Λ B t a ≤ contractedBandRow u v q j Λ B t b := B.mono (add_le_add le_rfl (nsmul_le_nsmul_left O0 l))
  replace tiling := (gauge_pure B.G (Z := Z) ((𝐗).hi B 0) (B.mul 𝓐 ((𝐗).hi B 0))
    ((map_mono (inside (t + j * e * i) (n + (polesPerDepth r + i) * (Λ * e) + polesPerDepth r * (Λ * e) * i))).trans ((h.hi_unit B l 0 (Λ * e * i)).ge.trans (le_sup_left.trans rel)))
    (sup_le_sup (up (Nat.le_add_left ((polesPerDepth r + i) * (Λ * e)) n)) rel)).trans (add_le_add near tiling)
  refine (B.G.mono (inf_le_inf (up (n.le_add_right ((polesPerDepth r + i) * (Λ * e)))) more) (?_ : (contractedBandRow u v q j Λ B (t + j * e * i) (n + (polesPerDepth r + i) * (Λ * e) + polesPerDepth r * (Λ * e) * i)).map
    (B.φ x ^ (Λ * e * i)) ≤ _)).trans (ENNReal.le_of_add_le_add_right (a := .ofReal ((Λ * e * i : ℕ) * (𝐗).width * (b * B.u))) ENNReal.ofReal_ne_top ?_)
  · obtain ⟨p, eq⟩ := Nat.exists_eq_add_of_le lo
    rw [h.slow.map_row]; apply B.mono
    calc _ = t • Λ • v⁺ + (n + (polesPerDepth r + i) * (Λ * e) + polesPerDepth r * (Λ * e) * i) • R⁺ + (Λ * e * i) • (u + j • v⁺) := by module
      _ ≤ t • Λ • v⁺ + (n + (polesPerDepth r + i) * (Λ * e) + polesPerDepth r * (Λ * e) * i + p) • R⁺ + k • R := sub_nonneg.1 ((add_nonneg (nsmul_nonneg (sub_nonneg.2 (le_sup_left : _ ≤ R)) k)
        (nsmul_nonneg (sub_nonneg.2 (le_sup_left.trans (le_posPart R))) p)).trans_eq (by rw [eq]; module))
      _ ≤ _ := add_le_add (add_le_add le_rfl (nsmul_le_nsmul_left O0 (by linarith only [eq, hi, Nat.mul_le_mul_left (polesPerDepth r) hi, Nat.mul_le_mul_left (polesPerDepth r) wide]))) le_rfl
  refine ((add_le_add le_rfl area).trans tiling).trans ?_
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have error : i * b * (δ * e) ≤ ε / 2 * k ^ 2 := by
    have one : (e * i : ℝ) ≤ 2 * k := mod_cast le_trans (by gcongr; exact Nat.le_mul_of_pos_left _ (by omega)) hi
    grw [top]; push_cast
    linarith only [mul_le_mul_of_nonneg_right large.le (by positivity : (0 : ℝ) ≤ e * i * k), mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ ε * k)]
  nth_rw 2 [← add_halves ε]
  rw [add_mul (ε / 2), ENNReal.ofReal_add (p := ε / 2 * _) (by positivity) (by positivity), add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal (by push_cast; linarith only [mul_le_mul_of_nonneg_right error u0.le])).trans ENNReal.ofReal_add_le)

end FormsAsCovers.Summit.Far.Long.Crosses
