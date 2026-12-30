import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.TileConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CrossDensity

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset Filter
open Boxes (Surface Cross Sheet Reference)
open Ser (C)
open scoped ENNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {K F P G : Type} [OpField K] [OpField F] [Consts K F] {Θ : Degrees K F} {A 𝔠 : Subring F} {w q r M : ℕ} {x : G → F} {S : Surface K F P} {D₀ D₁ : S.Excess}
  {f s : P → ℝ} {ρ : Reference S r D₀} {B : Sheet S r D₁} {W : Word G} {δ δ' : ℝ}

variable (ρ 𝔠 s M) in
structure IsContracted : Prop where
  bound : IsBound r M s ρ.cross ρ.grid
  contracts : Contracts 𝔠 M ρ.cross ρ.sheet
  row (t n : ℕ) : ρ.free.row t n ≤ ρ.rows.row (t • s + n • ρ.f)
  area : ρ.free.u = S.dot s ρ.f * ρ.rows.u

variable (r D₁ q w) in
structure IsLarge (X : Cross S f) (M : ℕ) : Prop where
  off : D₁.lower ((M * (q ^ 6 * (w + 1))) • X.A) ≤ (w + 1 : ℕ) * (w + 1 : ℕ)
  box (B : Sheet S r D₁) : letI a : ℕ := q ^ 6 * (w + 1); length B.V (X.top B 0) (X.bot B a a 0) ≤ .ofReal ((X.width + ((q ^ 6 : ℕ) : ℝ)⁻¹) * (a * (a * B.rows.u)))

theorem eventually_large (X : Cross S f) (q0 : 0 < q) : ∀ᶠ w in atTop, IsLarge w q r D₁ X M := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (D₁.slow (nsmul_mem X.mem (M * q ^ 6)) one_pos),
    ((tendsto_add_atTop_nat 1).const_mul_atTop' (pow_pos q0 6)).eventually (X.eventually_box (r := r) (D₀ := D₁) (ε := ((q ^ 6 : ℕ) : ℝ)⁻¹) (by positivity))] with w a b
  exact ⟨(congrArg D₁.lower (by module)).trans_le (a.trans_eq (by ring)), fun B => b _ le_rfl B.rows.bundle 0 X.flat.zero_mem⟩

theorem count {M q : ℝ} (big : 100 ≤ M) (le : M ≤ q) {c t σ : ℝ} (c0 : 0 ≤ c) (δ0 : 0 ≤ δ) (low : 1 ≤ M * σ) (high : σ ≤ M) (l : t ≤ δ + 30 * M * c / q) : letI x := σ + 6 * M ^ 2 / q
    (1 + 4 / q ^ 5) * (t / σ * x + c / q * (10 * x + 36 * M + 96 * M ^ 3)) ≤ δ + (δ + c) * M ^ 6 / q := by
  have M1 : 1 ≤ M := by linarith
  have q1 := M1.trans le; have M0 := one_pos.trans_le M1; have q0 := M0.trans_le le; have σ0 := pos_of_mul_pos_right (one_pos.trans_le low) M0.le
  have ratio : (σ + 6 * M ^ 2 / q) / σ ≤ 1 + 6 * M ^ 3 / q := by rw [div_le_iff₀ σ0]; linear_combination 6 * M ^ 2 / q * low
  have pow (i j) (l : i ≤ j := by simp) := pow_le_pow_right₀ M1 l
  have first : t / σ * (σ + 6 * M ^ 2 / q) ≤ δ + 6 * M ^ 3 * δ / q + 210 * M ^ 4 * c / q := by
    grw [div_mul_comm, mul_comm, l, ratio]
    linear_combination 30 * M * c / q * (pow 0 3 + div_le_self (by positivity : 0 ≤ 6 * M ^ 3) q1)
  have second : 10 * (σ + 6 * M ^ 2 / q) + 36 * M + 96 * M ^ 3 ≤ 202 * M ^ 4 := by linarith [div_le_self (by positivity : 0 ≤ 6 * M ^ 2) q1, pow 1 4, pow 2 4, pow 3 4]
  grw [first, second, pow 3 4, ← le_self_pow₀ q1 (by simp : 5 ≠ 0)]
  linear_combination (24 * δ + 1648 * c) * M ^ 4 / q * inv_le_one_of_one_le₀ q1 + 4 * δ / q * pow 0 4 + (δ + c) * M ^ 4 / q * pow_le_pow_left₀ (by simp) big 2 +
    (by positivity : 0 ≤ (9966 * δ + 7940 * c) * M ^ 4 / q)

theorem total (big : 100 ≤ M) (le : M ≤ q) {c σ u t : ℝ} (c0 : 0 ≤ c) (δ0 : 0 ≤ δ) (low : 1 ≤ M * σ) (high : σ ≤ M) (u0 : 0 < u) : letI k : ℕ := q * (w + 1); letI a : ℕ := q ^ 6 * (w + 1)
    letI v : ℝ := (a * σ + 6 * M ^ 2 * (q * (q * (q * (q * k)) : ℕ))) * u; letI d : ℝ := 9 * M * ((w + 1 : ℕ) * a) * u; letI m : ℝ := q ^ 6 * (q ^ 6 * (w + 1)) ^ 2 * u
    δ' * (a * (a * u)) ≤ t → ((q ^ 5 : ℕ) + 4) * (((δ * k + 30 * M * (w + 1 : ℕ) * c) / σ + 4 * c) * ((q ^ 6 : ℕ) * v) +
      c * ((q ^ 6 : ℕ) * d + (3 * q ^ 4 : ℕ) * ((q * k + 1 : ℕ) * v + d) + 12 * (8 * M ^ 3 / q ^ 6 * m))) ≤ (q ^ 6 : ℕ) * t + (δ - δ' + (δ + c) * M ^ 6 / q) * m := fun whole => by
  have q0 : 0 < q := by omega
  have q1 : (1 : ℝ) ≤ q := mod_cast q0
  have σ0 := pos_of_mul_pos_right (one_pos.trans_le low) M.cast_nonneg
  grw [← whole, show q * (q * (w + 1)) + 1 ≤ 2 * (q * (q * (w + 1))) by linarith [(by positivity : 0 < q * (q * (w + 1)))]]
  refine le_trans (b := (1 + 4 / q ^ 5) * ((δ + 30 * M * c / q) / σ * (σ + 6 * M ^ 2 / q) + c / q *
    ((6 + 4 / (w + 1)) * (σ + 6 * M ^ 2 / q) + (9 + 27 / q ^ 2) * M + 96 * M ^ 3)) * (q ^ 6 * (q ^ 6 * (w + 1)) ^ 2 * u)) (le_of_eq ?_) ?_ <;> push_cast
  · field_simp; ring
  grw [show (6 + 4 / (w + 1) : ℝ) ≤ 10 by linarith [div_le_self zero_le_four (le_add_of_nonneg_left w.cast_nonneg : (1 : ℝ) ≤ w + 1)],
    show (9 + 27 / q ^ 2 : ℝ) ≤ 36 by linarith [div_le_self (by simp : (0 : ℝ) ≤ 27) (one_le_pow₀ (n := 2) q1)], count (M := M) (q := q) (mod_cast big) (mod_cast le) c0 δ0 low high le_rfl]
  exact le_of_eq (by ring)

attribute [local irreducible] length in
theorem IsTightWithSymbols.piece_square [Variable B.φ] {X : Cross S f} {a n η} (h : IsTightWithSymbols (A.map C.toRingHom) (coneOf Θ (square w a X B) n) η (C.toRingHom <| x ·))
    (twists : AreTwists X.degrees Θ 𝔠 (w + 1)) (letters : AreLetters A 𝔠 x) (t : X.degrees.IsTame A) (fits : W.Fits x) (n0 : 0 < n) : letI Y := coneOf Θ (square w a X B) n
    W.piece (A.map C.toRingHom) Y (C.toRingHom <| x ·) Y.hi Y.lo = n * W.box A x X B a a := by
  have kept {Z} (z : (square w a X B).Between Z) := letters.kept_word (times_le.2 fun x m => (twists.ring x m).2.elim fun c => z.stable (c := c))
  rw [h.piece_eq rfl fits (tame_coarse t) (fun g => ⟨kept (Lat.between_hi _) g, kept (Lat.between_lo _) g⟩) n0, Word.box, ← hi_square (w := w) (a := a)]
  exact congrArg _ (W.of_eq _ ((square w a X B).pair (tame_coarse t))).symm

variable [Serves K F] [Algebra ℚ F]

attribute [local irreducible] length in
theorem IsContracted.sum_le (h : IsContracted 𝔠 M s ρ) {Φ} [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {Y : Lat Λ} {k T n N m : ℕ} {u d η ι}
    (L : Layers Y u d ((𝔠 : Set F) * ρ.cross.degrees.sec (3 * n)) (ideal k ρ.cross) ρ.grid T n 4 m ι) (snug : IsTightWithSymbols (A.map ι) Y η (ι <| x ·)) (wide : IsWide ρ.cross.degrees A 𝔠 w N)
    (letters : AreLetters A 𝔠 x) (fits : W.Fits x) (t : ρ.cross.degrees.IsTame A) (N0 : 0 < N) (l₁ : w ≤ T) (l₂ : M * (k + 1) ≤ T) (l₃ : T ≤ n) (l₄ : T * T ≤ w * n) (l₅ : n ≤ N * w)
    (off : D₀.lower ((5 * n) • ρ.cross.A) ≤ w * n) (thin : W.box A x ρ.cross ρ.sheet k n ≤ δ * (k * (n * ρ.rows.u))) {Z : ℕ → _} (mono : Monotone Z) (z : ∀ i, Y.Between (Z i)) :
    ∑ i ∈ range 4, W.piece (A.map ι) Y (ι <| x ·) (Z (i + 1)) (Z i) ≤ (m + 4) * (((δ * k + 30 * M * w * W.cost) / S.dot s ρ.f + 4 * W.cost) * u + W.cost * (d + 12 * η)) := by
  have b := h.bound; have M0 : 0 < M := b.big.trans_lt' (by positivity); have n0 : 0 < n := (l₂.trans l₃).trans_lt' (by positivity)
  obtain ⟨X, hi, lo, kept, tile⟩ := h.contracts.exists_tile b wide letters fits t N0 l₁ l₂ l₃ l₄ l₅ off
  have under : ρ.cross.poles r k + T • s + n • ρ.f ≤ (3 * n) • ρ.cross.A := by
    grw [nsmul_le_nsmul_right b.le, nsmul_le_nsmul_right ρ.cross.fast.2.2.2, Cross.poles, ← add_nsmul, ← add_nsmul]
    have : (r + 1) ^ 2 * (k + 1 + 1) ≤ T := by grw [← l₂, ← b.big, mul_comm 100, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    exact nsmul_le_nsmul_left ρ.cross.nonneg (by omega)
  have first := models_mul (S := ρ.cross.degrees.sec (3 * n)) ρ.models 𝔠 fun _ m =>
    (ρ.sec (add_mem (add_mem (ρ.cross.poles_mem (r := r) (n := k)) (b.slow.smul T).1) (b.fast.smul n).1) m).mono fun _ m => Submodule.subset_span (S.mono under m)
  have second := models_iSup (Z := fun i : ℕ => ρ.rows.row (0 - k • ρ.cross.U + i • ρ.cross.A)) ρ.models (.span Kᵐᵒᵖ (ideal k ρ.cross)) fun i _ m =>
    (ρ.sec (add_mem (ρ.cross.band.smul k).2 (nsmul_mem ρ.cross.mem i)) (ρ.rows.mono (ρ.cross.more k) m)).mono fun _ m => Submodule.subset_span (Set.mem_iUnion_of_mem i m)
  have row : ρ.free.row T n ≤ ρ.free.mul 𝔠 (ρ.rows.row (ρ.cross.poles r k + T • s + n • ρ.f)) :=
    (h.row T n).trans ((ρ.rows.mono (add_le_add (le_add_of_nonneg_left (nsmul_nonneg ρ.cross.nonneg _)) le_rfl)).trans (le_times 𝔠.one_mem))
  refine (L.sum_le (E := ρ.free) snug z fits ρ.eq ρ.models n0 four_pos X row first second hi lo kept mono).trans ?_
  replace tile : W.on (X.ops (ρ.free.φ <| x ·)) ≤ _ + W.cost * (_ * (_ * ρ.rows.u)) := tile.trans (add_le_add thin le_rfl)
  have u0 := L.pos; have v0 := ρ.rows.pos; have σ0 := pos_of_mul_pos_right (one_pos.trans_le b.meet) M.cast_nonneg
  rw [h.area]; refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right tile (by positivity)) le_rfl) (by positivity)) le_rfl).trans_eq ?_
  push_cast; field_simp; ring

variable [Variable B.φ] (h : IsContracted 𝔠 M s ρ) (lt : M < q) (large : IsLarge w q r D₁ ρ.cross M) (twists : AreTwists ρ.cross.degrees Θ 𝔠 (w + 1))
  (wide : IsWide ρ.cross.degrees A 𝔠 (w + 1) (q ^ 6)) (letters : AreLetters A 𝔠 x) (t : ρ.cross.degrees.IsTame A)

variable (Θ B q w) in
abbrev big (X : Cross S f) := coneOf Θ (square w (q ^ 6 * (w + 1)) X B) (q ^ 6)

variable (B q w) in
def bulk : ℝ := q ^ 6 * (q ^ 6 * (w + 1)) ^ 2 * B.rows.u

include h lt large twists wide letters t

omit [Serves K F] [Algebra ℚ F] in
theorem IsContracted.isTightWithSymbols_big : IsTightWithSymbols (A.map C.toRingHom) (big Θ w q B ρ.cross) (8 * M ^ 3 / q ^ 6 * bulk w q B) (C.toRingHom <| x ·) := by
  have q0 : 0 < q := by omega
  convert wide.square (B := B) twists letters t (by positivity) rfl (le_trans (by omega) h.bound.big) h.bound.dot
    (large.off.trans (by gcongr _ * ((?_ : ℕ) : ℝ); exact Nat.le_mul_of_pos_left _ (by positivity))) (large.box B) using 1
  unfold bulk; push_cast; field_simp; ring

attribute [local irreducible] length in
theorem IsContracted.adds (fits : W.Fits x) (large₀ : IsLarge w q r D₀ ρ.cross M) (δ0 : 0 ≤ δ)
    (thin : letI k : ℕ := q * (w + 1); letI n : ℕ := q * (q * (q * k)); W.box A x ρ.cross ρ.sheet k n ≤ δ * (k * (n * ρ.rows.u)))
    (whole : letI a : ℕ := q ^ 6 * (w + 1); δ' * (a * (a * B.rows.u)) ≤ W.box A x ρ.cross B a a) :
    W.Adds (A.map C.toRingHom) (big Θ w q B ρ.cross) ((δ - δ' + (δ + W.cost) * M ^ 6 / q) * bulk w q B) (C.toRingHom <| x ·) := by
  have snug := h.isTightWithSymbols_big (B := B) lt large twists wide letters t; have b := h.bound; have le := lt.le
  have M0 : 100 ≤ M := (Nat.le_mul_of_pos_right _ (by positivity)).trans b.big; have q0 : 0 < q := by omega
  have more (x) : x ≤ q * x := Nat.le_mul_of_pos_left _ q0
  have side : q ^ 6 * (w + 1) = q * (q * (q * (q * (q * (q * (w + 1)))))) := by ring
  have two (x) := (more x).trans (more _); have short := (two _).trans side.ge; have long := (two (w + 1)).trans (two _)
  have off {D : S.Excess} (l : IsLarge w q r D ρ.cross M) {c m n : ℕ} (i : c ≤ 100) (j : m ≤ q ^ 6 * (w + 1)) (k : w + 1 ≤ n) : D.lower ((c * m) • ρ.cross.A) ≤ (w + 1 : ℕ) * n :=
    (ρ.cross.lower_mono (Nat.mul_le_mul (i.trans M0) j)).trans (l.off.trans (by gcongr))
  have o₁ := off (c := 6) large (by decide) le_rfl (long.trans short); have o₂ := off (c := 5) large₀ (by decide) short long
  obtain ⟨L⟩ := b.nonempty_layers (B := B) twists le (.refl (q * (w + 1))) (.refl (q * _)) (.refl (q * (q * _))) side o₁
  have l₂ : M * (q * (w + 1) + 1) ≤ q * (q * (w + 1)) := by linarith only [Nat.mul_le_mul_right (q * (w + 1)) (show M + 1 ≤ q from lt), Nat.zero_le (q * w), le]
  refine snug.adds (fits.map C.toRingHom) fun Z mono z => ?_
  have first := h.sum_le (N := q ^ 6) (A := A) (x := x) (W := W) (w := w + 1) (δ := δ) L snug wide letters fits t (pow_pos q0 6) (two _) l₂ (two _) (le_of_eq (by ring)) short o₂ thin mono z
  have second := total (w := w) M0 le W.cost_gauge_bound_nonneg δ0 b.meet ((b.slow.dot_le b.fast b.dot).trans_eq (by simp)) B.rows.pos whole
  with_reducible rw [IsTightWithSymbols.piece_square snug twists letters t fits (pow_pos q0 6)]
  unfold bulk at first ⊢; with_reducible exact first.trans second

end FormsAsCovers.Summit.Far.Cone
