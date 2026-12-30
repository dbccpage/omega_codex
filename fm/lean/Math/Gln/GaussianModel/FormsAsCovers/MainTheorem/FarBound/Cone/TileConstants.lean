import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.WideLetters

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Boxes (Surface Cross Sheet HasBoundedFibreZeros)
open Ser (C)
open scoped ENNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local irreducible] length

variable {K F P G : Type} [OpField K] [OpField F] [Consts K F] {Θ : Degrees K F} {A 𝔠 : Subring F} {w k T n a q r M N : ℕ} {x : G → F} {S : Surface K F P} {D₀ : S.Excess}
  {f s : P → ℝ} {X : Cross S f} {B : Sheet S r D₀} {W : Word G} {Γ : Grid K F}

variable (X Γ s M r) in
structure IsBound : Prop extends X.Carries Γ s where
  slow : X.Under 1 s
  fast : X.Under 1 f
  big : 100 * (r + 1) ^ 2 ≤ M
  dot : S.dot X.A X.A ≤ M
  meet : 1 ≤ M * S.dot s f

variable (X B 𝔠 M) in
structure Contracts : Prop where
  ring : ∀ x ∈ 𝔠, ∃ c, x ∈ X.degrees.sec c
  le (k : ℕ) {D : P → ℝ} : D ∈ S.cone → times B.φ 𝔠 (B.rows.row D) ≤ B.rows.row (D + (M * (k + 1)) • X.A) ⊔ X.top B (D - k • X.U)

variable (W A x X B) in
abbrev Word.box (k n : ℕ) : ℝ := W.of (B.φ <| x ·) (word (length B.V) B.φ A (X.top B 0)) (word (length B.V) B.φ A (X.bot B k n 0))

theorem Contracts.exists_tile (h : Contracts 𝔠 M X B) (b : IsBound r M s X Γ) (wide : IsWide X.degrees A 𝔠 w N) (letters : AreLetters A 𝔠 x) (fits : W.Fits x) (t : X.degrees.IsTame A)
    (N0 : 0 < N) (l₁ : w ≤ T) (l₂ : M * (k + 1) ≤ T) (l₃ : T ≤ n) (l₄ : T * T ≤ w * n) (l₅ : n ≤ N * w) (off : D₀.lower ((5 * n) • X.A) ≤ w * n) :
    ∃ Y : Pair B.N B.V, Y.hi = times B.φ A (times B.φ 𝔠 (B.rows.row (X.poles r k + T • s + n • f))) ∧ Y.lo = times B.φ A (X.top B (0 - k • X.U)) ∧ (∀ g, B.φ (x g) ∈ Y.ring) ∧
      W.on (Y.ops (B.φ <| x ·)) ≤ W.box A x X B k n + W.cost * (30 * M * w * (n * B.rows.u)) := by
  have u0 := B.rows.pos; have M0 : 0 < M := b.big.trans_lt' (by positivity)
  have poles : (r + 1) ^ 2 * (k + 1 + 1) ≤ T := by grw [← l₂, ← b.big]; nlinarith [Nat.zero_le ((r + 1) ^ 2 * k), Nat.zero_le ((r + 1) ^ 2)]
  obtain ⟨E, hE⟩ : ∃ E, X.poles r k + T • s + (M * (k + 1)) • X.A = E := ⟨_, rfl⟩
  have e₀ : X.Under _ E := hE ▸ (((Cross.Under.chart _).mono poles).add (b.slow.smul T)).add ((Cross.Under.chart _).mono l₂)
  have e₁ : X.Under (4 * T) _ := (e₀.add (.chart w)).mono (by omega); have e₂ : X.Under (5 * n) _ := (e₁.add (b.fast.smul n)).mono (by omega)
  have mem : E - k • X.U ∈ S.cone := S.congr (add_mem (add_mem (X.poles_mem (r := r) (n := k)) (b.slow.smul T).1) ((X.band.smul k).mono (n := M * (k + 1)) (by nlinarith)).2) (by rw [← hE]; module)
  have le : X.poles r k + T • s + n • f ≤ ((r + 1) ^ 2 * (k + 1 + 1) + T + n) • X.A := by grw [add_nsmul, add_nsmul, nsmul_le_nsmul_right b.le T, nsmul_le_nsmul_right X.fast.2.2.2 n]; rfl
  set Y := times B.φ 𝔠 (B.rows.row (X.poles r k + T • s + n • f)); set H := X.top B (0 - k • X.U)
  have top (D) : times B.φ 𝔠 (X.top B D) ≤ X.top B D := iSup₂_le fun x m => (h.ring x m).elim fun _ => X.keeps_hi B.rows.bundle
  have keeps : times B.φ 𝔠 Y ≤ Y := times_times fun _ p _ => 𝔠.mul_mem p
  have len : length B.V (word (length B.V) B.φ A Y) (word (length B.V) B.φ A H) ≤ .ofReal (k * X.width * (n * B.rows.u) + 30 * M * w * (n * B.rows.u)) := by
    obtain ⟨L, wide⟩ := wide
    have sub : Y ≤ B.rows.row (E + n • f) ⊔ H := (h.le k (add_mem (add_mem Cross.poles_mem (b.slow.smul T).1) (b.fast.smul n).1)).trans
      (sup_le_sup (B.rows.bundle.congr (by rw [← hE]; module)) (B.rows.bundle.loc_le _ ((r + 1) ^ 2 * (k + 1 + 1) + T + n) ((sub_le_sub_right le _).trans_eq (by module))))
    have inside : B.rows.row (E - k • X.U + n • f) ≤ H := B.rows.bundle.row_le_loc _ ((r + 1) ^ 2 * (k + 1 + 1) + T + n + M * (k + 1))
      (le_of_eq_of_le (by rw [← hE]; module) ((add_le_add le (le_refl ((M * (k + 1)) • X.A - k • X.U))).trans_eq (by module)))
    have row := add_mem e₀.1 (b.fast.smul n).1; have low := add_mem mem (b.fast.smul n).1
    have size := ((wide _ _ B.φ _).2 (B.rows.bundle.full _) fun c => B.rows.bundle.ne_top (add_mem row (nsmul_mem X.mem _)) (B.rows.bundle.mul_row _) _).trans
      (mul_le_mul_right ((Gauge.mono_left _ ((B.rows.bundle.mul_row w).trans (B.rows.bundle.congr (add_right_comm ..)))).trans (e₂.size_le B.rows.bundle off)) _)
    rw [show 1 + (N : ℝ≥0∞)⁻¹ = .ofReal (1 + (N : ℝ)⁻¹) by rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]; simp,
      ← ENNReal.ofReal_mul (by positivity), ← (length B.V).add_of_le ((B.rows.mono (add_le_add (sub_le_self E (nsmul_nonneg X.U_nonneg k)) (le_refl (n • f)))).trans (le_times L.one_mem)) bot_le] at size
    rw [(wide _ _ B.φ Y).1 keeps, (wide _ _ B.φ H).1 (top _), word, word, Gauge.closure_left, Gauge.closure_right]
    have large : _ ≤ length B.V _ ⊥ := B.rows.large low
    grw [← large] at size
    have less := Boxes.wordLen_le (A := L) (φ := B.φ) sub inside; unfold Boxes.wordLen at less
    refine le_trans (less.trans ((Gauge.anti_right _ (le_times L.one_mem)).trans (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top size))) ?_
    rw [← ENNReal.ofReal_sub _ (by have := S.nonneg low low; positivity)]; apply ENNReal.ofReal_le_ofReal
    have M1 := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ w * n) (Nat.one_le_cast.2 M0)
    have first : (N : ℝ)⁻¹ * (S.dot (E + w • X.A + n • f) (E + w • X.A + n • f) / 2 + w * n) ≤ 25 / 2 * M * (w * n) + w * n := by
      grw [inv_mul_le_iff₀ (by positivity), e₂.dot_le e₂ b.dot]; push_cast
      linarith [mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ N * w from mod_cast l₅) (by positivity : (0 : ℝ) ≤ M * n), le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ w * n) (Nat.one_le_cast.2 N0)]
    have second : S.dot (E + w • X.A + n • f) (E + w • X.A + n • f) / 2 ≤ S.dot (E - k • X.U + n • f) (E - k • X.U + n • f) / 2 + k * X.width * n + 9 * M * (w * n) := by
      grw [X.dot_long, X.dot_long, e₁.dot_le e₁ b.dot, ← S.nonneg mem mem, map_add, LinearMap.add_apply, (Cross.Under.chart w).dot_le b.fast b.dot]
      simp only [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, Cross.width]; rw [nsmul_eq_mul]; push_cast
      linarith [mul_le_mul_of_nonneg_left (show (T * T : ℝ) ≤ w * n from mod_cast l₄) M.cast_nonneg]
    linear_combination B.rows.u * (first + second + 2 * M1 + 13 / 2 * (by positivity : (0 : ℝ) ≤ M * (w * n)))
  rw [word, word, Gauge.closure_left, Gauge.closure_right] at len
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top len
  have mono {Y Z : B.Sub} (l : Y ≤ Z) : times B.φ A Y ≤ times B.φ A Z := times_le.2 fun _ m _ k => mem_times m (l k)
  refine ⟨mkPair _ _ fin, rfl, rfl, fun g => ⟨letters.kept keeps g, letters.kept (top _) g⟩, (W.of_eq ..).ge.trans (((fits.map B.φ).le_of_onto (letters.kept keeps) (letters.kept (top _)) fin
    (letters.kept_word (top 0)) (letters.kept_word (Z := X.bot B k n 0) (iSup₂_le fun x m => (h.ring x m).elim fun _ => X.keeps_lo B.rows.bundle))
    ((mono (times_le.2 fun _ m _ i => top 0 (mem_times m (B.rows.bundle.row_le_loc _ _ (le.trans (zero_add _).ge) i)))).trans (Gauge.le_closure ..))
    ((mono le_sup_left).trans (Gauge.le_closure ..)) ((Gauge.closure_left ..).trans (Gauge.eq_zero _ ((mono (Cross.layer_spans B.rows.bundle k n)).trans (times_sup.trans_le (sup_le_sup
      (mono ((B.rows.mono (add_le_add (le_add_of_nonneg_right (nsmul_nonneg b.nonneg T)) le_rfl)).trans (le_times 𝔠.one_mem))) (Gauge.le_closure ..))))))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 ?_) W.cost_gauge_bound_nonneg)))⟩
  simp only [Gauge.real, word, Gauge.closure_left, Gauge.closure_right]
  exact (ENNReal.toReal_le_add (len.trans (ENNReal.ofReal_add_le.trans (add_le_add (Cross.area_le B.rows.bundle t A.one_mem X.flat.zero_mem) le_rfl)))
    ((Cross.whole (B := B) X.flat.zero_mem).finite t).2 ENNReal.ofReal_ne_top).trans_eq (congrArg _ (ENNReal.toReal_ofReal (by positivity)))

variable [Serves K F]

theorem IsBound.cone_le (b : IsBound r M s X Γ) (w0 : 0 < w) (le : M ≤ q) (hk : k = q * w) (hT : T = q * k) (hn : n = q * (q * T)) (ha : a = q * (q * n))
    (off : D₀.lower ((6 * a) • X.A) ≤ w * a) {D c μ} (flat : D ∈ X.flat) (cheap : HasBoundedFibreZeros Γ (T + 1) (n + 1) c μ) :
    cone (length B.V) (B.φ c) (X.top B D) (X.bot B (4 * k) a D) ≤ .ofReal (μ * ((a * S.dot s f + 6 * M ^ 2 * (q * n)) * B.rows.u) + 9 * M * (w * a) * B.rows.u) := by
  have u0 := B.rows.pos; have M0 : 0 < M := b.big.trans_lt' (by positivity); have q0 := M0.trans_le le
  have more (x) : x ≤ q * x := Nat.le_mul_of_pos_left _ q0
  have := more w; have := more k; have := more T; have := more (q * T); have := more n; have := more (q * n)
  have p : X.Under (M * k) (X.poles r (4 * k)) := (Cross.Under.chart _).mono (by grw [← b.big, mul_comm 100, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  have e : X.Under (3 * T) _ := (p.add (b.slow.smul (T + 1))).mono (by grw [le]; omega)
  have M1 : (1 : ℝ) ≤ M := mod_cast M0
  have small : (T * M : ℝ) ≤ M ^ 2 * (q * n) := mod_cast (mul_comm ..).trans_le (Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (by omega : T ≤ q * n))
  have same : (T * (q * n) : ℝ) = k * a ∧ (T * n : ℝ) = w * a := by subst hk hT hn ha; constructor <;> push_cast <;> ring
  have lin (D E : P → ℝ) (t : ℕ) : S.dot (D + t • E) f = S.dot D f + t * S.dot E f := by rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
  refine (b.toCarries.cone_le B.rows.bundle off flat cheap (x := a * S.dot s f + 6 * M ^ 2 * (q * n)) rfl ((e.add (b.fast.smul a)).mono (by omega))
    (((e.add (b.fast.smul a)).add (b.fast.smul _)).mono (by omega)) ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · grw [map_add, b.slow.dot_le e b.dot, map_nsmul, nsmul_eq_mul]; push_cast; linarith [(by positivity : (0 : ℝ) ≤ T * M)]
  · grw [X.dot_long, e.dot_le e b.dot, lin, p.dot_le b.fast b.dot]; push_cast
    linarith [mul_le_mul_of_nonneg_left small T.cast_nonneg, congr(M ^ 2 * $(same.1)), (by positivity : (0 : ℝ) ≤ T * M), (by positivity : (0 : ℝ) ≤ T * (T * M))]
  grw [lin, X.null, e.dot_le b.fast b.dot, show n + 1 ≤ 2 * n by omega]
  push_cast; linear_combination B.rows.u * (6 * M * same.2 + 3 * (w * a) * M1)

variable (X k) in
def ideal : Set F := ⋃ n : ℕ, S.sec (k • X.A - k • X.U + n • X.A)

theorem IsBound.nonempty_layers [Variable B.φ] (b : IsBound r M s X Γ) (twists : AreTwists X.degrees Θ 𝔠 (w + 1)) (le : M ≤ q) (hk : k = q * (w + 1)) (hT : T = q * k) (hn : n = q * (q * T))
    (ha : a = q * (q * n)) (off : D₀.lower ((6 * a) • X.A) ≤ (w + 1 : ℕ) * a) : letI u := (a * S.dot s f + 6 * M ^ 2 * (q * n)) * B.rows.u
    letI d := 9 * M * ((w + 1 : ℕ) * a) * B.rows.u; Nonempty (Layers (coneOf Θ (square w a X B) (q ^ 6)) ((q ^ 6 : ℕ) * u) ((q ^ 6 : ℕ) * d + (3 * q ^ 4 : ℕ) * ((T + 1 : ℕ) * u + d))
      ((𝔠 : Set F) * X.degrees.sec (3 * n)) (ideal k X) Γ T n 4 (q ^ 5) C.toRingHom) := by
  have u0 := B.rows.pos; have M0 : 100 ≤ M := (Nat.le_mul_of_pos_right _ (by positivity)).trans b.big; have q0 := M0.trans le; have s0 := S.nonneg b.mem X.fast.1
  have T0 : 0 < T := by subst hT hk; positivity
  have long : 100 * T ≤ n := hn ▸ Nat.mul_le_mul q0 (Nat.le_mul_of_pos_left _ (by omega))
  have n0 : 0 < n := by omega
  let Q (j : ℕ) := X.top B (0 - (j * k) • X.U) ⊔ X.bot B a a 0
  have anti : Antitone fun j : ℕ => X.top B (0 - (j * k) • X.U) := fun _ _ l => X.hi_mono _ (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg (Nat.mul_le_mul_right k l)) _)
  have top : Q 0 = (square w a X B).hi := by simp only [Q, zero_mul, zero_smul, sub_zero, hi_square]; exact sup_of_le_left (X.lo_le _)
  have down : Antitone Q := anti.sup antitone_const
  have cones (c μ) (cheap : HasBoundedFibreZeros Γ _ _ c μ) (j) : cone (length B.V) (B.φ c) (Q j) (Q (j + 4)) ≤ _ := (gauge_sup_le (le_sup_of_le_right le_sup_right)).trans <|
    le_trans (Gauge.anti_right _ (sup_le_sup (Submodule.map_mono le_sup_left) (sup_le_sup (B.rows.bundle.loc_le _ 0)
      (le_sup_of_le_right (X.hi_mono _ (sub_le_sub_right (sub_le_self _ (nsmul_nonneg X.U_nonneg _)) _))))))
        (b.cone_le (B := B) w.succ_pos le hk hT hn ha off (Cross.flat_sub X.flat.zero_mem (j * k)) cheap)
  have eq : 3 * n = 3 * q ^ 4 * (w + 1) := by subst hn hT hk; ring
  refine Cone.nonempty_layers (P := square w a X B) (Q := Q) (fun x m => ⟨1, 𝔠.one_mem, x, S.mono (nsmul_le_nsmul_left X.nonneg (by omega)) (b.sec_le _ _ m), one_mul x⟩) ?_ down
    (fun j => ⟨le_sup_right, (down j.zero_le).trans top.le, fun m _ i => (Submodule.map_sup ..).trans_le (sup_le_sup (X.keeps_hi B.rows.bundle m) (X.keeps_lo B.rows.bundle m)) ⟨_, i, rfl⟩⟩)
    ⟨top, sup_of_le_right (by rw [show q ^ 5 * k = a by subst ha hn hT; ring]; exact le_sup_left)⟩ (fun j => iSup₂_le fun x m => ?_) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun j => by simpa [cone] using! cones 0 (T + 1 : ℕ) ⟨0, 0, .zero, zero_le_one, by simp⟩ j) cones
  · rintro _ ⟨c, i, x, m, rfl⟩; rw [eq] at m; obtain ⟨zero, e, i⟩ := twists.ring c i
    exact ⟨zero_add (3 * q ^ 4) ▸ Θ.mul zero (twists.step _ m), _, (coarse X.degrees (w + 1)).mul i m⟩
  obtain ⟨i, m⟩ := Set.mem_iUnion.1 m
  exact (Submodule.map_sup ..).trans_le (sup_le_sup ((B.rows.bundle.map_loc _ (add_mem (X.band.smul k).2 (nsmul_mem X.mem i)) m _).trans (B.rows.bundle.loc_le _ (k + i)))
    (X.keeps_lo (n := k + i) B.rows.bundle (S.mono ((add_le_add (sub_le_self _ (nsmul_nonneg X.U_nonneg k)) le_rfl).trans (add_nsmul ..).ge) m)))

end FormsAsCovers.Summit.Far.Cone
