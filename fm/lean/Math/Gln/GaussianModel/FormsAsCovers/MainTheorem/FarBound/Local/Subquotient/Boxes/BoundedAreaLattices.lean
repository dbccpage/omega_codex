import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GaugeSandwich

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Tiles (null_mono null_sup)
open scoped ENNReal NNReal

variable {K F P N : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f D G : P → ℝ} {b m : ℕ} {a ε ρ ρ' : ℝ} {A : Subring F} {C : ℝ≥0}
  {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {φ : F →+* Module.End V.R N}

namespace Rows

variable (B : Rows S r D₀ (space V φ)) (E : Ext N V)

def move (J : Site ↪ Site) : Rows S r D₀ (space V (φ.comp (moveHom J))) := { B with
  keeps D m s := B.keeps D m (S.copy _ s)
  axes m := (B.axes m).imp fun _ h => ⟨h.1, fun i _ => h.2.1 i _, h.2.2⟩ }

def extRow (D : P → ℝ) : Submodule E.U.R E.M := ⨆ (Y : Submodule V.R N) (_ : Words.Small Y ∧ Y ≤ B.row D), E.sub Y

theorem extRow_eq (h : Small (V := V) (B.row D)) : B.extRow E D = E.sub (B.row D) :=
  (iSup₂_le fun _ k => E.mono h k.2).antisymm (le_iSup₂_of_le (B.row D) ⟨h, le_rfl⟩ le_rfl)

theorem isSmall (m : D ∈ S.cone) : Small (V := V) (B.row D) := B.bundle.ne_top m le_rfl _

theorem map_extRow {x : Module.End V.R N} (l : (B.row D).map x ≤ B.row G) : (B.extRow E D).map (E.hom x) ≤ B.extRow E G :=
  Submodule.map_le_iff_le_comap.2 <| iSup₂_le fun Y k => Submodule.map_le_iff_le_comap.1 <| le_iSup₂_of_le (Y.map x) ⟨k.1.map x, (Submodule.map_mono k.2).trans l⟩ (E.map x k.1).ge

def ext : Rows S r D₀ (space E.U (E.hom.comp φ)) where
  row := B.extRow E
  u := B.u
  pos := B.pos
  mono _ _ l := biSup_mono fun _ k => ⟨k.1, k.2.trans (B.mono l)⟩
  keeps D m s := B.map_extRow E (B.keeps D m s)
  large m := (B.large m).trans ((congrArg (length _ · ⊥) (B.extRow_eq E (B.isSmall m))).trans (E.len (B.isSmall m))).ge
  small m := ((congrArg (length _ · ⊥) (B.extRow_eq E (B.isSmall m))).trans (E.len (B.isSmall m))).trans_le (B.small m)
  skoda a b c := by
    have s {U} (m : U ∈ S.cone) := B.isSmall (add_mem (add_mem a (nsmul_mem (S.sup_mem b c) r)) m)
    rw [B.extRow_eq E (s b), B.extRow_eq E (s c), B.extRow_eq E (s (S.sup_mem b c)), ← E.sup (s b) (s c)]
    exact E.mono ((s b).sup (s c)) (B.skoda a b c)
  axes m := by
    obtain ⟨x, comm, central, keeps, onto⟩ := B.axes m
    refine ⟨(E.hom <| x ·), fun i j => (comm i j).map _, fun i a => (central i a).map E.hom, fun i D => B.map_extRow E (keeps i D), fun U a b D c => ?_⟩
    have s := B.isSmall (add_mem c (add_mem a (nsmul_mem m r)))
    have := Finset.univ.sup_induction (f := fun i => (B.row _).map (x i)) (p := fun Y => Small (V := V) Y ∧ E.sub Y ≤ ⨆ i, (E.sub (B.row _)).map (E.hom (x i))) ⟨.bot, E.bot.trans_le bot_le⟩
      (fun _ p _ q => ⟨p.1.sup q.1, (E.sup p.1 q.1).trans_le (sup_le p.2 q.2)⟩) fun i _ => ⟨s.map _, le_iSup_of_le i (E.map _ s).le⟩
    rw [B.extRow_eq E s, B.extRow_eq E (B.isSmall c)]
    exact (E.mono this.1 ((onto U a b D c).trans (Finset.sup_univ_eq_iSup _).ge)).trans this.2

end Rows

theorem closed_inf {Λ : Degrees K F} {𝓕 𝓖 : Filter (Lat Λ)} (h : Lat.Closed 𝓕) (k : Lat.Closed 𝓖) : Lat.Closed (𝓕 ⊓ 𝓖) := ⟨fun J => (h.move J).inf (k.move J),
  fun e => let ⟨_, a, _, b, l⟩ := eventually_inf.1 e; eventually_inf.2 ⟨_, h.quot a, _, k.quot b, fun _ m _ z => l _ ⟨m.1 z, m.2 z⟩⟩,
  fun e => let ⟨_, a, _, b, l⟩ := eventually_inf.1 e; eventually_inf.2 ⟨_, h.ext a, _, k.ext b, fun _ m E => l _ ⟨m.1 E, m.2 E⟩⟩⟩

namespace Cross

variable (X : Cross S f) {W : Lat X.degrees}

abbrev sheet (B : Rows S r D₀ (space V φ)) : Sheet S r D₀ := ⟨V, N, φ, B⟩

variable (W b m G) in
structure Inside (B : Rows S r D₀ (space W.V W.φ)) : Prop where
  flat : G ∈ X.flat
  le : b ≤ m
  hi : length W.V W.hi (X.top (sheet B) G) = 0
  lo : length W.V (X.bot (sheet B) b m G) W.lo = 0

variable (r D₀ a) in
def boxed : Filter (Lat X.degrees) := ⨅ n : ℕ, 𝓟 {W | ∃ (B : Rows S r D₀ _) (G : _) (b m : ℕ), n ≤ b ∧ b * (m * B.u) ≤ a ∧ X.Inside G b m W B}

variable {X}

theorem eventually_boxed {p : Lat X.degrees → Prop} : (∀ᶠ W in X.boxed r D₀ a, p W) ↔
    ∃ n, ∀ ⦃W⦄ (B : Rows S r D₀ _) (G) (b m : ℕ), n ≤ b → b * (m * B.u) ≤ a → X.Inside G b m W B → p W := by
  refine (hasBasis_iInf_principal (Antitone.directed_ge ?_)).eventually_iff.trans (by simp only [true_and, Set.mem_ofPred_eq, forall_exists_index, and_imp])
  exact fun _ _ l _ ⟨B, G, b, m, k, h⟩ => ⟨B, G, b, m, l.trans k, h⟩

theorem closed_boxed : Lat.Closed (X.boxed r D₀ a) := by
  refine ⟨fun J _ e => eventually_boxed.2 ((eventually_boxed.1 e).imp fun n h W B G b m x y i => @h (W.move J) (B.move J) G b m x y ⟨i.1, i.2, i.3, i.4⟩),
    fun e => eventually_boxed.2 ((eventually_boxed.1 e).imp fun n h W B G b m x y i Z z => @h z.quot B G b m x y ⟨i.1, i.2, i.3, null_mono i.4 z.lo⟩),
    fun e => eventually_boxed.2 ((eventually_boxed.1 e).imp fun n h W B G b m x y i E => @h E.lat (B.ext E) G b m x y ?_)⟩
  have small {G} (flat : G ∈ X.flat) (n : ℕ) : Small (V := W.V) (B.row (G + n • X.A)) :=
    let ⟨t, d⟩ := flat; (B.isSmall (add_mem d.1 (nsmul_mem X.mem n))).mono (B.mono (X.more t))
  have eq {G} (flat : G ∈ X.flat) : X.top (sheet (B.ext E)) G = ⨆ n : ℕ, E.sub (B.row (G + n • X.A)) := iSup_congr fun n => B.extRow_eq E (small flat n)
  have lo {D} (flat : D ∈ X.flat) (l : X.top (sheet B) D ≤ X.bot (sheet B) b m G) : length E.U (X.top (sheet (B.ext E)) D) E.lat.lo = 0 := eq flat ▸ (Gauge.iSup_eq_zero _).2 fun n =>
    (E.length_big (small flat n) W.between_lo).trans (nonpos_iff_eq_zero.1 ((Gauge.mono_left _ ((B.bundle.row_le_loc _ n).trans l)).trans i.lo.le))
  exact ⟨i.1, i.2, eq i.flat ▸ (Gauge.iSup_eq_zero _).2 fun n => (E.length_iSup (W.finite n) (small i.flat)).trans ((Gauge.iSup_eq_zero _).1 i.hi n),
    null_sup (lo (flat_sub i.flat b) le_sup_left) (lo (sub_mem i.flat (nsmul_mem (show X.z ∈ X.flat from ⟨1, X.fibre⟩) m)) le_sup_right)⟩

theorem Inside.span_eq {B : Rows S r D₀ _} (h : X.Inside G b m W B) {Z} (z : W.Between Z) (A) : W.span A (Z ⊓ X.top (sheet B) G ⊔ X.bot (sheet B) b m G) = W.span A Z :=
  (W.span_eq_of_null le_sup_left ((Gauge.self_sup ..).trans (null_mono ((Gauge.self_inf ..).trans h.lo) (le_inf (inf_le_right.trans z.lo) (inf_le_left.trans (whole h.flat).le)))) A).trans
    (W.span_eq_of_null inf_le_left ((Gauge.self_inf ..).trans (nonpos_iff_eq_zero.1 ((Gauge.mono_left _ z.hi).trans h.hi.le))) A).symm

variable {q q' : ∀ B : Sheet S r D₀, B.Sub → B.Sub → ℝ}

theorem sandwich (t : X.degrees.IsTame A) (g : ∀ B, IsGauge X.degrees A B.φ C (q B)) (g' : ∀ B, IsGauge X.degrees A B.φ C (q' B)) (up : X.Upper ρ q) (down : X.Lower ρ' q')
    (le : q' ≤ q) (pos : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ ⦃W G m B Z⦄, X.Inside G b m W B → W.Between Z →
      q (sheet B) Z W.lo + q (sheet B) W.hi Z - q' (sheet B) W.hi W.lo ≤ (ρ - ρ' + ε) * (b * (m * B.u)) := by
  obtain ⟨k, k0, up⟩ := up
  have big : Tendsto (fun b : ℕ => b / k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop k0.ne')
  filter_upwards [big.eventually up, (big.atTop_mul_const' k0).eventually down, eventually_linear pos (3 * k * |ρ - ρ'|), eventually_ge_atTop k] with b up down many deep W G m B Z h z
  have cover : b ≤ (b / k + 1) * k ∧ (b / k + 1) * k ≤ b + k := Nat.succ_mul .. ▸ ⟨(Nat.lt_div_mul_add k0).le, by simpa using b.div_mul_le_self k⟩
  generalize (b / k + 1) * k = c at *
  have long := h.le
  replace h : X.Inside G c (m + k) W B := ⟨h.1, by omega, h.3, nonpos_iff_eq_zero.1 <| (Gauge.mono_left _ (sup_le_sup
    (X.hi_mono B.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg cover.1) _)) (X.hi_mono B.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.z_nonneg (m.le_add_right k)) _)))).trans h.4.le⟩
  have w : X.Piece (sheet B) c (m + k) G _ _ := whole h.flat
  let cut (Z : Submodule W.V.R W.N) : (sheet B).Sub := Z ⊓ X.top (sheet B) G ⊔ X.bot (sheet B) c (m + k) G
  have s {Z} (z : W.Between Z) : Stable X.degrees W.φ (cut Z) := .sup (.inf (fun _ _ m => Submodule.map_le_iff_le_comap.2 (z.stable m)) w.stable.1) w.stable.2
  have top (Z) : cut Z ≤ X.top (sheet B) G := sup_le inf_le_right w.le
  have mono : Monotone cut := fun _ _ l => sup_le_sup_right (inf_le_inf_right _ l) _
  replace up := @up (m + k) h.le (sheet B) G (fun | 0 => X.bot (sheet B) c (m + k) G | 1 => cut W.lo | 2 => cut Z | 3 => cut W.hi | _ + 4 => X.top (sheet B) G) (fun
    | 0 => ⟨h.1, le_rfl, le_sup_right, top _, s W.between_lo, w.stable.2⟩
    | 1 => ⟨h.1, le_sup_right, mono z.lo, top _, s z, s W.between_lo⟩
    | 2 => ⟨h.1, le_sup_right, mono z.hi, top _, s W.between_hi, s z⟩
    | 3 => ⟨h.1, le_sup_right, top _, le_rfl, w.stable.1, s W.between_hi⟩
    | _ + 4 => ⟨h.1, w.le, le_rfl, le_rfl, w.stable.1, w.stable.1⟩) rfl rfl
  replace down := (down _ h.le (sheet B) G h.flat).trans <| ((g' _).sub w.stable.1 (s W.between_hi) w.stable.2 (top _) le_sup_right (w.finite t).2).trans <|
    add_le_add (le _ _ _) <| ((g' (sheet B)).sub (s W.between_hi) (s W.between_lo) w.stable.2 (mono W.le) le_sup_right
      (ne_top_of_le_ne_top (w.finite t).2 (wordLen_le (le_sup_of_le_left (top _)) le_rfl))).trans (add_le_add_right (le _ _ _) _)
  rw [← (g (sheet B)).congr (h.span_eq z A) (h.span_eq W.between_lo A), ← (g (sheet B)).congr (h.span_eq W.between_hi A) (h.span_eq z A),
    ← (g' (sheet B)).congr (h.span_eq W.between_hi A) (h.span_eq W.between_lo A)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at up
  have u0 := B.pos
  have near : (c * (m + k : ℕ) - b * m : ℝ) ∈ Set.Icc (0 : ℝ) (3 * k * m) := ⟨sub_nonneg.2 (mod_cast by nlinarith), sub_le_iff_le_add.2 (mod_cast by nlinarith)⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self (ρ - ρ')) near.2 near.1 (abs_nonneg _)) u0.le, mul_le_mul_of_nonneg_right many (show 0 ≤ m * B.u by positivity)]

end Cross

end FormsAsCovers.Summit.Far.Boxes
