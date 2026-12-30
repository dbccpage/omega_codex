import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.OneSidedRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' N K c : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {h a b g o : Deg H'} {m η ε : ℝ}
  {M : SecMod R X' H'} {E : (X'.self.all.axes H').Mod R}

local notation "𝐀" => X'.self.all.rich H'

theorem nef_rest (k : f.lines.Fits H H') (e) : k.ends - 2 • k.tip e ∈ (𝐀).nef := by
  have unit : k.tip (e.1, true) + k.tip (e.1, false) - 2 • k.tip e ∈ (𝐀).nef := by
    obtain ⟨i, b⟩ := e
    refine (congrArg Grand.Limit.IsConvex ?_).mp (f.lines.convex_unit (bif b then -1 else 1) i)
    rw [← k.tip_true_sub_tip_false]; ext p; cases b <;> simp <;> ring
  rw [Lines.Fits.ends, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ e.1), Fintype.sum_bool, add_sub_assoc]
  exact add_mem (sum_mem fun _ _ => sum_mem fun _ _ => f.lines.convex_pole _) unit

theorem abs_chi_lines (k : f.lines.Fits H H') (nef : h ∈ (𝐀).nef) {t : ℚ} (pos : (0 : ℝ) ≤ t) (tips : ∀ e, Dom 𝐀 ((c : ℝ) • h) ((t : ℝ) • k.tip e)) (w : ι × Bool → ℤ) (s : Finset ι)
    {x y : ℝ} (l : x + #s * c ≤ y) (dom : Dom 𝐀 (x • h) a) :
    |E.obj.chi (a + ∑ i ∈ s, ∑ b, w (i, b) • (t : ℝ) • k.tip (i, b))| ≤ (∏ i ∈ s, (2 * |(w (i, true) + w (i, false) : ℝ)| + 1)) * (cost d' y * size h E) := by
  induction s using Finset.cons_induction generalizing a x with
  | empty => simpa using (Frame.abs_chi_le_row E a).trans (row_le nef (dom.of_le (y := y) nef (by simpa using l)) E)
  | cons i s _ ih =>
    rw [card_cons, Nat.cast_succ] at l
    have u := ih (by linarith only [l, c.cast_nonneg (α := ℝ)]) dom
    have v := ih (x := x + c) (by linarith only [l]) ((dom.add (tips (i, true))).congr (add_smul ..).symm rfl)
    have := eq_add_of_sub_eq (chi_tips k E i true pos (a + ∑ i ∈ s, ∑ b, w (i, b) • (t : ℝ) • k.tip (i, b)) (w (i, true)) (w (i, false)))
    rw [add_right_comm] at v; rw [Bool.not_true] at this
    grw [sum_cons, add_comm (∑ b, _), ← add_assoc, Fintype.sum_bool, this, abs_add_le (_ * _), abs_mul, abs_sub, u, v, prod_cons]
    exact le_of_eq (by ring)

variable (M h K m ε E) in
structure Mimics {S : Type} [Ring S] [BigLength S] (C : ℝ) (T : (X'.self.all.axes H').Mod S) : Prop where
  small : size h T ≤ C * m
  kill {g : Deg H'} : 0 ≤ g.1 → Dom 𝐀 ((K : ℝ)⁻¹ • h) g → (∀ a b, M.ground.act a b (X'.self.all.of g 1) = 0) → Kills ((X'.self.all.cox H').form g) (𝟙 T.obj)
  same {t : (Deg H' → ℝ) →ₗ[ℝ] ℝ} {B : ℝ} : 0 ≤ B → (∀ F : (X'.self.all.axes H').Mod S, ThickOn (X'.self.all.cox H') h F → |t F.obj.chi| ≤ B * size h F) →
    |t T.obj.chi - t E.obj.chi| ≤ B * (ε * m)

variable (N K c η ε) in
def HasCentres (z : Sizes d d' (Fintype.card ι)) (C : ℝ) (K₀ J : ℕ) (δ : ℝ) : Prop := ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {L : Levels f.lines H H'} {M : SecMod R X' H'} {h m n n'} {x : ℝ}, L.IsOld → L.Late z n → 1 / 2 ^ n ≤ δ →
  n + d' < n' → IsEven K h m (δ * m) M → Dom (X'.self.all.rich H') ((c : ℝ) • h) (L.wide n') → (L.pol n').1 ≤ x • h.1 →
  (∀ y ∈ L.kill, Dom (X'.self.all.rich H') ((K : ℝ)⁻¹ • h) y.g ∧ ∀ a b, M.ground.act a b y.x = 0) →
  ∃ E, IsRounding (X'.self.all.rich H') K K₀ h (η * m) (X'.self.all.of · 1) M.ground E ∧ ∀ j ≤ d', letI e := (4 ^ (n' + J) : ℝ) • L.fits.ends
    ∃ U S T Q, Joins (U := U) n (n' + J) (C * (4 ^ J) ^ Fintype.card ι * m) ε L z (M.twist ((N + 1 + j) • h + N • e)) S T Q ∧
      Mimics K h m η M ((tw _ _ ((N + 1 + j) • h)).obj E) C ((tw _ _ (-(N • e))).obj T)

variable {J W j n' : ℕ} {e : Deg H'} {k : f.lines.Fits H H'} {B C : ℝ} {s : Deg H' → X'.self.all.Alg H'}

variable (N c h o J W j n' e k) in
structure IsCentre : Prop where
  nef : h ∈ (𝐀).nef
  tips : Dom 𝐀 ((c : ℝ) • h) ((4 ^ n' : ℝ) • k.ends)
  eq : (4 ^ (n' + J) : ℝ) • k.ends = e
  centre : (N + 1 + j) • h + N • e = o
  le : j ≤ d' ∧ d' + c ≤ N ∧ 2 * N + j + 2 * N * 4 ^ J * c + 1 ≤ W

namespace IsCentre
variable (z : IsCentre N c h o J W j n' e k)
include z

theorem convex : h + e ∈ (𝐀).nef := add_mem z.nef (z.eq ▸ PointedCone.smul_mem _ (by simp) k.convex_ends)

theorem window (u : Dom 𝐀 ((N : ℝ) • (h + e)) a) : a + o - h ∈ upTo 𝐀 (2 * N + j + 2 * N * 4 ^ J * c) h :=
  ⟨by convert add_mem u.1 (nsmul_mem z.nef j) using 1; rw [← z.centre]; module, by convert add_mem u.2 (nsmul_mem z.tips.2 (2 * N * 4 ^ J)) using 1; rw [← z.centre, ← z.eq]; module⟩

theorem inside (a) (u : Dom 𝐀 ((N : ℝ) • (h + e)) a) : a + o ∈ upTo 𝐀 W h := by simpa using upTo_add z.nef (z.window u) (nsmul_upTo z.nef (le_refl 1)) z.le.2.2

theorem ray {i : ℕ} (l : i ≤ d') : Dom 𝐀 ((N : ℝ) • (h + e)) (i • (h + e)) := Nat.cast_smul_eq_nsmul ℝ i (h + e) ▸ .of_abs z.convex (by have := z.le; simp; omega)

theorem split (i : ℕ) : i • (h + e) + o = (N + 1 + j + i) • h + ∑ x, ((N + i) * 4 ^ J : ℤ) • (4 ^ n' : ℝ) • k.tip x := by
  rw [← smul_sum, ← smul_sum, ← z.centre, ← z.eq, Lines.Fits.ends]; module

set_option maxHeartbeats 600000 in
theorem sizes (r : IsRounding 𝐀 K W h η s M.ground E) (little : η ≤ m) (start : size h E ≤ 2 * (d' + 1) * m) (m0 : 0 ≤ m)
    (bound : B = (4 * (N + d') + 1) ^ Fintype.card ι * cost d' (N + 1 + d' + d' + Fintype.card ι * c) * (2 * (d' + 1)) + 2) :
    size (h + e) ((tw _ _ o).obj E) ≤ (d' + 1) * B * (4 ^ J) ^ Fintype.card ι * m := by
  have nef := z.nef; have top := z.le.1
  have lines {i : ℕ} (le : i ≤ d') (w : ι × Bool → ℤ) {a} (u : Dom 𝐀 ((N : ℝ) • (h + e)) a) (sum : a + o = (N + 1 + j + i) • h + ∑ x, w x • (4 ^ n' : ℝ) • k.tip x) {y : ℝ}
      (y0 : 0 ≤ y) (y1 : y ≤ (4 ^ J) ^ Fintype.card ι) (l : y * ∏ x, (2 * |(w (x, true) + w (x, false) : ℝ)| + 1) ≤ ((4 * (N + d') + 1) * 4 ^ J) ^ Fintype.card ι) :
      y * (len (M.obj (a + o)) + m) ≤ B * (4 ^ J) ^ Fintype.card ι * m := by
    have := le_of_abs_le <| abs_chi_lines (E := E) (c := c) k nef (t := 4 ^ n') (by simp) (fun x => by simpa using dom_tips k nef (by simp) z.tips 1 {x}) w univ le_rfl
      (a := (N + 1 + j + i) • h) (x := N + 1 + d' + d') (Nat.cast_smul_eq_nsmul ℝ _ h ▸ .of_abs nef (by norm_cast; omega))
    have _ := cost_twist_constant_pos d' (N + 1 + d' + d' + Fintype.card ι * c)
    rw [Fintype.sum_prod_type] at sum
    rw [Rat.cast_pow, Rat.cast_ofNat, ← sum, card_univ] at this
    grw [show len (M.obj (a + o)) ≤ _ from (r.len_le (z.inside a u)).1, this, start, little, add_assoc (_ * _), mul_add, ← mul_assoc y, l, y1, bound, mul_pow]
    exact le_of_eq (by ring)
  have J1 : (1 : ℝ) ≤ 4 ^ J := one_le_pow₀ (by norm_num)
  have factor {i : ℕ} (le : i ≤ d') : 2 * |((N + i) * 4 ^ J + (N + i) * 4 ^ J : ℝ)| + 1 ≤ (4 * (N + d') + 1) * 4 ^ J := by grw [abs_of_nonneg (by positivity), le]; linarith only [J1]
  refine (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ (B * (4 ^ J) ^ Fintype.card ι * m) fun i l => ?_).trans_eq (by simp; ring))
  rw [mem_range_succ_iff] at l
  grw [Tests.Mods.row_tw, (r.len_le (z.inside _ (z.ray l))).2, little, ← lines l _ (z.ray l) (z.split i) zero_le_one (one_le_pow₀ J1) (by
    rw [one_mul, prod_const]; push_cast; exact pow_le_pow_left₀ (by positivity) (factor l) _)]
  exact (one_mul _).ge

variable {U : Ultrafilter (X'.self.flat.Fn → X'.self.Fn)} {ρ : IsRetraction X' U} {S : Power R U} {Q : (X'.self.wide.axes H').Mod S.S} {δ : ℝ} (even : IsEven K h m δ M)
  (r : IsRounding (X'.self.all.rich H') K W h η (X'.self.all.of · 1) M.ground E) (q : IsRounding (X'.self.wide.rich H') K W h η (X'.self.wide.of · 1) (M.sharp ρ S) Q)
include even r q

set_option maxHeartbeats 600000 in
theorem mimics {φ mem F} (res : Restricts (R := S.S) (Y := X'.self) (H := H') ⟨.id _, φ, mem⟩ F) (little : η ≤ m) (m0 : 0 ≤ m) (start : size h E ≤ 2 * (d' + 1) * m)
    (back : (d' + 1) * (cost d' (N + 1 + d' + d') * (2 * (d' + 1)) + 2) ≤ C) (same : ∀ {V} {E T : (X'.self.all.axes H').Mod S.S} {t : (Deg H' → ℝ) →ₗ[ℝ] ℝ} {B}, 0 ≤ B →
      (∀ F : (X'.self.all.axes H').Mod S.S, ThickOn (X'.self.all.cox H') h F → |t F.obj.chi| ≤ B * size h F) → ThickOn (X'.self.all.cox H') h E → ThickOn (X'.self.all.cox H') h T →
      IsNear V E ((N : ℝ) • h) η 𝐀 → IsNear V T ((N : ℝ) • h) η 𝐀 → |t T.obj.chi - t E.obj.chi| ≤ B * (ε * m)) :
    Mimics K h m ε M ((tw _ _ ((N + 1 + j) • h)).obj E) C ((tw _ _ (-(N • e))).obj (F ((tw _ _ o).obj Q))) := by
  have nef := z.nef; have far := z.le
  refine ⟨?_, fun {g} pos u k => ?_, fun {t B} B0 bound => ?_⟩
  · refine (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ (cost d' (N + 1 + d' + d') * (2 * (d' + 1) * m) + m + m) fun i k => ?_).trans (by grw [← back]; exact le_of_eq (by simp; ring)))
    rw [mem_range] at k
    have mem := nsmul_upTo nef (by omega : N + 1 + j + i ≤ W); have _ := cost_twist_constant_pos d' (N + 1 + d' + d')
    rw [Tests.Mods.row_tw, res.row_eq, Tests.Mods.row_tw, show i • h + -(N • e) + o = (N + 1 + j + i) • h by rw [← z.centre]; module]
    refine (q.len_le (upTo_same _ mem)).2.trans (add_le_add ((S.len_obj _).trans_le ((r.len_le mem).1.trans (add_le_add ?_ little))) little)
    grw [le_of_abs_le (Frame.abs_chi_le_row ..), ← start]
    exact row_le nef (Nat.cast_smul_eq_nsmul ℝ _ h ▸ .of_abs nef (by norm_cast; omega)) E
  · rw [← form_x pos] at k
    refine Tests.Mods.kills_twist_obj.2 (res.kills (z := termForm ((X'.self.all.cox H').form g)) rfl ?_ (Tests.Mods.kills_twist_obj.2 (q.kill (dom_same _ u) (M.sharp_kill ρ S k))))
    change (Diagonal.PartialClassEmbedding.termMap X' H').alg _ = _
    rw [form_x pos, Map.alg_of _ (X'.self.all.one pos), Map.alg_of _ (X'.self.all.one pos), RingHom.map_one, RingHom.map_one]
  have iff {E : (X'.self.all.axes H').Mod S.S} := have i := thickOn_iff_loss (E := E) even.ample even.nonneg; i.1.trans i.2
  have mem a (u : Dom 𝐀 ((N : ℝ) • h) a) : a + (N + 1 + j) • h ∈ upTo 𝐀 W h :=
    upTo_mono nef (by omega : 2 * N + 1 + j ≤ W) ⟨by convert add_mem u.1 (nsmul_mem nef (1 + j)) using 1; module, by convert u.2 using 1; module⟩
  rw [show ((tw _ _ (-(N • e))).obj (F ((tw _ _ o).obj Q))).obj.chi = ((tw _ _ ((N + 1 + j) • h)).obj Q).obj.chi from funext fun a => by
    rw [Frame.chi_shift, res.chi_eq, Frame.chi_shift, Frame.chi_shift, ← z.centre]; exact congrArg _ (by abel)]
  generalize (N + 1 + j) • h = b at mem
  rw [← restricts_term.chi_eq, ← S.chi_copy]
  exact same B0 bound (iff.2 (by simpa only [S.loss_copy] using r.thick_tw even.ample b)) (iff.2 ((q.thick_tw (ample_same _ even.ample) b).congr'
    (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => (restricts_term.loss_eq (g := θ • h) (smul_nonneg z.le even.nonneg)).symm)))
    ((((r.twist mem).of_iso (M.groundTwist b)).copy S).of_iso ((M.twist b).groundIso ρ S).symm)
    (restricts_term.near ((q.twist fun a u => upTo_same _ (mem a (dom_same _ u))).of_iso (M.sharpTwist b ρ S)))

end IsCentre

theorem Levels.dom_more (L : Levels f.lines H H') (c1 : 1 ≤ c) (dom : Dom 𝐀 ((c : ℝ) • h) (L.wide n')) (n) : Dom 𝐀 ((c : ℝ) • (h + (4 ^ n : ℝ) • L.fits.ends)) (L.wide n) :=
  .of_nef (L.nef_wide _) <| by
    have : (0 : ℝ) ≤ c - 1 := sub_nonneg.2 (mod_cast c1)
    convert add_mem dom.2 ((𝐀).nef.smul_mem (r := ((c - 1) * 4 ^ n + 4 ^ n' : ℝ)) (x := L.fits.ends) (by positivity) L.fits.convex_ends) using 1
    rw [wide, wide, L.mid_pol, L.mid_pol, pol, pol]; module

set_option maxHeartbeats 600000 in
theorem IsCentre.isJoinable {L : Levels f.lines H H'} {y : Sizes d d' (Fintype.card ι)} {U : Ultrafilter _} {ρ : IsRetraction X' U} {S : Power R U} {Q δ γ m'} {x : ℝ}
    (z : IsCentre N c h o J W j n' e L.fits) (even : IsEven K h m δ M) (r : IsRounding 𝐀 K W h η s M.ground E)
    (q : IsRounding (X'.self.wide.rich H') K W h η (X'.self.wide.of · 1) (M.sharp ρ S) Q) (old : L.IsOld) (far : 63 * (y.M : ℕ) * c + c ≤ N ∧ W + 2 ≤ K)
    (dom : Dom 𝐀 ((c : ℝ) • (h + e)) (L.wide (n' + J))) (le : L.h.1 ≤ x • h.1) (kill : ∀ y ∈ L.kill, Dom 𝐀 ((K : ℝ)⁻¹ • h) y.g ∧ ∀ a b, M.ground.act a b y.x = 0)
    (small : cost d' N * size (h + e) ((tw _ _ o).obj E) + η ≤ m')
    (tiny : η ≤ γ) : IsRoundedByWideComplex (n' + J) m' γ L y (M.twist o) ρ S ((tw _ _ o).obj Q) := by
  have rows {a} (k : a ∈ L.rows y (n' + J) 63) : Dom 𝐀 ((63 * (y.M : ℕ) * c : ℝ) • (h + e)) a := (Dom.mono k (dom.smul (x := 63 * (y.M : ℕ)) (by positivity)).2).congr (smul_smul ..) rfl
  have less {a} (k : a ∈ L.rows y (n' + J) 21) : a ∈ L.rows y (n' + J) 63 := Levels.rows_mono (by norm_num) k
  have inner {a} (k : a ∈ L.rows y (n' + J) 63) := (rows k).of_le (y := N) z.convex (by exact_mod_cast le_self_add.trans far.1)
  have large (g : Deg H') : ∃ x : ℝ, g.1 ≤ x • h.1 := (L.large g).elim fun y l => ⟨|y| * x, l.trans (by rw [mul_smul]; exact smul_le_smul' (le_abs_self y) le (abs_nonneg y) L.nonneg)⟩
  have wide := ample_same X'.self.wide even.ample
  refine ⟨old, ((q.twist fun a u => upTo_same _ (z.inside a (inner (dom_same X'.self.all u)))).of_iso (M.sharpTwist o ρ S)).mono (fun _ => id) tiny,
    (thickOn_iff L.nonneg).2 (tendsto_thin_equations wide even.nonneg L.nonneg (large _) ((thickOn_iff_loss wide even.nonneg).2.2 (q.thick_tw wide o))),
    fun y i => ⟨Tests.Mods.kills_twist_obj.2 (q.kill (y := termForm y) (dom_same _ (kill y i).1) (M.sharp_kill ρ S (kill y i).2)), fun a b => ?_⟩, fun a u => ?_, fun g _ pos p => ?_⟩
  · exact (Category.id_comp _).symm.trans (((M.groundTwist o).hom.comm a b y.x).symm.trans ((Category.comp_id _).trans ((kill y i).2 ..)))
  · refine (r.len_le (z.inside a (inner (less u)))).1.trans (le_trans ?_ small)
    grw [le_of_abs_le (Frame.abs_chi_le_row ..), ← Tests.Mods.row_tw, row_le z.convex (inner (less u))]
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' (le_add_self.trans far.2)
    have le : 2 * N + j + 2 * N * 4 ^ J * c ≤ K := (le_self_add.trans z.le.2.2).trans (le_of_add_le_add_right far.2)
    exact (even.eventually_le pos (large g) p).mono fun θ k a u b e => k _ (upTo_mono z.nef le (z.window (inner (less u)))) _ ((add_sub_add_right_eq_sub ..).trans e)

set_option maxHeartbeats 800000 in
theorem exists_centres_ge (z : Sizes d d' (Fintype.card ι)) (c1 : 1 ≤ c) (least : ℕ) :
    ∃ N ≥ least, ∃ C > 0, ∀ K₀ J, ∀ᶠ K in atTop, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, HasCentres N K c η ε z C K₀ J δ := by
  refine ((eventually_ge_atTop least).and ((eventually_ge_atTop (63 * (z.M : ℕ) * c + c + d')).and (exists_same_value d'))).exists.imp fun N => .imp_right ?_
  rintro ⟨far, same⟩
  obtain ⟨B, B0, bound⟩ : ∃ B > 0, B = (4 * (N + d') + 1) ^ Fintype.card ι * cost d' (N + 1 + d' + d' + Fintype.card ι * c) * (2 * (d' + 1)) + 2 :=
    ⟨_, by have := cost_twist_constant_pos d' (N + 1 + d' + d' + Fintype.card ι * c); positivity, rfl⟩
  obtain ⟨C, C1, BC, total, back⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((d' + 1) * B)).and ((eventually_ge_atTop (cost d' N * ((d' + 1) * B) + 1)).and
    (eventually_ge_atTop ((d' + 1) * (cost d' (N + 1 + d' + d') * (2 * (d' + 1)) + 2)))))).exists
  refine ⟨C, by positivity, fun K₀ J => ?_⟩
  have c0 := cost_twist_constant_pos d' N
  obtain ⟨W, first, wide⟩ := exists_ge_ge K₀ (2 * N + d' + 2 * N * 4 ^ J * c + 1)
  obtain ⟨D, round⟩ := exists_roundings d' W
  filter_upwards [eventually_ge_atTop (D + (W + 2))] with K big ε p η η0
  obtain ⟨γ, γ0, joins⟩ := exists_joins z p
  obtain ⟨δ, δ0 : 0 < δ, three, four, five, six, seven⟩ := (eventually_mem_nhdsWithin.and ((eventually_mul_le 1 γ0).and ((eventually_mul_le D γ0).and
    ((eventually_mul_le D one_pos).and ((eventually_mul_le D η0).and (eventually_mul_le (6 * N * D) η0)))))).exists
  refine ⟨δ, δ0, ?_⟩
  intro P P' R _ _ _ _ _ _ X X' f H H' L M h m n n' _ old l late lt even dom le kill
  obtain ⟨U, ρ⟩ := exists_retraction X'
  obtain ⟨S⟩ : Nonempty (Power R U) := inferInstance
  obtain ⟨⟨⟨E, r⟩, Q, q⟩, F, res⟩ := And.intro (round K (le_self_add.trans big) ρ S even) ((f.moving X'.self univ).exists_restricts S.S H')
  have nef := even.ample.nef
  have m0 := (len_nonneg _).trans (even.len_le _ le_rfl)
  have error {x} (l : D * δ ≤ x) : D * (δ * m) ≤ x * m := by grw [← mul_assoc, l]
  have little := (error five).trans_eq (one_mul m)
  refine ⟨E, ⟨r.thick, r.kill, let ⟨Z, u, v, k⟩ := r.near; ⟨Z, u, v, fun a i => (k a (upTo_mono nef first i)).imp_right (·.trans (error six))⟩⟩, fun j top => ?_⟩
  have start : size h E ≤ 2 * (d' + 1) * m := (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ (m + m) fun i k => have k := mem_range_succ_iff.1 k
    (r.len_le (nsmul_upTo nef (by omega))).2.trans (add_le_add (even.len_le i k) little)).trans_eq (by simp; ring))
  have y : IsCentre N c h _ J W j n' _ L.fits := ⟨nef, (L.dom_ends n').mono dom.2, rfl, rfl, top, by omega, by grw [top, wide]⟩
  have small := y.sizes r little start m0 bound
  have more := le_mul_of_one_le_left m0 (one_le_pow₀ (n := Fintype.card ι) (one_le_pow₀ (n := J) (by norm_num : (1 : ℝ) ≤ 4)))
  have grows : (4 ^ J) ^ Fintype.card ι * m ≤ C * (4 ^ J) ^ Fintype.card ι * m := by grw [← C1, one_mul]
  refine ⟨U, S, _, (joins l (late.trans ((one_mul δ).ge.trans three)) (lt.trans_le le_self_add) (y.isJoinable (m' := C * (4 ^ J) ^ Fintype.card ι * m) even r q old
    ⟨le_self_add.trans far, le_add_self.trans big⟩ (L.dom_more c1 dom _) ((L.le_pol n').trans le) kill (by grw [small, little, ← total]; linarith only [more])
    ((error four).trans (mul_le_mul_of_nonneg_left (more.trans grows) γ0.le))) res).imp fun _ k => ⟨k, y.mimics even r q res little m0 start back fun {_ _ _ t B} B0 bound a b u v => ?_⟩⟩
  have iff {E : (X'.self.all.axes H').Mod S.S} := (thickOn_iff_loss (E := E) even.ample even.nonneg).1
  linear_combination same (Frame.moves X'.self H') (t := t) even.ample B0 (fun F k => bound F (iff.2 k)) (iff.1 a) (iff.1 b) u v + B * m * seven

end FormsAsCovers.Summit.Far.Line
