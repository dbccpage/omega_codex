import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Cells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.DifferenceIdentity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.BaseSections

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Diagonal (secs termwise)
open Diagonal.PartialClassEmbedding (termMap)
open FormsAsCovers.Near (ThickOn)

section
variable {G B S R ι : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {M M' : GrMod 𝒜 (Spaces R)} {E : 𝔸.Mod R} {k a b : G} {η : ℝ}

theorem isoError_near (u : M ⟶ M') (a b x) : |isoError (M.act a b x) - isoError (M'.act a b x)| ≤ isoError (u.app a) + isoError (u.app b) := by
  simp only [abs_le, isoError_eq]
  constructor <;> linarith [congrArg rank (u.comm a b x), rank_sylvester (M.act a b x) (u.app b), rank_sylvester (u.app a) (M'.act a b x),
    rank_comp_le_left (M.act a b x) (u.app b), rank_comp_le_right (u.app a) (M'.act a b x), rank_le_src (u.app a), rank_le_tgt (u.app a), rank_le_src (u.app b), rank_le_tgt (u.app b)]

theorem isoError_le_outer {U V W Z : Spaces R} (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ Z) : isoError g ≤ isoError (f ≫ g) + isoError (g ≫ h) := by
  simp only [isoError_eq]; linarith [rank_comp_le_right f g, rank_comp_le_left g h, rank_le_src (f ≫ g), rank_le_tgt (g ≫ h)]

variable [Module ℝ G] {A : Language.Rich 𝔸} (n : IsNear M E k η A)
include n

theorem IsNear.row_le (d : Dom A k a) : len ((coh 0 E).obj a) + irreg E a ≤ len (M.obj a) + η := by
  obtain ⟨Z, u, v, l⟩ := n
  have := l a d
  rw [isoError_eq, isoError_eq] at this; linarith [rank_le_src (v.app a), rank_le_tgt (u.app a)]

theorem IsNear.act_le (p : Dom A k a) (q : Dom A k b) (x) : isoError ((coh 0 E).act a b x) ≤ isoError (M.act a b x) + 2 * η := by
  obtain ⟨Z, u, v, l⟩ := n
  linarith [l a p, l b q, le_of_abs_le (isoError_near u a b x), neg_le_of_abs_le (isoError_near v a b x), Frame.irreg_nonneg E a, Frame.irreg_nonneg E b]

theorem IsNear.copy {U : Ultrafilter ι} (L : Power R U) : IsNear (M.map L.J) (L.copy E) k η A := by
  obtain ⟨Z, u, v, l⟩ := n
  refine ⟨_, (GrMod.mapCoefficientsFunctor 𝒜 L.J).map u, (GrMod.mapCoefficientsFunctor 𝒜 L.J).map v ≫ (L.cohCopy E 0).inv, fun c d => le_trans ?_ (l c d)⟩
  refine add_le_add (add_le_add (L.isoError_map _).le ((isoError_comp_le (L.J.map (v.app c)) ((GrMod.eval _ _ c).mapIso (L.cohCopy E 0)).inv).trans_eq ?_)) (L.irreg_copy ..).le
  rw [L.isoError_map, isoError_of_isIso (Iso.inv _), add_zero]

end

theorem thickOn_iff_loss {P A R : Type} [Ring A] [Ring R] [Algebra ℚ R] [BigLength R] {S : Tests.Space P} {d} {F : Tests.Filtration S d A} [F.IsWhole] {H h} {E : (F.axes H).Mod R}
    (am : IsAmple (F.rich H) h) (p : 0 ≤ h.1) : (ThickOn (F.cox H) h E ↔ Tendsto (fun θ : ℝ => thin (equations F H) h (θ • h) E) (𝓝[>] 0) (𝓝 0)) ∧
    (Tendsto (fun θ : ℝ => thin (equations F H) h (θ • h) E) (𝓝[>] 0) (𝓝 0) ↔ Tendsto (fun θ : ℝ => loss h (θ • h) (F.of (θ • h) 1) E) (𝓝[>] 0) (𝓝 0)) :=
  ⟨(thickOn_iff p).trans ⟨tendsto_thin_equations .polar p p ⟨1, by simp⟩, tendsto_thin_equations am p p ⟨1, by simp⟩⟩,
    tendsto_congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => thin_equations (g := θ • h) (smul_nonneg z.le p))⟩

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d d' n n' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {a b g h : Deg H'} {N m η : ℝ}
  {U : Ultrafilter (X'.self.flat.Fn → X'.self.Fn)} (r : IsRetraction X' U) (J : Power R U)

local notation "𝐀" => X'.self.all.rich H'

theorem Product.pull_mem (k : f.lines.Fits H H') {a b : Deg H} {s} (m : s ∈ secs X (b - a).1) (g) : f.pull s ∈ secs X' (k.up b + g - (k.up a + g)).1 := by
  rw [add_sub_add_right_eq_sub]
  obtain e | ⟨E, c, l, h⟩ := m
  · rw [(map_eq_zero_iff _ (termwise X).injective).1 e, map_zero]; exact zero_mem _
  exact Diagonal.sections_mono₂ (fun _ => l _) (f.hom.up_mem c (.inr ⟨E, c, le_rfl, h⟩))

namespace SecMod
variable (M : SecMod R X' H') (k : f.lines.Fits H H')

def rows (g : Deg H') : SecMod R X H where
  obj a := M.obj (k.up a + g)
  act _ _ s := M.act _ _ (f.pull s)
  one _ := (congrArg _ (map_one f.pull)).trans (M.one _)
  add u v := (congrArg _ (map_add f.pull ..)).trans (M.add (f.pull_mem k u g) (f.pull_mem k v g))
  mul u v := (congrArg _ (map_mul f.pull ..)).trans (M.mul (f.pull_mem k u g) (f.pull_mem k v g))

theorem by_sharp {s} (m : s ∈ secs X' (b - a).1) : by' (M.sharp r J) a b (termwise X' s) = J.J.map (M.act a b s) :=
  M.sharp_act r J (of_mem ..) (value_of (F := X'.self.wide) (g := b - a) m)

theorem by_one (p : 0 ≤ (b - a).1) : isoError (by' (M.sharp r J) a b 1) = isoError (M.act a b 1) := by
  rw [← map_one (termwise X'), M.by_sharp r J (Diagonal.one_mem_secs_of_nonneg p), J.isoError_map]

set_option maxHeartbeats 600000 in
theorem free_rows (T g) : Nonempty (((M.rows k g).free k T).map J.J ≅ (f.shift X'.self).free k T (rowsAt k (M.sharp r J) g)) := by
  have act {a b e : Deg H} {s t} (m : s ∈ secs X (b - a).1) (n : t ∈ (f.hom.under X'.self).wide.sec e) (deg : e = b - a) (eq : t = byTerms (f.hom.under X'.self) s) :
      (rowsAt k (M.sharp r J) g).act a b ((f.hom.under X'.self).wide.of e t) = J.J.map ((M.rows k g).act a b s) := by
    subst deg
    have : (f.hom.under X'.self).wide.IsWhole := ⟨rfl⟩
    refine ((f.wideUp X'.self k).res_act ((M.sharp r J).twist g) n).trans (.trans ?_ (M.by_sharp r J (f.pull_mem k m g)))
    rw [by', add_sub_add_right_eq_sub, ← byTerms_self, ← f.byTerms_under, ← eq]; rfl
  rw [f.shift_eq]
  refine J.corner_iso _ _ (Hom.isoMk' (fun _ => .refl _) fun a b x m => ?_) fun a => (Category.comp_id _).trans (Eq.symm ((Category.id_comp _).trans
    (act (e := 0) (cellOf_mem f T _ _) (Shift.diag_mem ..) (sub_self _).symm ((f.shiftOf_diag ..).trans ((exists_cell X T.pos _).choose_spec _)))))
  refine (Category.comp_id _).trans ((congrArg J.J.map ((M.rows k g).lowered_act k m)).trans (Eq.symm ((Category.id_comp _).trans ?_)))
  obtain ⟨s, n, rfl⟩ := exists_of m
  exact (((f.shiftOf _).toWide k).res_act _ n).trans (act (e := k.mid (b - a)) (low_mem k m) ((f.shiftOf _).mem n) (map_sub ..)
    ((f.shiftOf_ring _ s).trans (congrArg (fun s => byTerms _ (f.lower (X'.self.fn s))) (value_of n).symm)))

end SecMod

namespace Levels
variable [Algebra ℚ R] {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} {Y : X'.Over} {W : WideMod Y H' R} {Q : (Y.wide.axes H').Mod R}

theorem IsRounded.of_iso {M M' : (L.stage R n).Mod} {Q} (q : L.IsRounded z n M m η Q) (i : M' ≅ M) : L.IsRounded z n M' m η Q :=
  let ⟨Z, u, v, k⟩ := q.near
  ⟨q.has, q.size, Z, u ≫ i.inv, v, fun c a b => (k c a b).imp_left (IsIso.comp_isIso' · ((GrMod.eval _ _ c).mapIso i).isIso_inv)⟩

theorem IsRounded.exists_span {M : (L.stage R n).Mod} {Q} {K : ℕ} (q : L.IsRounded z n M m η Q) (l : L.Late z n) (nef : h ∈ (𝐀).nef) (le : L.pol n - h ∈ (𝐀).nef)
    (same : ∀ i, 4 ^ n / 4 ≤ f.lines.breadth i h) (far : K ≤ 2 * z.N) : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q),
    (∀ c ∈ (𝐀).nef, K • h - c ∈ (𝐀).nef → IsIso (u.app c)) ∧ ∀ j ∈ Icc 1 K, isoError (v.app (j • h)) + irreg Q (j • h) ≤ z.L * η := by
  obtain ⟨Z, u, v, k⟩ := q.near
  replace k c (a : c ∈ (𝐀).nef) (b : K • h - c ∈ (𝐀).nef) := k c a (nef_trans (nef_sub (L.ample_pol n).nef far) (nef_trans (smul_sub K (L.pol n) h ▸ nsmul_mem le K) b))
  refine ⟨Z, u, v, (k · · · |>.1), fun j m => (k _ (nsmul_mem nef j) (nef_sub nef (mem_Icc.1 m).2)).2 ⟨fun i => ?_, ?_⟩⟩
  · have top := ((l.isRow (mem_window (l := L.stage R n) (Icc_subset_Icc_right far m))).breadth i).2
    have less : 0 ≤ f.lines.breadth i (L.pol n - h) := f.lines.width i le
    rw [map_nsmul] at top ⊢; rw [map_sub, sub_nonneg] at less
    exact ⟨(same i).trans (le_self_nsmul (f.lines.width i nef) (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 m).1)), (nsmul_le_nsmul_right less j).trans top⟩
  have dom : Dom (X.self.all.rich H) (L.fits.mid (L.pol n)) (L.fits.mid h) := .of_nef (f.convex nef) (f.convex le)
  exact (((L.mid_pol n ▸ dom).smul j.cast_nonneg).of_le L.nef_mid (Nat.cast_le.2 ((mem_Icc.1 m).2.trans far))).congr rfl (by rw [map_nsmul, Nat.cast_smul_eq_nsmul])

set_option maxHeartbeats 600000 in
theorem IsWide.exists_row (q : L.IsWide z n' Q m η) (old : L.IsOld) (l : L.Late z n) (near : IsNear W Q ((21 * (z.M : ℕ) : ℝ) • L.wide n') η (Y.wide.rich H'))
    (dom : Dom 𝐀 (L.wide n') g) (size : ∀ ⦃a⦄, a ∈ L.rows z n' 21 → len (W.obj a) ≤ m)
    (thick : ∀ {g : Deg H'} {ε : ℝ}, 0 ≤ g.1 → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a ∈ L.rows z n' 21, ∀ b, b - a = θ • g → isoError (by' W a b 1) ≤ ε)
    (kill : ∀ {a b y}, y ∈ L.kill → b - a = y.g → by' W a b (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0) :
    letI e := z.error n m (3 * 2 ^ (d + 1) * (d + 2) * η)
    ∃ F, L.IsRounded z n ((f.shift Y).free L.fits (z.period n) (rowsAt L.fits W g)) m e F ∧ ∀ ⦃a t σ⦄, IsTestValue (L.stage R n) z.N a t σ →
      |σ ((f.shift Y).free L.fits (z.period n) (rowsAt L.fits (coh 0 Q) g)) - t F| ≤ a * (2 * z.N * (η + z.L * e)) := by
  obtain ⟨Z, u, v, k⟩ : ∃ (Z : _) (u : Z ⟶ rowsAt L.fits W g) (v : Z ⟶ rowsAt L.fits (coh 0 Q) g), ∀ a, Dom (X.self.all.rich H) ((2 * (z.M : ℕ) : ℝ) • L.fits.mid L.h) a →
      isoError (u.app a) ≤ η ∧ isoError (v.app a) ≤ η ∧ irreg Q (L.fits.up a + g) ≤ η :=
    let ⟨Z, u, v, k⟩ := near.parts
    let T := GrMod.twistF _ (Spaces R) g ⋙ GrMod.restrictF _ _ _ (f.wideUp Y L.fits).alg_mem
    ⟨T.obj Z, T.map u, T.map v, fun a d => k _ (mem_rows d dom)⟩
  have w := old.regular (η := 3 * 2 ^ (d + 1) * (d + 2) * η) dom size thick kill fun a p => by
    replace k j (l : j < d + 2) := k (a + j • L.fits.mid L.h) (p.add (.of_abs L.nef_mid (x := j) (y := (z.M : ℕ)) (by have := z.le; unfold reach at this; norm_cast; omega))).congr
    have sum {f : ℕ → ℝ} (l : ∀ j < d + 2, f j ≤ η) : 2 ^ (d + 1) * ∑ j ∈ range (d + 2), f j ≤ 2 ^ (d + 1) * ((d + 2) * η) := by
      grw [sum_le_card_nsmul _ _ η fun j m => l j (mem_range.1 m)]; simp
    let 𝔹 := (L.fits.ample (Y := f.hom.under Y) L.ample).axes
    have : koszulHomologyLength₃ 𝔹 (rowsAt L.fits (coh 0 Q) g) a ≤ 2 ^ (d + 1) * (d + 2) * η := defect_restrict_twist_le (f.wideAxes Y L.fits) Q g fun j l => (k j l).2.2
    linarith only [this, neg_le_of_abs_le ((abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔹) (c := a) u).trans (sum fun j l => (k j l).1)), le_of_abs_le ((abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔹) (c := a) v).trans (sum fun j l => (k j l).2.1))]
  obtain ⟨F, r⟩ := l.exists_rounded w 1
  rw [one_mul, PNat.one_coe, Nat.cast_one, one_pow, div_one, div_one] at r
  refine ⟨F, r, fun a t σ s => ?_⟩
  have free {V} (φ : Z ⟶ V) (b : ∀ a, Dom (X.self.all.rich H) ((2 * (z.M : ℕ) : ℝ) • L.fits.mid L.h) a → isoError (φ.app a) ≤ η) :=
    s.near (η := η) ((f.shift Y).freeMap L.fits (z.period n) φ) fun j m => show isoError (((f.shift Y).freeMap L.fits (z.period n) φ).app (j • L.pol n)) ≤ η by
      have i := l.within_pol m
      refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (isoError_nonneg _) i.share.2).trans (b (L.fits.mid (j • L.pol n))
        ((dom_of_window (mem_window (l := L.stage R n) m)).of_le L.nef_mid (by have := z.le; exact_mod_cast (by omega : z.N ≤ 2 * (z.M : ℕ))))))
      rw [isoError_eq, isoError_eq, Shift.rank_freeMap _ _ _ i, Shift.len_free _ _ i, Shift.len_free _ _ i]; ring
  obtain ⟨_, u', v', k'⟩ := r.near
  have x := s.span (η := z.L * z.error n m (3 * 2 ^ (d + 1) * (d + 2) * η)) (has_iff.2 r.has) u' v' fun j m =>
    have w := mem_window (l := L.stage R n) (N := 2 * z.N) (Icc_subset_Icc_right (by omega) m)
    (k' (j • L.pol n) (nsmul_mem (L.ample_pol n).nef j) w.2).imp_right (· (l.isRow w))
  have y := free u (k · · |>.1); have y' := free v (k · · |>.2.1)
  rw [abs_le] at x y y' ⊢
  constructor <;> linarith only [x.1, x.2, y.1, y.2, y'.1, y'.2]

end Levels
end FormsAsCovers.Summit.Far.Line
