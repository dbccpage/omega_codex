import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WordRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Robustness.Ranks FormsAsCovers.Language Tests.Filtration
open GenericFibreTheory.Rational (Spaces)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Grand.GradedComplexes (Kills)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K N : ℕ}
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} {Q : 𝔸.Mod R} {c h E : G} {η δ : ℝ} {y z : Form 𝒜} {x : B}

variable (Q h E η x) in
structure IsNearlyRegularInRow (c : G) : Prop where
  reg : irreg Q c ≤ η
  ker : kerLen (coh 0 Q) c (c + h) x ≤ η
  grow : len ((coh 0 Q).obj (c + E)) ≤ len ((coh 0 Q).obj c) + η

theorem IsNearlyRegularInRow.flat (s : IsNearlyRegularInRow Q h E η x c) (flat : Tests.Mods.Avoids y Q.obj) (j : ℤ) : IsNearlyRegularInRow Q h E η x (c + j • y.g) := by
  refine (Function.Periodic.zsmul (f := IsNearlyRegularInRow Q h E η x) (c := y.g) (fun a => propext ?_) j c).mpr s
  have same {E F : 𝔸.Mod R} (i : E ≅ F) : irreg E a = irreg F a := congrArg₂ (· - ·) ((isSize_row a).1.iso i) (len_congr ((At 𝔸 R a).mapIso i))
  let j := (GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] 0).mapIso flat.iso ≪≫ (Rate.Fast.rows_tw 0 y.g Q).some
  have iso c : isoError (j.hom.app c) = 0 := isoError_of_isIso ((GrMod.eval _ _ c).mapIso j).hom
  have size c : len ((coh 0 Q).obj c) = len ((coh 0 Q).obj (c + y.g)) := len_congr ((GrMod.eval _ _ c).mapIso j)
  have ker := kerLen_near j.hom a (a + h) x
  rw [iso, iso, add_zero, abs_nonpos_iff, sub_eq_zero] at ker
  change kerLen (coh 0 Q) a (a + h) x = kerLen (coh 0 Q) (a + y.g) (a + h + y.g) x at ker
  have reg := same flat.iso; have far := size (a + E)
  rw [Frame.irreg_tw] at reg; rw [add_right_comm] at ker far
  constructor <;> rintro ⟨u, v, w⟩ <;> constructor <;> linarith only [u, v, w, ker, reg, far, size a]

attribute [local instance] Abelian.hasFiniteBiproducts

open Robustness.Hodge (Idx coef_mem) in
theorem flaw_le_of_scaled_axes (𝔹 𝔇 : Axes 𝒜 r) {M'} (deg : 𝔇.h = 𝔹.h + z.g) (mul : ∀ i, 𝔇.x i = z.x * 𝔹.x i) (π : ∀ t : ℕ, M' ⟶ M.twist (t • z.g))
    (comm : ∀ t a, (π t).app a ≫ M.act _ (a + (t + 1) • z.g) z.x = (π (t + 1)).app a) {j : ℕ} (l : ∀ p ≤ r + 2, isoError ((π (j + p)).app (c + p • 𝔹.h)) ≤ η) :
    koszulHomologyLength₃ 𝔇 M (c + j • z.g) ≤ koszulHomologyLength₃ 𝔹 M' c + (r + 2) * (3 * (2 ^ (r + 1) * η)) := by
  have η0 := (isoError_nonneg _).trans (l 0 (by simp))
  have card p : (Fintype.card (Idx r p) : ℝ) ≤ 2 ^ (r + 1) := mod_cast (Fintype.card_subtype_le _).trans (by simp)
  have coef U T : (Koszul.coef 𝔇.cen U T).1 = z.x * (Koszul.coef 𝔹.cen U T).1 := by
    simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, mul_sum]; exact sum_congr rfl fun i _ => by
      split; exacts [(congrArg (Koszul.sign i U • ·) (mul i)).trans (mul_smul_comm (Koszul.sign i U) z.x (𝔹.x i)).symm, (mul_zero _).symm]
  have key (p : ℤ) (q : ℕ) (e : p + 1 = q) (le : q ≤ r + 2) {a b a' b'} (u : a + 𝔹.h = b) (v : b = c + q • 𝔹.h) (u' : a' + 𝔇.h = b') (v' : b' = b + (j + q) • z.g) :
      deltaRank 𝔹 M' p q a b ≤ deltaRank 𝔇 M p q a' b' + 2 ^ (r + 1) * η := by
    replace l := v ▸ l q le
    subst v'
    have lift (T : Idx r p) : ∃ σ : M'.obj a ⟶ M.obj a', ∀ U, M'.act a b (Koszul.coef 𝔹.cen U T.1).1 ≫ (π (j + q)).app b = σ ≫ M.act a' _ (Koszul.coef 𝔇.cen U T.1).1 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 (by have := T.2; omega : 0 < q)
      obtain rfl : a' = a + (j + q) • z.g := by rw [eq_sub_of_add_eq u', ← u, deg]; module
      refine ⟨(π (j + q)).app a, fun U => (_ ≫= (comm (j + q) b).symm).trans (((reassoc_of% (π (j + q)).comm a b (Koszul.coef 𝔹.cen U T.1).1) _).trans (_ ≫= ?_))⟩
      rw [coef]; exact M.act_comp (by rw [add_sub_add_right_eq_sub, ← u, add_sub_cancel_left]; exact coef_mem ..) ..
    choose σ eq using lift
    have := rank_sylvester (biproduct.matrix fun (T : Idx r p) (U : Idx r q) => M'.act a b (Koszul.coef 𝔹.cen U.1 T.1).1) (biproduct.map fun _ => (π (j + q)).app b)
    simp only [biproduct.matrix_map, eq] at this
    grw [← biproduct.map_matrix σ, rank_comp_le_right, rank_diagonal, len_biproduct, sum_const, card_univ, nsmul_eq_mul] at this
    grw [← card q, ← l, isoError_eq]; unfold deltaRank matRank
    linear_combination this + (Fintype.card (Idx r q) : ℝ) * rank_le_tgt ((π (j + q)).app b)
  rw [flaw_eq_sum_ranks, flaw_eq_sum_ranks, ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (3 * (2 ^ (r + 1) * η)) fun p m => ?_).trans (by simp)
  rw [mem_range] at m
  rw [show c + j • z.g + p • 𝔇.h = c + p • 𝔹.h + (j + p) • z.g by rw [deg]; module]
  have size : len (M.obj (c + p • 𝔹.h + (j + p) • z.g)) ≤ len (M'.obj (c + p • 𝔹.h)) + η := by
    linarith! only [l p m.le, isoError_eq ((π (j + p)).app (c + p • 𝔹.h)), rank_le_src ((π (j + p)).app (c + p • 𝔹.h))]
  have u := key p (p + 1) rfl m (a := c + p • 𝔹.h) (a' := c + p • 𝔹.h + (j + p) • z.g) rfl (by module) rfl (by rw [deg]; module)
  push_cast at u
  linear_combination u + key _ p (sub_add_cancel ..) m.le (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl + (Fintype.card (Idx r p) : ℝ) * size + η * card p

irreducible_def wallCostConstant (r : ℕ) : ℕ := regularDefectConstantCost r * (10 * 2 ^ (r + 1) * (r + 2))

variable [NeZero r] {𝒰 : Set (Lift.Chart A)}

theorem inside_of (ℭ : Axes 𝒜 r) {k} (p : coh 0 Q ⟶ M) (i : M ⟶ (coh 0 Q).twist z.g) (epi : ∀ a, Epi (p.app a)) (mono : ∀ a, Mono (i.app a))
    (fac : ∀ a, p.app a ≫ i.app a = (coh 0 Q).act a (a + z.g) z.x) (round : ∀ e : Multiplicative (Multiset {f : Frac A // f.1 ∈ 𝒰}) →* End M, ∃ F, Inherits A k e F ∧ HasSpan A M ℭ K N F)
    (nef : h ∈ A.nef ∧ ℭ.h - h ∈ A.nef) (inv : Lift.Inv 𝒰 Q) (far : r + 2 ≤ K ∧ (numbers r).b ∈ Icc 1 K) (small : ∀ c ∈ 𝒰, Dom A h c.u.g ∧ Dom A k c.u.g)
    (near : ∀ n ∈ Icc 1 K, isoError (p.app (n • h)) ≤ η) (l : ∀ n ≤ K, ∀ j ≤ N, 0 < n + j → koszulHomologyLength₃ ℭ M (n • h + j • ℭ.h) ≤ δ) :
    ∃ F, Lift.Inv 𝒰 F ∧ (∀ w, Dom A k w.g → Kills (z * w) (𝟙 Q.obj) → Kills w (𝟙 F.obj)) ∧ Shadows 𝒰 h K (η + N * δ) (coh 0 Q) F := by
  have unit c (m : c ∈ 𝒰) a : IsIso (M.act a (a + c.u.g) c.u.x) := by
    have iso a b (e : a + c.u.g = b) : IsIso ((coh 0 Q).act a b c.u.x) :=
      e ▸ isoError_eq_zero_iff.1 (((isoError_le_lossAt ..).trans (isIso_sec.1 (inv c m) a)).antisymm (isoError_nonneg _))
    have := iso a _ rfl
    have : IsIso (((coh 0 Q).twist z.g).act a (a + c.u.g) c.u.x) := iso _ _ (add_right_comm ..)
    have := epi_of_epi_fac (p.comm a (a + c.u.g) c.u.x).symm; have := mono_of_mono_fac (i.comm a (a + c.u.g) c.u.x)
    exact isIso_of_mono_of_epi _
  choose e frac using fun f : {f : Frac A // f.1 ∈ 𝒰} => exists_fraction (f.1.1.deg f.1.2) (unit _ f.2)
  obtain ⟨F, keeps, span⟩ := round ((Submonoid.subtype _).comp ⟨⟨fun s => (s.toAdd.map e).prod, rfl⟩, by simp⟩)
  have f := span.shadows nef.1 nef.2 far (small · · |>.1) l
  refine ⟨F, fun c m => keeps.unit c (small c m).2 fun j => ⟨.ofAdd {⟨⟨c, j⟩, m⟩}, by simpa using frac ⟨⟨c, j⟩, m⟩⟩, fun w d k => keeps.kill d fun a b => ?_,
    fun n m => (f.irreg n m).trans (le_add_of_nonneg_left ((isoError_nonneg _).trans (near n m))), fun n m => ?_, fun x n m => ?_,
    fun c => add_assoc _ η _ ▸ f.carries (c.map p (near _ (by grind)) (near _ far.2))⟩
  · obtain rfl | n := eq_or_ne (w.g + a) b
    · refine zero_of_epi_comp (p.app a) (zero_of_comp_mono (i.app _) ?_)
      rw [← p.comm, Category.assoc, fac, (coh 0 Q).act_comp (by simpa using w.mem)]; exact act_of_kills k ..
    exact M.act_of_ne w.mem n
  · refine (abs_sub_le ..).trans (add_le_add (le_trans ?_ (near n m)) (f.len n m))
    rw [isoError_eq, abs_le]; constructor <;> linarith [rank_le_src (p.app (n • h)), rank_le_tgt (p.app (n • h))]
  linarith [f.ker x n m, neg_le_of_abs_le (kerLen_near p (n • h) ((n + 1) • h) x), near n (by grind), near (n + 1) (by grind)]

section
variable {P A : Type} [Ring A] {S : Tests.Space P} {F : Tests.Filtration S r A} [F.IsWhole] {H : S.Convex} {Q : (F.axes H).Mod R} {M : GrMod (F.deg H) (Spaces R)} {h E Δ : S.under H}

theorem eqn_eqn (M : GrMod (F.deg H) (Spaces R)) {a b c : S.under H} (u v : S.under H) {w} (p : 0 ≤ u.1) (q : 0 ≤ v.1) (e : b - a = u) (sum : v + u = w) :
    M.act a b (F.of u 1) ≫ M.act b c (F.of v 1) = M.act a c (F.of w 1) := by
  rw [M.act_comp (e ▸ of_mem ..), ← of_mul (F.one q) (F.one p) sum, one_mul]

variable (F) in
abbrev equation (E : S.under H) : Form (F.deg H) := .of (F.cen E 1) (of_mem E _)

def wallRows (r N : ℕ) : ℕ := N + Robustness.Hodge.steps r + (r + 2)

theorem wall_of (𝔹 ℭ) [Same (F.axes H) 𝔹] [Same (F.axes H) ℭ] {k y} {𝒰 : Set (Lift.Chart (F.rich H))}
    (round : ∀ (M : GrMod (F.deg H) (Spaces R)) (e : Multiplicative (Multiset {f : Frac _ // f.1 ∈ 𝒰}) →* End M), ∃ T, Inherits (F.rich H) k e T ∧ HasSpan (F.rich H) M ℭ K N T)
    (am : IsAmple (F.rich H) ℭ.h) (nef : h ∈ (F.rich H).nef ∧ ℭ.h - h ∈ (F.rich H).nef) (deg : 𝔹.h = h + y.g) (eq : ℭ.h = 𝔹.h + Δ) (pos : 0 ≤ Δ.1)
    (le : (wallRows r N • Δ).1 ≤ E ∧ (E + E).1 ≤ h) (flat : Tests.Mods.Avoids y Q.obj) (inv : Lift.Inv 𝒰 Q) (far : r + 2 ≤ K ∧ (numbers r).b ∈ Icc 1 K)
    (small : ∀ c ∈ 𝒰, Dom (F.rich H) h c.u.g ∧ Dom (F.rich H) k c.u.g) (l : ∀ n ∈ Icc 1 (K + wallRows r N), IsNearlyRegularInRow Q h E η (F.of h 1) (n • h)) :
    ∃ T, Lift.Inv 𝒰 T ∧ (∀ w, Dom (F.rich H) k w.g → Kills (equation F E * w) (𝟙 Q.obj) → Kills w (𝟙 T.obj)) ∧ Shadows 𝒰 h K (η + N * (wallCostConstant r * η)) (coh 0 Q) T := by
  let φ := (toTwistF _ _ (F.cen E 1) E).app (coh 0 Q)
  obtain ⟨M, p, i, epi, mono, fac⟩ : ∃ (M : _) (p : coh 0 Q ⟶ M) (i : M ⟶ (coh 0 Q).twist E), (∀ a, Epi (p.app a)) ∧ (∀ a, Mono (i.app a)) ∧
      ∀ a, p.app a ≫ i.app a = (coh 0 Q).act a (a + E) (F.of E 1) :=
    ⟨_, factorThruImage φ, image.ι φ, fun a => (GrMod.eval _ _ a).map_epi _, fun a => (GrMod.eval _ _ a).map_mono _, GrMod.congr_app (image.fac φ)⟩
  have many (t : ℕ) : 0 ≤ (t • Δ).1 := nsmul_nonneg pos t
  have E0 := (many _).trans le.1
  have inj {c b g} (s : IsNearlyRegularInRow Q h E η (F.of h 1) c) (e : b - c = g) (m : g.1 ∈ Set.Icc 0 (E + E).1) : len ((coh 0 Q).obj c) ≤ rank ((coh 0 Q).act c b (F.of g 1)) + η := by
    have := s.ker
    rw [kerLen, ← eqn_eqn _ g (h - g) m.1 (sub_nonneg.2 (m.2.trans le.2)) e (sub_add_cancel ..), sub_le_iff_le_add'] at this
    exact this.trans (add_le_add_left (rank_comp_le_left ..) _)
  refine inside_of (z := equation F E) ℭ p i epi mono fac (round M) nef inv far small (fun n m => ?_) fun n a j b z => ?_
  · have := inj (b := n • h + E) (l n (Icc_subset_Icc_right le_self_add m)) (add_sub_cancel_left ..) ⟨E0, le_add_of_nonneg_left E0⟩
    rw [← fac, rank_comp_mono] at this
    linarith only [this, isoError_eq (p.app (n • h)), rank_of_epi (p.app (n • h))]
  let π (t : ℕ) : coh 0 Q ⟶ M.twist (t • Δ) := p ≫ (toTwistF _ _ (F.cen (t • Δ) 1) (t • Δ)).app M
  obtain ⟨𝔇, same, mul⟩ : ∃ 𝔇 : Axes (F.deg H) r, 𝔇.h = ℭ.h ∧ ∀ i, 𝔇.x i = (equation F Δ).x * 𝔹.x i := ⟨am.axesOf _
    (fun i => by rw [eq, add_comm]; exact SetLike.mul_mem_graded (equation F Δ).mem (𝔹.mem i)) fun i y => ((equation F Δ).central y).mul_left (𝔹.central i y), rfl, fun _ => rfl⟩
  refine (flaw_le_regularDefectConstant_mul (𝔸 := F.axes H) (η := 10 * 2 ^ (r + 1) * (r + 2) * η) am.nef same fun t top => ?_).trans_eq (by rw [wallCostConstant_def]; push_cast; ring)
  have slack q (m : q ≤ r + 2) : IsNearlyRegularInRow Q h E η (F.of h 1) (n • h + (j + t) • 𝔹.h + q • 𝔹.h) := by
    convert (l (n + j + t + q) (by rw [mem_Icc, wallRows]; omega)).flat flat (j + t + q) using 1
    rw [deg]; module
  rw [show n • h + j • ℭ.h + t • 𝔇.h = n • h + (j + t) • 𝔹.h + (j + t) • Δ by rw [same, eq]; module]
  refine (flaw_le_of_scaled_axes (z := equation F Δ) (η := 3 * η) 𝔹 𝔇 (same.trans eq) mul π (fun t a => (Category.assoc ..).trans
    (_ ≫= eqn_eqn M (t • Δ) Δ (many _) pos (add_sub_cancel_left ..) (succ_nsmul' ..).symm)) fun q m => ?_).trans <| by
      grw [defect_coh_le_sum_irreg, sum_le_card_nsmul _ _ η fun q m => (slack q (mem_range.1 m).le).reg]; exact le_of_eq (by simp; ring)
  replace top : j + t + q ≤ wallRows r N := by rw [wallRows]; omega
  replace m := slack q m
  generalize n • h + (j + t) • 𝔹.h + q • 𝔹.h = c, j + t + q = u at m top
  have less : (u • Δ).1 ≤ E := (nsmul_le_nsmul_left pos (by omega)).trans le.1
  have x := inj (b := c + u • Δ + E) (g := E + u • Δ) m (by abel) ⟨add_nonneg E0 (many u), add_le_add le_rfl less⟩
  rw [← eqn_eqn _ (u • Δ) E (many u) E0 (add_sub_cancel_left c _) rfl, ← fac, ← Category.assoc, rank_comp_mono, p.comm] at x
  have y := (rank_eq_len _ _ (fac (c + u • Δ))).ge
  grw [← eqn_eqn (coh 0 Q) (b := c + E) (E - u • Δ) (u • Δ) (sub_nonneg.2 less) (many u) (add_sub_add_left_eq_sub ..) (add_sub_cancel ..), rank_comp_le_left, rank_le_tgt, m.grow] at y
  change isoError (p.app c ≫ M.act c (c + u • Δ) (F.of (u • Δ) 1)) ≤ _
  rw [isoError_eq]; linarith only [x, y]

end

theorem exists_inside (d K : ℕ) [NeZero d] (far : d + 2 ≤ K ∧ (numbers d).b ∈ Icc 1 K) : ∀ᶠ N : ℕ in atTop, ∀ {P R : Type} [Grand.Limit.Divisors P] [Ring R] [Algebra ℚ R]
    [BigLength R] {X : Summit.Model P d} {Y : X.Over} {H} {Q : (Y.all.axes H).Mod R} {𝒰 : Set (Lift.Chart (Y.all.rich H))} {y : Form (Y.all.deg H)} {h E Δ g : Deg H} {η},
    IsAmple (Y.all.rich H) h → y.g ∈ (Y.all.rich H).nef → g ∈ (Y.all.rich H).nef → g = y.g + Δ → 0 ≤ Δ.1 → (wallRows d N • Δ).1 ≤ E ∧ (E + E).1 ≤ h →
    Tests.Mods.Avoids y Q.obj → Lift.Inv 𝒰 Q → (∀ c ∈ 𝒰, Dom (Y.all.rich H) h c.u.g ∧ Dom (Y.all.rich H) ((N : ℝ)⁻¹ • (h + g)) c.u.g) →
    (∀ n ∈ Icc 1 (K + wallRows d N), IsNearlyRegularInRow Q h E η (Y.all.of h 1) (n • h)) →
    ∃ F, Lift.Inv 𝒰 F ∧ (∀ w, Dom (Y.all.rich H) ((N : ℝ)⁻¹ • (h + g)) w.g → Kills (equation Y.all E * w) (𝟙 Q.obj) → Kills w (𝟙 F.obj)) ∧
      Shadows 𝒰 h K (η + N * (wallCostConstant d * η)) (coh 0 Q) F := by
  refine (exists_inherits d K).mono fun N round => ?_
  intro P R _ _ _ _ X Y H Q 𝒰 y h E Δ g η am nef cv eq pos le flat inv small l
  obtain ⟨𝔹, _, a⟩ : ∃ 𝔹, Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = h + y.g := ⟨(am.add nef).axes, inferInstance, rfl⟩
  obtain ⟨ℭ, _, e⟩ : ∃ ℭ, Same (Y.all.axes H) ℭ ∧ ℭ.h = h + g := ⟨(am.add cv).axes, inferInstance, rfl⟩
  exact wall_of 𝔹 ℭ (fun _ _ => e ▸ round ℭ _ (e ▸ am.add cv)) (e ▸ am.add cv) ⟨am.nef, by rwa [e, add_sub_cancel_left]⟩ a (by rw [e, a, eq, add_assoc]) pos le flat inv far small l

end FormsAsCovers.Summit.Far.Line
