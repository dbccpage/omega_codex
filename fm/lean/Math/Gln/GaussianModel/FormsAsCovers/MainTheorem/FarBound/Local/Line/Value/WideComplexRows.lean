import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.RowDerivative
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Restriction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Product (back)
open Grand (AxesMap)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n n' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {Y : X'.Over} {Q : (Y.wide.axes H').Mod R} {m η : ℝ} {g : Deg H'}

section
variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' 𝔹 : Axes 𝒜' r'}

theorem pair_rank {x y : Form 𝒜} (no : 𝔸.NoZero {x.x, y.x}) (E : 𝔸.Mod R) (deg : y.g = x.g) {a O} (φ : (coh 0 E).obj (a + x.g + x.g) ⟶ O) :
    rank φ ≤ rank ((coh 0 E).act (a + x.g) _ x.x ≫ φ) + rank ((coh 0 E).act (a + x.g) _ y.x ≫ φ) + irreg E a := by
  have kill {U V W : Spaces R} (s : U ⟶ V) (φ : V ⟶ W) : ∃ (O : _) (π : W ⟶ O), s ≫ φ ≫ π = 0 ∧ rank φ ≤ rank (s ≫ φ) + rank (φ ≫ π) :=
    ⟨_, cokernel.π (s ≫ φ), by rw [← Category.assoc, cokernel.condition], by linarith [len_cokernel (s ≫ φ), rank_sylvester φ (cokernel.π (s ≫ φ)), rank_of_epi (cokernel.π (s ≫ φ))]⟩
  obtain ⟨_, π, u, p⟩ := kill ((coh 0 E).act (a + x.g) _ x.x) φ
  obtain ⟨_, ρ, v, q⟩ := kill ((coh 0 E).act (a + x.g) _ y.x) (φ ≫ π)
  grw [← Category.assoc, rank_comp_le_left (_ ≫ φ) π, pair_coker no E deg ((φ ≫ π) ≫ ρ) (by rw [Category.assoc, reassoc_of% u, zero_comp]) v] at q
  linarith

theorem defect_restrict_twist_le (φ : AxesMap 𝔸' 𝔸) [Same 𝔸' 𝔹] (E : 𝔸.Mod R) (g) {a} (h : ∀ j < r' + 2, irreg E (φ.deg (a + j • 𝔹.h) + g) ≤ η) :
    koszulHomologyLength₃ 𝔹 (((coh 0 E).twist g).restrict φ.deg φ.ring φ.mem) a ≤ 2 ^ (r' + 1) * (r' + 2) * η := by
  obtain ⟨e⟩ : Nonempty (coh 0 ((Shear.tw _ _ g).obj E) ≅ (coh 0 E).twist g) := Rate.Fast.rows_tw 0 g E
  refine (koszulHomologyLength_eq_of_iso ((coh_direct φ 0 _).some ≪≫ (GrMod.restrictF _ φ.deg φ.ring φ.mem).mapIso e)).symm.trans_le (defect_coh_le_of_irreg_le fun j l => ?_)
  rw [irreg, row_direct, len_direct]; exact Frame.irreg_tw.trans_le (h j l)

end

section
variable {P P' A₁ A₂ B₁ B₂ : Type} [Ring A₁] [Ring A₂] [Ring B₁] [Ring B₂] {S : Tests.Space P} {S' : Tests.Space P'} {F₁ : Tests.Filtration S d A₁} {F₂ : Tests.Filtration S d A₂}
  {G₁ : Tests.Filtration S' d' B₁} {G₂ : Tests.Filtration S' d' B₂} [F₁.IsWhole] [F₂.IsWhole] [G₁.IsWhole] {H : S.Convex} {H' : S'.Convex}

abbrev axesOfSquare (φ : F₂.Map G₂ H H') (cen : ∀ x : Subring.center A₂, φ.ring x ∈ Subring.center B₂) {u : G₁.Map G₂ H' H'} {v : F₁.Map G₁ H H'} (p : u.IsProper)
    (q : v.IsProper) (w : F₁.Map F₂ H H) (same : w.deg (S.polar H) = S.polar H) (deg : u.deg (v.deg (S.polar H)) = φ.deg (S.polar H))
    (ring : ∀ s, u.ring (v.ring s) = φ.ring (w.ring s)) : AxesMap (F₂.axes H) (G₂.axes H') :=
  haveI central i y : Commute (φ.alg ((F₂.axes H).x i)) y := by
    obtain ⟨x, -, m, e⟩ := (F₂.exists_params (g' := S.polar H) H.2).choose_spec.2.1
    rw [show (F₂.axes H).x i = _ from e i, φ.alg_of (m i)]
    exact (Subring.mem_center_iff.1 (G₂.cen _ ⟨_, cen _⟩).2 y).symm
  ⟨φ.deg, φ.alg, φ.alg_mem, central, fun j => by
    have eq i : u.alg (v.alg ((F₁.axes H).x i)) = φ.alg (w.alg ((F₁.axes H).x i)) ∧ ∀ y, Commute (u.alg (v.alg ((F₁.axes H).x i))) y := by
      obtain ⟨x, -, m, e⟩ := (F₁.exists_params (g' := S.polar H) H.2).choose_spec.2.1
      rw [show (F₁.axes H).x i = _ from e i, v.alg_of (m i), w.alg_of (m i)]
      exact ⟨by rw [u.alg_of (v.mem (m i)), φ.alg_of (w.mem (m i)), same, deg, ring], p.commute (x := ⟨_, q.central _⟩) (v.mem (m i))⟩
    refine Summit.Model.pow_mem_trans p.commute_x ((G₂.axes H').central j) (p.axes.noZero j) fun j =>
      Summit.Model.pow_mem_trans (fun i => (eq i).2) (p.commute_x j) ((q.axes.noZero j).imp fun _ m => ?_) fun i =>
        ((F₂.rich H).irrelevant 1 one_pos (w.alg ((F₁.axes H).x i)) (by rw [one_smul]; exact same.subst (motive := (_ ∈ F₂.deg H ·)) (w.alg_mem _ _ ((F₁.axes H).mem i)))).imp fun _ m => ?_
    · simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem u.alg m
    simpa only [map_pow, Ideal.map_span, ← Set.range_comp, (eq i).1] using! Ideal.mem_map_of_mem φ.alg m⟩

theorem thickOn_res {φ mem} {E : (F₁.axes H).Mod R} {Q : (F₂.axes H).Mod R} {γ : S.under H} (pos : 0 ≤ γ.1)
    (rows : ∀ j, Nonempty (coh j E ≅ (⟨.id _, φ, mem⟩ : F₁.Map F₂ H H).res (coh j Q))) (t : FormsAsCovers.Near.ThickOn (F₂.cox H) γ Q) : FormsAsCovers.Near.ThickOn (F₁.cox H) γ E :=
  (thickOn_iff pos).2 <| ((thickOn_iff pos).1 t).congr' <| eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => by
    have q : 0 ≤ (θ • γ).1 := smul_nonneg z.le pos
    dsimp only; rw [thin_equations q, thin_equations q]
    generalize θ • γ = g at q
    suffices ∀ a j, isoError ((coh j Q).act a (a + g) (F₂.of g 1)) = isoError ((coh j E).act a (a + g) (F₁.of g 1)) from sum_congr rfl fun _ _ => tsum_congr (this _)
    intro a j
    obtain ⟨e⟩ := rows j
    let i a := (GrMod.eval _ _ a).mapIso e
    have := (⟨.id _, φ, mem⟩ : F₁.Map F₂ H H).res_act (a := a) (b := a + g) (coh j Q) (F₁.one (by rwa [add_sub_cancel_left]))
    simp only [AddMonoidHom.id_apply, add_sub_cancel_left, map_one] at this
    rw [isoError_eq_sub, isoError_eq_sub, ← this]
    exact congr($(len_congr (i a)) + $(len_congr (i (a + g))) - 2 * $(rank_congr (i a) (i (a + g)) (e.hom.comm a (a + g) (F₁.of g 1)).symm)).symm

end

theorem straight_coh {U : Deg H'} {Δ : Set (Deg H')} {x : ℚ → Subring.center Y.flat.Fn} (pos : 0 ≤ η) (h : ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ c, c = b + (b - a) → irreg Q c ≤ η)
    (no : ∀ t > (0 : ℚ), (Y.wide.axes H').NoZero {Y.wide.of ((t : ℝ) • U) 1, Y.wide.of ((t : ℝ) • U) (x t)}) : Straight (coh 0 Q) U (4 * η) Δ (x ·) := by
  let y (g : Deg H') (s) : Form (Y.wide.deg H') := .of (Y.wide.cen g s) (of_mem g _)
  have le : η ≤ 4 * η := by linarith
  refine ⟨pos.trans le, fun {a b t _} φ p u v e i j => ?_, fun {a b t _} φ p u v e => ?_, fun {a b c t} p u v w e e' => ?_⟩ <;> specialize no t p <;>
    generalize (t : ℝ) • U = g at * <;> obtain rfl := eq_add_of_sub_eq' e
  · rw [by', e] at i j
    exact (pair_ker (x := y g 1) (y := y g (x t)) no Q rfl φ i j).trans ((h _ u _ v _ (congrArg _ e.symm)).trans le)
  · obtain ⟨a, rfl⟩ : ∃ c, c + g = a := ⟨_, sub_add_cancel ..⟩
    rw [by', by', e]
    exact (pair_rank (x := y g 1) (y := y g (x t)) no Q rfl φ).trans (add_le_add_right ((h _ v _ u _ (by abel)).trans le) _)
  obtain rfl := eq_add_of_sub_eq' e'
  have k c (m : c ∈ Δ) := abs_le.1 ((Frame.abs_chi_le Q c).trans (h c m c m c (by simp)))
  have : Q.obj.chi (a + g + g) - Q.obj.chi (a + g) = Q.obj.chi (a + g) - Q.obj.chi a := chi_pair (x := y g 1) (y := y g (x t)) no Q a
  linarith only [this, k _ u, k _ v, k _ w]

section
variable (f Y)

theorem Product.byTerms_unit (w) : byTerms Y (X'.self.fn (f.unit w)) ∈ Y.wideSec (∑ i, (w i : ℝ) • f.υ i) :=
  Set.mem_of_eq_of_mem (byTerms_mk₂ Y fun _ => f.x w) (Summit.Model.Over.fn_mem_wideSec (f.fixed_mem Y.flat w))

open GaussianFoundations.Laurent in
theorem Product.byTerms_central (w) : byTerms Y (X'.self.fn (f.unit w)) ∈ Subring.center Y.flat.Fn :=
  let φ : X'.F →ₒ Y.flat.Fn := (byTerms Y).comp ((GaussianFoundations.Laurent.UltraPower.diag _).comp (GaussianFoundations.Laurent.UltraPower.diag _))
  Subring.mem_center_iff.2 fun _ => (GaussianFoundations.Laurent.Apart.commute (.of_fixed fun g => (map_smul φ g (f.x w)).symm.trans (congrArg φ (f.fixed g w)))).symm

theorem Product.straight (k : f.lines.Fits H H') (i) {Δ : Set (Deg H')} (pos : 0 ≤ η) (h : ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ c, c = b + (b - a) → irreg Q c ≤ η) :
    Straight (coh 0 Q) (k.tip (i, true)) (4 * η) Δ fun t => byTerms Y (X'.self.fn (f.unit (Pi.single i t))) := by
  have mem (c : ℚ) : byTerms Y (X'.self.fn (f.unit (Pi.single i c))) ∈ Y.wideSec ((c : ℝ) • f.υ i) := by
    simpa only [Fintype.sum_eq_single i fun j n => show (((Pi.single i c : ι → ℚ) j : ℚ) : ℝ) • f.υ j = 0 by simp [n], Pi.single_eq_same] using f.byTerms_unit Y (Pi.single i c)
  refine straight_coh (x := fun t => ⟨_, f.byTerms_central Y (Pi.single i t)⟩) pos h fun t p => noZero_unit (k.smul_tip_inf_eq_zero i p.le)
    (Summit.Model.Over.wideSec_mono (smul_le_smul_of_nonneg_left le_sup_left (Rat.cast_nonneg.2 p.le)) (mem t))
    (Summit.Model.Over.wideSec_mono (le_of_eq ((congrArg _ (k.tip_true_sub_tip_false i).symm).trans (by push_cast; module))) (mem (-t))) ?_
  rw [← map_mul, ← map_mul, Pi.single_neg, show f.unit _ * f.unit _ = 1 from (f.lines.unit_neg _).1, map_one, map_one]

abbrev Product.wideUp (k : f.lines.Fits H H') : (f.hom.under Y).wide.Map Y.wide H H' := ⟨k.up.toAddMonoidHom, .id _, wide_mem f.hom⟩

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety in
abbrev Product.wideAxes (k : f.lines.Fits H H') : AxesMap ((f.hom.under Y).wide.axes H) (Y.wide.axes H') :=
  axesOfSquare (f.wideUp Y k) (fun x => x.2) (Y.isProper_constantSectionMap H') ((f.hom.same Y).isProper k.fst) ((f.hom.under Y).constantSectionMap H) rfl rfl fun s => congrArg Y.steady <| by
    obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s; exact funext fun _ => GaussianFoundations.Laurent.UltraPower.map_mk ..

end

def IsModulus (ω : ℝ → ℝ) : Prop := (∀ x, 0 ≤ ω x) ∧ Tendsto ω (𝓝 0) (𝓝 0)

abbrev Sizes.windows {k} (z : Sizes d d' k) : Windows (k * (d' + 1)) := ⟨z.N + z.L - 1, z.M, by have := z.le; have := z.many; omega⟩

namespace Levels
variable (L : Levels f.lines H H') (z : Sizes d d' (Fintype.card ι))

def IsOld : Prop := ∀ y ∈ L.kill, (∀ J, y.g.1 ≤ f.part J y.g) ∧ X'.self.fn (X'.self.all.value y.x) ∈ Set.range f.pull

def wide (n : ℕ) : Deg H' := L.pol n + L.fits.up (L.fits.mid (L.pol n))

def rows (n : ℕ) (c : ℝ) : Set (Deg H') := {a | Dom (X'.self.all.rich H') ((c * (z.M : ℕ)) • L.wide n) a}

structure IsWide (n : ℕ) (Q : (Y.wide.axes H').Mod R) (m η : ℝ) : Prop where
  len_le {a : Deg H'} : a ∈ L.rows z n 21 → len ((coh 0 Q).obj a) ≤ m
  irreg_le {a : Deg H'} : a ∈ L.rows z n 63 → irreg Q a ≤ η
  thick : FormsAsCovers.Near.ThickOn (Y.wide.cox H') L.h Q
  kill : ∀ y ∈ L.kill, ∃ x : Form (Y.wide.deg H'), x.g = y.g ∧ x.x = Y.wide.of y.g (byTerms Y (X'.self.fn (X'.self.all.value y.x))) ∧ Grand.GradedComplexes.Kills x (𝟙 Q.obj)

theorem nef_up (n) : L.fits.up (L.fits.mid (L.pol n)) ∈ (X'.self.all.rich H').nef := f.hom.isPull.convex (f.convex (L.ample_pol n).nef)

theorem nef_wide (n) : L.wide n ∈ (X'.self.all.rich H').nef := add_mem (L.ample_pol n).nef (L.nef_up n)

variable {L z}

theorem rows_mono {c c' : ℝ} (l : c ≤ c') : L.rows z n c ⊆ L.rows z n c' := fun _ d => Dom.of_le (L.nef_wide n) d (by gcongr)

theorem mem_rows {a : Deg H} (u : Dom (X.self.all.rich H) ((2 * (z.M : ℕ) : ℝ) • L.fits.mid L.h) a) (v : Dom (X'.self.all.rich H') (L.wide n) g) :
    L.fits.up a + g ∈ L.rows z n 21 := by
  rw [← L.mid_pol n] at u
  have : Dom (X'.self.all.rich H') ((2 * (z.M : ℕ) : ℝ) • L.fits.up (L.fits.mid (L.pol n))) (L.fits.up a) := ⟨f.hom.isPull.convex u.1, f.hom.isPull.convex u.2⟩
  exact Dom.of_le (x := 2 * (z.M : ℕ) + 1) (L.nef_wide n) (((this.add v).add ((Dom.zero (L.ample_pol n).nef).smul (x := 2 * (z.M : ℕ)) (by simp))).congr (by rw [wide]; module))
    (by linarith only [show (1 : ℝ) ≤ (z.M : ℕ) from mod_cast z.M.pos])

abbrev Late.scale (l : L.Late z n) (old : L.IsOld) : Scale f H H' n :=
  ⟨L.fits, L.pol n, L.kill, L.ample_pol n, L.pol_nonneg n, Set.mem_of_eq_of_mem (add_sub_cancel_right ..) L.ample.nef, l.breadth, old⟩

theorem IsOld.ring (old : L.IsOld) {y} (m : y ∈ L.kill) (J) : (f.moving Y J).ring (X'.self.all.value y.x) = byTerms Y (X'.self.fn (X'.self.all.value y.x)) :=
  f.ring_pull Y (Frame.value_central y.central) (old y m).2

theorem IsOld.regular (old : L.IsOld) {W : WideMod Y H' R} (dom : Dom (X'.self.all.rich H') (L.wide n) g) (size : ∀ ⦃a⦄, a ∈ L.rows z n 21 → len (W.obj a) ≤ m)
    (thick : ∀ {g : Deg H'} {ε : ℝ}, 0 ≤ g.1 → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a ∈ L.rows z n 21, ∀ b, b - a = θ • g → isoError (by' W a b 1) ≤ ε)
    (kill : ∀ {a b y}, y ∈ L.kill → b - a = y.g → by' W a b (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0)
    (flaws : ∀ a, Dom (X.self.all.rich H) (((z.M : ℕ) : ℝ) • L.fits.mid L.h) a → koszulHomologyLength₃ (L.fits.ample (Y := f.hom.under Y) L.ample).axes (rowsAt L.fits W g) a ≤ η) :
    L.IsRegular (f.shift Y) z.M (rowsAt L.fits W g) m η := by
  have mem {a} (u : Dom (X.self.all.rich H) (((z.M : ℕ) : ℝ) • L.fits.mid L.h) a) := mem_rows (z := z) (u.of_le L.nef_mid (by simp)) dom
  have act {a b : Deg H} {s} (m : s ∈ (f.hom.under Y).wide.sec ↑(b - a)) : (rowsAt L.fits W g).act a b ((f.hom.under Y).wide.of (b - a) s) =
      by' W (L.fits.up a + g) (L.fits.up b + g) s := ((f.wideUp Y L.fits).res_act (W.twist g) m).trans (by rw [by', add_sub_add_right_eq_sub]; rfl)
  refine ⟨⟨(L.fits.ample L.ample).axes, rfl, flaws⟩, fun u => size (mem u), fun p => ?_, fun y k a c => ?_⟩
  · filter_upwards [thick (g := L.fits.up (L.fits.mid L.h)) (fun x => L.nonneg (f.lines.zero (f.fst x))) p, self_mem_nhdsWithin] with θ l (q : 0 < θ) a u
    have := @act a (a + θ • L.fits.mid L.h) 1
    rw [add_sub_cancel_left] at this
    rw [this ((f.hom.under Y).wide.one (smul_nonneg q.le fun x => L.nonneg (f.lines.zero x)))]
    exact l _ (mem u) _ (by rw [map_add, map_smul]; abel)
  obtain e | e := ne_or_eq (L.fits.mid y.g + a) c
  · exact GrMod.act_of_ne _ (((f.shift Y).toWide L.fits).alg_mem _ _ y.mem) e
  replace e := eq_sub_of_add_eq e
  refine (congrArg _ ((congrArg _ (of_value y.mem).symm).trans ((Map.alg_of _ (value_mem y.mem)).trans (congrArg ((f.hom.under Y).wide.of · _) e)))).trans
    ((act (e ▸ (f.shift Y).mem (value_mem y.mem))).trans ((congrArg _ (old.ring k ∅)).trans (f.byTerms_action_eq_zero_of_le Y (old y k).2 ?_ (kill k (add_sub_cancel_left ..)))))
  rw [add_sub_add_right_eq_sub, ← map_sub, ← e]; exact ((old y k).1 ∅).trans_eq (add_zero _)

namespace IsWide
variable (h : L.IsWide z n Q m η)
include h

theorem nonneg : 0 ≤ m ∧ 0 ≤ η :=
  have d : 0 ∈ L.rows z n 21 := Dom.zero (PointedCone.smul_mem _ (by simp) (L.nef_wide n))
  ⟨(len_nonneg _).trans (h.len_le d), (Frame.irreg_nonneg ..).trans (h.irreg_le (rows_mono (by norm_num) d))⟩

theorem eventually_le {ε : ℝ} (pos : 0 ≤ g.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a ∈ L.rows z n 21, ∀ b, b - a = θ • g → isoError (by' (coh 0 Q) a b 1) ≤ ε := by
  have := (tendsto_thin_equations (h' := L.wide n) .polar L.nonneg pos (L.large g) ((thickOn_iff L.nonneg).1 h.thick)).const_mul (cost d' (21 * (z.M : ℕ)))
  filter_upwards [this.eventually_le_const ((mul_zero _).trans_lt p), self_mem_nhdsWithin] with θ l (q : 0 < θ) a d b e
  rw [thin_equations (g := θ • g) (smul_nonneg q.le pos)] at l
  rw [by', e, eq_add_of_sub_eq' e]
  exact (isoError_le_lossAt ..).trans ((cost_lossAt_le_const_mul_loss (A := Y.wide.rich H') (h := L.wide n) (L.nef_wide n) d ..).trans l)

theorem by_kill {a b : Deg H'} {y} (mem : y ∈ L.kill) (e : b - a = y.g) : by' (coh 0 Q) a b (byTerms Y (X'.self.fn (X'.self.all.value y.x))) = 0 := by
  obtain ⟨x, -, eq, k⟩ := h.kill y mem
  rw [by', e, ← eq]; exact act_of_kills k ..

theorem straight (i) : Straight (coh 0 Q) (L.fits.tip (i, true)) (4 * η) (L.rows z n 21) fun t => byTerms Y (X'.self.fn (f.unit (Pi.single i t))) :=
  f.straight Y L.fits i h.nonneg.2 fun _ u _ v _ e => h.irreg_le ((Dom.add v (Dom.sub v u)).congr (by module) e.symm)

theorem isPlain (l : L.Late z n) (old : L.IsOld) : (l.scale old).IsPlain z.windows (coh 0 Q) m (4 * η) :=
  ⟨⟨h.nonneg.1, by linarith [h.nonneg]⟩, h.len_le, h.straight, h.eventually_le, h.by_kill⟩

set_option maxHeartbeats 1000000 in
theorem regular (old : L.IsOld) (dom : Dom (X'.self.all.rich H') (L.wide n) g) : L.IsRegular (f.shift Y) z.M (rowsAt L.fits (coh 0 Q) g) m (2 ^ (d + 1) * (d + 2) * η) := by
  refine old.regular dom (fun _ => h.len_le) h.eventually_le h.by_kill fun a u => ?_
  refine defect_restrict_twist_le (f.wideAxes Y L.fits) Q g fun j l => h.irreg_le (rows_mono (by norm_num) (mem_rows (a := a + j • L.fits.mid L.h) ?_ dom))
  exact (u.add (.of_abs L.nef_mid (x := j) (y := (z.M : ℕ)) (by have := z.le; unfold reach at this; norm_cast; omega))).congr

theorem has {φ mem F} (r : Restricts (R := R) (Y := Y) (H := H') ⟨.id _, φ, mem⟩ F) (same : ∀ y ∈ L.kill, φ (X'.self.all.value y.x) = byTerms Y (X'.self.fn (X'.self.all.value y.x))) :
    L.Has (F Q) := by
  refine ⟨thickOn_res L.nonneg (r.rows · Q) h.thick, fun y m => ?_⟩
  obtain ⟨x, deg, e, k⟩ := h.kill y m
  exact ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans (r.kills (y := y) deg (by rw [← of_value y.mem, Map.alg_of _ (value_mem y.mem), e, ← same y m]; rfl) k))

end IsWide
end Levels
end FormsAsCovers.Summit.Far.Line
