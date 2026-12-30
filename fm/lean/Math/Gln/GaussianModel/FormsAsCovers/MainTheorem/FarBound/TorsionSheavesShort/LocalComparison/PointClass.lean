import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SixParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Grand.GradedComplexes
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Filtration)
open Fibres (polars polars_mem)
open Scales (Lies lies_iff_nil eventually_part_mem)

variable {P A J : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] {F : Filtration (convex P) d A} {H : (convex P).Convex} {C : P → ℝ} {h : Deg H}

variable (F) in
structure IsMonomial (u : P → ℝ) (s : A) : Prop where
  central : s ∈ Subring.center A
  mem : s ∈ F.sec (-u)
  inv : ∃ t ∈ Subring.center A, t ∈ F.sec u ∧ s * t = 1

def Frac.RepresentsFunction (f : Frac (F.rich H)) (s : A) : Prop := 0 ≤ f.1.u.g.1 ∧ f.1.u = (F.cox H).form f.1.u.g ∧ s ∈ F.sec f.1.u.g ∧ (f.1.s f.2).x = F.of f.1.u.g s

structure Frac.IsPencil (f : Frac (F.rich H)) (u : P → ℝ) (s : A) : Prop where
  is : f.RepresentsFunction s
  two : f.1.n = 2
  poles : f.1.u.g.1 = -u ⊔ 0
  other (j) : j = f.2 ∨ Frac.RepresentsFunction ⟨f.1, j⟩ 1
  zeros : ∃ g : Deg H, g.1 = u ⊔ 0 ∧ Associated (f.1.s f.2) ((F.cox H).form g)

theorem IsMonomial.exists_pencil {u s} (m : IsMonomial F u s) (convex : IsConvex (-u)) (a : u ∈ Deg H) (b : u ⊔ 0 ∈ Deg H) : ∃ f : Frac (F.rich H), f.IsPencil u s := by
  obtain ⟨t, central, mem, inv⟩ := m.inv
  let K := F.cox H; let U : Deg H := ⟨u, a⟩; let V : Deg H := ⟨_, b⟩
  have poles : (V - U).1 = -u ⊔ 0 := funext fun p => show max (u p) 0 - u p = max (-u p) 0 by grind
  have V0 : 0 ≤ K.ord V := le_sup_right (a := u); have P0 : 0 ≤ K.ord (V - U) := le_sup_right.trans poles.ge
  let form (g : Deg H) (s : Subring.center A) : Axes.Form (F.deg H) := ⟨g, F.of g s, F.of_mem .., fun b => (Subring.mem_center_iff.1 (F.cen g s).2 b).symm⟩
  let w := form (-U) ⟨s, m.central⟩
  have unit : IsUnit w := .of_mul_eq_one (form U ⟨t, central⟩) <| form_ext (neg_add_cancel _) <|
    (F.of_mul (g := -U) (g' := U) m.mem mem (neg_add_cancel _)).symm.trans (by rw [inv]; exact F.of_one)
  have e : -U + V = V - U := neg_add_eq_sub ..
  refine ⟨⟨⟨K.form (V - U), ![K.form (V - U), w * K.form V], Fin.forall_fin_two.2 ⟨rfl, e⟩, fun i =>
    (K.noZero (g := V - U) (g' := V) (funext fun p => show min (max (u p) 0 - u p) (max (u p) 0) = 0 by grind) i).imp fun _ m => Ideal.span_le.2 ?_ m,
    Set.mem_of_eq_of_mem (s := (Summit.convex P).Convex) poles (Divisors.sup_mem convex IsConvex.zero)⟩, 1⟩, ⟨P0, rfl, ?_⟩, rfl, poles,
    Fin.forall_fin_two.2 ⟨.inr ⟨P0, rfl, F.one P0, ite_eq_left P0⟩, .inl rfl⟩, V, rfl, by simpa using associated_unit_mul_left (K.form V) w unit⟩
  · obtain ⟨v, h⟩ := unit.exists_left_inv
    rintro _ (rfl | rfl)
    exacts [Ideal.subset_span ⟨0, rfl⟩, Set.mem_of_eq_of_mem (congrArg Axes.Form.x (show K.form V = v * (w * K.form V) by rw [← mul_assoc, h, one_mul]))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))]
  have o : 1 ∈ F.sec V.1 := F.one V0
  change s ∈ F.sec (V - U).1 ∧ F.of (-U) s * (K.form V).x = F.of (V - U) s
  rw [← e]
  exact ⟨mul_one s ▸ F.mul m.mem o, (congrArg _ (ite_eq_left V0)).trans ((F.of_mul (g := -U) (g' := V) m.mem o rfl).symm.trans (congrArg _ (mul_one s)))⟩

namespace Frac.IsPencil
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (F.axes H).Mod R} {f : Frac (F.rich H)} {u : P → ℝ} {s : A} (k : f.IsPencil u s)
include k

theorem isIso (l : Lies C E) (m : C ⊔ 0 ∈ Deg H) (pos : ∀ p, 0 < C p → 0 ≤ u p) : IsIso (Shear.sec f.1.u.cen f.1.u.g E) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) (show Tests.Mods.Avoids f.1.u E.obj from ?_) _
  rw [k.is.2.1]; exact l.avoids m k.is.1 fun p q => (congrFun k.poles p).trans (max_eq_right (neg_nonpos.2 (pos p q)))

theorem lies {n : ℕ} (z : Kills (f.1.s f.2 ^ n) (𝟙 E.obj)) : Lies u E := by
  obtain ⟨g, e, same⟩ := k.zeros
  refine (lies_iff_nil (e ▸ g.2)).2 ?_
  rw [show (⟨u ⊔ 0, _⟩ : Deg H) = g from Subtype.ext e.symm]
  exact nil_iff_sec.2 ⟨n, (Category.id_comp _).symm.trans ((kills_iff (f := 𝟙 E)).1 (z.of_dvd (pow_dvd_pow_of_dvd same.dvd n)))⟩

end Frac.IsPencil

theorem eventually_lies {u : J → P → ℝ} (concavity : ∀ j, IsConvex (-u j)) {s : Finset J} (ne : s.Nonempty) : IsConvex (-s.inf' ne u) ∧ ∀ᶠ H in polars P,
    ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (F.axes H).Mod R⦄, (∀ j ∈ s, Lies (u j) E) → Lies (s.inf' ne u) E := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton j => exact ⟨concavity j, .of_forall fun _ _ _ _ _ _ _ _ _ h => h j (by simp)⟩
  | cons j s _ ne old =>
    have both := neg_inf (u j) _ ▸ Divisors.sup_mem (concavity j) old.1
    simp only [Finset.inf'_cons ne, Finset.forall_mem_cons]; refine ⟨both, ?_⟩
    filter_upwards [old.2, eventually_part_mem (concavity j), eventually_part_mem old.1, eventually_part_mem both] with H old a b c A _ F R _ _ _ E h
    exact h.1.both (old h.2) a b c

structure Support.Cuts (D : Support (F.rich H)) (C : P → ℝ) : Prop where
  none : D.U = ∅ ∧ D.kill = ∅
  has {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (F.axes H).Mod R} : D.Has E ↔ Lies C E

theorem Support.thick_of_none {R : Type} [Ring R] [BigLength R] (h : Deg H) (E : (F.axes H).Mod R) :
    Tendsto (fun θ : ℝ => thin ∅ h (θ • h) E) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr fun θ => (@Real.iSup_of_isEmpty _ ⟨fun s => ?_⟩ _).symm
  simpa using s.2

theorem Support.Cuts.raise {D : Support (F.rich H)} (k : D.Cuts C) (le : h - D.h ∈ (F.rich H).nef) : (D.raise h le).Cuts C :=
  ⟨k.none, .trans ⟨fun m => ⟨k.none.1 ▸ thick_of_none .., m.2, m.3, m.4⟩, fun m => ⟨(congrArg (fun U => Tendsto (fun θ : ℝ => thin U h (θ • h) _) _ _) k.none.1).mpr (thick_of_none ..),
    m.2, m.3, m.4⟩⟩ k.has⟩

variable (F C h) in
structure PointClass (u : J → P → ℝ) (x : J → ℕ → A) (s : Finset J) (δ : ℝ) where
  D : Support (F.rich H)
  k : ℕ
  frac : J → Frac (F.rich H)
  pos : 0 < k
  eq : D.h = h
  cuts : D.Cuts C
  charts : D.charts = .range (frac · |>.1)
  pencil (j) : (frac j).IsPencil ((k : ℝ)⁻¹ • u j) (x j k)
  small (j) : Dom (F.rich H) (δ • h) (frac j).1.u.g
  lies {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (F.axes H).Mod R} : (∀ j ∈ s, ∃ n : ℕ, Kills ((frac j).1.s (frac j).2 ^ n) (𝟙 E.obj)) → Lies C E

set_option maxHeartbeats 800000 in
theorem eventually_class [Finite J] {u : J → P → ℝ} (unit : ∀ j, u j ∈ Grand.Limit.units P) {s : Finset J} (ne : s.Nonempty) (eq : s.inf' ne u = C)
    (regular : ∀ j p, 0 < C p → 0 ≤ u j p) : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃x h δ⦄, Rate.Moves (F.deg H) .univ →
      (∀ j, ∀ k > (0 : ℕ), IsMonomial F ((k : ℝ)⁻¹ • u j) (x j k)) → IsAmple (F.rich H) h → 0 < δ → Nonempty (PointClass F C h u x s δ) := by
  have concavity j : IsConvex (-u j) := Divisors.unit_mem (neg_mem (unit j))
  obtain ⟨concave, all⟩ := eq ▸ eventually_lies (d := d) concavity ne
  filter_upwards [all, eventually_part_mem concave, eventually_all.2 fun j => (polars_mem (Tests.Space.mem_div (Y := convex P) (Divisors.unit_mem (unit j)))).and (eventually_part_mem (concavity j))]
    with H all mC mem A _ F x h δ moves mono ample δ0
  let U j : Deg H := ⟨_, (mem j).1⟩; let V j : Deg H := ⟨_, (mem j).2⟩
  obtain ⟨k, k0, small⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_id.atTop_mul_const (lt_min δ0 (inv_pos.2 (huge_pos (r := d))))).eventually (eventually_all.2 fun j => ample.eventually (V j - U j))))).exists
  have inv := inv_pos.2 k0
  have part (v : P → ℝ) : (k : ℝ)⁻¹ • v ⊔ 0 = (k : ℝ)⁻¹ • (v ⊔ 0) := funext fun _ => by simp [mul_max_of_nonneg _ _ inv.le]
  choose f pencil using fun j => (mono j k (mod_cast k0)).exists_pencil (H := H) (Divisors.unit_mem (neg_mem (Submodule.smul_mem _ _ (unit j))))
    (Submodule.smul_mem _ _ (mem j).1) (part _ ▸ Submodule.smul_mem _ _ (mem j).2)
  have poles j : (f j).1.u.g = (k : ℝ)⁻¹ • (V j - U j) := Subtype.ext <| (pencil j).poles.trans <| by
    rw [← smul_neg, part]; exact congrArg (_ • ·) (funext fun p => show max (-u j p) 0 = max (u j p) 0 - u j p by grind)
  replace small j : Dom (F.rich H) (min δ (huge d)⁻¹ • h) (f j).1.u.g := by
    simpa only [poles, id, mul_smul, inv_smul_smul₀ k0.ne'] using! (small j).smul inv.le
  have each {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (F.axes H).Mod R} (j) := lies_iff_nil (E := E) (mem j).2
  refine ⟨⟨h, ∅, .range (f · |>.1), ∅, ((F.cox H).form <| V ·) '' s, ample, moves, ?_, Set.forall_mem_image.2 fun j _ => ?_⟩, k, f, mod_cast k0, rfl,
    ⟨⟨rfl, rfl⟩, fun m => all fun j i => (each j).2 (m.4 _ ⟨j, i, rfl⟩), fun l => ⟨Support.thick_of_none .., Set.forall_mem_range.2 fun j =>
      (pencil j).isIso l mC fun p q => mul_nonneg inv.le (regular j p q), nofun,
      Set.forall_mem_image.2 fun j i => (each j).1 (l.mono fun p _ => (eq.ge.trans (s.inf'_le u i)) p)⟩⟩, rfl, pencil, fun j => (small j).of_le ample.nef (min_le_left ..),
    fun z => all fun j i => ((pencil j).lies (z j i).choose_spec).of_smul inv.le⟩
  · rintro _ (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨⟨⟩⟩); exact (small j).of_le ample.nef (min_le_right ..)
  refine ⟨(f j).1.u ^ k, pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem _ (Set.mem_range_self j))) _, ?_⟩
  change k • (f j).1.u.g - V j ∈ _
  rw [poles, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ k0.ne', sub_sub_cancel_left]; exact concavity j

theorem PointClass.sums {u : J → P → ℝ} {x s δ} (c : PointClass F C h u x s δ) {g} (le : g - c.D.h ∈ (F.rich H).nef) (t test) {L : ℕ} (far : (numbers d).N < L) {𝒰}
    (sub : c.D.charts ⊆ 𝒰) : Line.Sums L g 𝒰 (six (c.D.raise g le) t test) (coefficient d) (c.frac '' s) :=
  sums_six (c.D.raise g le) t test far sub fun _ k => (c.cuts.raise le).has.2 (c.lies fun j m => k _ ⟨j, m, rfl⟩)

end FormsAsCovers.Summit.Far.Lift
