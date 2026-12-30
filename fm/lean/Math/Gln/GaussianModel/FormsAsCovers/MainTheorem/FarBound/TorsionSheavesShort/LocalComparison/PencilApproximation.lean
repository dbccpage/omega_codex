import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ModuleRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HiddenFractionsWithPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes
open Grand.GradedComplexes (Kills)
open Grand.Limit (IsConvex)

section
variable {G B S R σ J : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K ν : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Language.Rich 𝔸} [Ring R] [BigLength R] {M M' : GrMod 𝒜 (Spaces R)} {Q : 𝔸.Mod R} {𝒰 : Set (Lift.Chart A)} {h : G} {δ ε η : ℝ} [CommMonoid σ] [Fintype J]
  [DecidableEq J] {e : σ →* End M} {e' : σ × Multiplicative (J → ℕ) →* End M'} {ι : M ⟶ M'} {q : J → Frac A} {a : J → σ} {c : σ}

theorem exists_dominant {s : Set (Frac A × ℕ)} (fin : s.Finite) (sub : ∀ x ∈ s, x.1.1 ∈ 𝒰) :
    ∃ y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), ∀ x ∈ s, Dom A y.g (x.1.1.s x.1.2 ^ x.2).g := by
  refine fin.induction_on_subset _ ⟨1, one_mem _, nofun⟩ fun {x _} i _ _ ⟨y, my, dom⟩ => ?_
  have mem := pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem Lift.Chart.u (sub x i))) x.2; have nef := Lift.nef_of_mem mem
  refine ⟨_, mul_mem my mem, Set.forall_mem_insert.2 ⟨?_, fun w i => ((dom w i).add (.zero nef)).congr rfl (add_zero _)⟩⟩
  exact ((Dom.zero (Lift.nef_of_mem my)).add (show Dom _ (x.1.1.u ^ x.2).g (x.1.1.u ^ x.2).g from ⟨add_mem nef nef, by simp⟩)).congr rfl (by simp [x.1.1.deg])

variable (𝒰 q) in
abbrev allCharts := insert (wholeChart A) (𝒰 ∪ .range (q · |>.1))

variable (k : Enlarges e (q · |>.1.u) (fun j => (q j).1.s (q j).2) a c ν e' ι) (two : ∀ j i, i = (q j).2 ∨ (q j).1.s i = (q j).1.u)
include k two

theorem Enlarges.fraction (seen : ∀ f : Frac A, f.1 ∈ 𝒰 → ∃ x, IsFraction (f.1.s f.2) f.1.u (e x)) : ∀ c ∈ allCharts 𝒰 q, ∀ j, ∃ x, IsFraction (c.s j) c.u (e' x) := by
  have one u : ∃ x, IsFraction u u (e' x) := ⟨1, rfl, fun _ _ => by rw [map_one]; exact Category.id_comp _⟩
  rintro c (rfl | i | ⟨i, rfl⟩) j
  · exact one _
  · exact ⟨_, k.old (seen ⟨c, j⟩ i).choose_spec⟩
  obtain rfl | same := two i j
  exacts [⟨_, k.new i⟩, by rw [same]; exact one _]

theorem Enlarges.exists_carries {X} {ω : _ → (X ⟶ X)} (f : Carries M h δ ∅ ω) (shadows : Shadows (allCharts 𝒰 q) h K η M' Q)
    (seen : ∀ q : Frac A, q.1 ∈ 𝒰 → ∃ x, IsFraction (q.1.s q.2) q.1.u (e x) ∧ ω (.frac q) ≫ f.fst = f.fst ≫ GrMod.Hom.app (e x) _)
    (first : isoError (ι.app ((r + 1) • h)) ≤ ε) (second : isoError (ι.app ((numbers r).b • h)) ≤ ε) : ∃ g : Carries (coh 0 Q) h (δ + ε + η) 𝒰 ω,
      ∀ j {x y : X ⟶ X}, x ≫ f.fst = f.fst ≫ GrMod.Hom.app (e (a j)) _ → y ≫ f.fst = f.fst ≫ GrMod.Hom.app (e c) _ →
        x ≫ g.fst ≫ (coh 0 Q).act _ ((r + 1) • h + (q j).1.u.g) (q j).1.u.x = y ≫ g.fst ≫ (coh 0 Q).act _ _ ((q j).1.s (q j).2).x := by
  classical
  choose! x seen acts using seen
  choose! any frac using fun (f : Frac A) i => k.fraction two (⟨_, seen · ·⟩) f.1 i f.2
  obtain ⟨g, keep⟩ := shadows.exists_carries (.inl rfl)
    (t := fun (j : Option J) f => e' (j.elim (if f.1 ∈ 𝒰 then (x f, 1) else any f) fun j => if q j = f then (1, .ofAdd (Pi.single j 1)) else any f))
    (by rintro (_ | j) f i <;> dsimp only [Option.elim] <;> split_ifs with h; exacts [k.old (seen f h), frac f i, h ▸ k.new j, frac f i]) (f.map ι first second)
  have comm m a : GrMod.Hom.app (e m) a ≫ ι.app a = ι.app a ≫ GrMod.Hom.app (e' (m, 1)) a := GrMod.congr_app (k.comm m) a
  refine ⟨{ g with frac q i := (keep none q (.inr (.inl i)) (y := 𝟙 _) ?_).trans (Category.id_comp _) }, fun j x y u v => keep (some j) _ (.inr (.inr ⟨j, rfl⟩)) ?_⟩
  · simp only [Carries.map, Option.elim, if_pos i, Category.id_comp, Category.assoc, reassoc_of% acts q i, comm]
  simp only [Carries.map, Option.elim, if_true, Category.assoc, reassoc_of% u, reassoc_of% v]
  exact _ ≫= GrMod.congr_app (k.ratio j) _

end

variable {P R J : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [Fintype J] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

local notation "𝐀" => Y.all.rich H
local notation "𝐟" => Tests.Cox.form (Y.all.cox H)

theorem form_dvd_form {g g' : Deg H} (pos : 0 ≤ g.1) (le : g.1 ≤ g'.1) : 𝐟 g ∣ 𝐟 g' :=
  ⟨𝐟 (g' - g), by rw [← (Y.all.cox H).form_add (g := g) (g' := g' - g) pos (sub_nonneg.2 le), add_sub_cancel]⟩

theorem equation_eq {g : Deg H} (pos : 0 ≤ g.1) : equation Y.all g = 𝐟 g := Grand.GradedComplexes.form_ext rfl (form_x pos).symm

variable (Y H J) in
structure Fence where
  u : J → P → ℝ
  q : J → Frac 𝐀
  pencil (j) : ∃ x, (q j).IsPencil (u j) x
  unit (j) : u j ∈ Grand.Limit.units P
  ν : ℕ
  first : J
  (t wall : Deg H)
  slope : IsConvex t.1 ∧ 0 ≤ t.1
  eq : wall.1 = (u first - t) ⊔ 0

namespace Fence
variable (γ : Fence J Y H)

def kill : Set (Form (Y.all.deg H)) := insert (𝐟 (γ.ν • γ.wall)) (.range fun j => (γ.q j).1.s (γ.q j).2 ^ γ.ν)

theorem poles (j p) : (γ.q j).1.u.g.1 p = max (-γ.u j p) 0 := congrFun (γ.pencil j).choose_spec.poles p

theorem exists_unit (j) : ∃ U : Deg H, U.1 = γ.u j ∧ U ∈ (𝐀).nef ∧ -U ∈ (𝐀).nef := by
  obtain ⟨g, e, -⟩ := (γ.pencil j).choose_spec.zeros
  exact ⟨⟨γ.u j, Set.mem_of_eq_of_mem (funext fun p => show _ = g.1 p - (γ.q j).1.u.g.1 p by simp [e, poles]) (g - (γ.q j).1.u.g).2⟩, rfl,
    Divisors.unit_mem (γ.unit j), Divisors.unit_mem (neg_mem (γ.unit j))⟩

theorem exists_out : ∃ O ∈ (𝐀).nef, (∀ p, O.1 p = max (γ.t.1 p - γ.u γ.first p) 0) ∧ Dom 𝐀 (γ.t + O) γ.wall := by
  obtain ⟨U, e, a, b⟩ := γ.exists_unit γ.first
  have eq p : (γ.wall + γ.t - U).1 p = max (γ.t.1 p - γ.u γ.first p) 0 := by simp [γ.eq, e]; grind
  have t : γ.t ∈ (𝐀).nef := γ.slope.1
  have nef : γ.wall + γ.t - U ∈ (𝐀).nef := IsConvex.congr (Divisors.sup_mem (add_mem t b) IsConvex.zero) fun p =>
    .trans (show max (γ.t.1 p + -U.1 p) 0 = _ by rw [e, sub_eq_add_neg]) (eq p).symm
  exact ⟨_, nef, eq, by convert add_mem (add_mem nef nef) a using 1; abel, by convert add_mem (add_mem t t) b using 1; abel⟩

theorem kills_wall {Q : (Y.all.axes H).Mod R} {E : Deg H} (less : ∀ p, γ.ν * γ.t.1 p ≤ E.1 p) (k : Kills ((γ.q γ.first).1.s (γ.q γ.first).2 ^ γ.ν) (𝟙 Q.obj)) :
    Kills (equation Y.all E * 𝐟 (γ.ν • γ.wall)) (𝟙 Q.obj) := by
  obtain ⟨g, eg, same⟩ := (γ.pencil γ.first).choose_spec.zeros
  have g0 : 0 ≤ g.1 := le_sup_right.trans eg.ge; have t0 p : 0 ≤ γ.t.1 p := γ.slope.2 p
  have E0 : 0 ≤ E.1 := fun p => (mul_nonneg γ.ν.cast_nonneg (t0 p)).trans (less p)
  refine k.of_dvd ((pow_dvd_pow_of_dvd same.dvd _).trans ?_)
  rw [equation_eq E0, ← (Y.all.cox H).form_add (g := E) (g' := γ.ν • γ.wall) E0 (nsmul_nonneg (le_sup_right.trans γ.eq.ge) _), ← (Y.all.cox H).form_smul (g := g) g0]
  refine form_dvd_form (smul_nonneg γ.ν.cast_nonneg g0) fun p => ?_
  have : g.1 p ≤ γ.t.1 p + γ.wall.1 p := by rw [eg, γ.eq]; exact max_le (sub_le_iff_le_add'.1 (le_max_left ..)) (add_nonneg (t0 p) (le_max_right ..))
  change γ.ν * g.1 p ≤ E.1 p + γ.ν • γ.wall.1 p
  grw [nsmul_eq_mul, this, mul_add, less]

theorem exists_above {𝒰 y} (my : y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰)) (mem : (γ.q γ.first).1 ∈ 𝒰) : ∃ g ∈ (𝐀).nef, (g - y.g ∈ (𝐀).nef ∧ Dom 𝐀 g (γ.ν • γ.wall)) ∧
    ∃ y ∈ Submonoid.closure (Lift.Chart.u '' 𝒰), ∀ p, (g - y.g).1 p ∈ Set.Icc 0 (γ.ν * (2 * γ.t.1 p)) := by
  obtain ⟨O, cO, out, wall⟩ := γ.exists_out
  have cw := nsmul_mem (add_mem (show γ.t ∈ (Y.all.rich H).nef from γ.slope.1) cO) γ.ν
  refine ⟨_, add_mem (Lift.nef_of_mem my) cw, ⟨by rwa [add_sub_cancel_left], ((Dom.zero (Lift.nef_of_mem my)).add (wall.smul γ.ν.cast_nonneg)).congr (by module) (by module)⟩, _,
    mul_mem my (pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem _ mem)) γ.ν), fun p => ?_⟩
  have key {t u : ℝ} (p : 0 ≤ t) : t + max (t - u) 0 - max (-u) 0 ∈ Set.Icc 0 (2 * t) := by clear * - p; grind
  rw [show (y.g + γ.ν • (γ.t + O) - (y * (γ.q γ.first).1.u ^ γ.ν).g).1 p = γ.ν * (γ.t.1 p + O.1 p - (γ.q γ.first).1.u.g.1 p) by simp [mul_sub, mul_add], out, γ.poles]
  exact (key (γ.slope.2 p)).imp (mul_nonneg γ.ν.cast_nonneg) (mul_le_mul_of_nonneg_left · γ.ν.cast_nonneg)

variable (L : ℕ) (𝔸 : Axes (Y.all.deg H) d) (E : Deg H) (𝒰 : Set (Lift.Chart (Y.all.rich H))) (𝒩 : Set (Frac (Y.all.rich H))) (num : J → Frac (Y.all.rich H))
  (den : Frac (Y.all.rich H)) (m η : ℝ) (Z : Ops (Lift.Sym (Y.all.rich H)) (Spaces R))

structure Feeds where
  {σ : Type}
  [monoid : CommMonoid σ]
  {M : GrMod (Y.all.deg H) (Spaces R)}
  e : σ →* End M
  carries : Carries M 𝔸.h η ∅ Z.e
  fair : IsSupple L 𝔸 M E (Y.all.of 𝔸.h 1) m η
  seen (f : Frac 𝐀) : f.1 ∈ 𝒰 → ∃ x, IsFraction (f.1.s f.2) f.1.u (e x) ∧ Z.e (.frac f) ≫ carries.fst = carries.fst ≫ GrMod.Hom.app (e x) _ ∧ (f ∈ 𝒩 → ∃ j : ℕ, e (x ^ j) = 0)
  c : σ
  comm : Z.e (.frac den) ≫ carries.fst = carries.fst ≫ GrMod.Hom.app (e c) _
  tiny : ∀ i ≤ L + d + 1, ∀ a ∈ [i • 𝔸.h, i • 𝔸.h + E], (γ.ν ^ Fintype.card J + 2) * isoError (GrMod.Hom.app (e (c ^ (Fintype.card J * γ.ν))) a) ≤ η
  hidden (j) : ∃ x, Z.e (.frac (num j)) ≫ carries.fst = carries.fst ≫ GrMod.Hom.app (e x) _ ∧ e (x ^ γ.ν) = 0 ∧
    ∀ a b, GrMod.Hom.app (e x) a ≫ M.act a b (γ.q j).1.u.x = GrMod.Hom.app (e c) a ≫ M.act a b ((γ.q j).1.s (γ.q j).2).x

structure Cleared (h : Deg H) (Q : (Y.all.axes H).Mod R) : Prop where
  inv : Lift.Inv 𝒰 Q
  nil : ∀ f ∈ 𝒩, ∃ j : ℕ, Kills (f.1.s f.2 ^ j) (𝟙 Q.obj)
  kill : ∀ w ∈ γ.kill, Kills w (𝟙 Q.obj)
  reg : ∀ n ∈ Icc 1 (numbers d).N, irreg Q (n • h) ≤ η
  small : size h Q ≤ m ∧ len ((coh 0 Q).obj ((numbers d).b • h)) ≤ m
  ker : kerLen (coh 0 Q) ((numbers d).b • h) (((numbers d).b + 1) • h) (Y.all.of h 1) ≤ η
  carries : ∃ c : Carries (coh 0 Q) h η 𝒰 Z.e, ∀ j, Z.e (.frac (num j)) ≫ c.fst ≫ (coh 0 Q).act _ ((d + 1) • h + (γ.q j).1.u.g) (γ.q j).1.u.x =
    Z.e (.frac den) ≫ c.fst ≫ (coh 0 Q).act _ _ ((γ.q j).1.s (γ.q j).2).x

end Fence

theorem _root_.FormsAsCovers.Summit.Far.Lift.Frac.IsPencil.same {q : Frac 𝐀} {u x} (h : q.IsPencil u x) (i) : i = q.2 ∨ q.1.s i = q.1.u :=
  (h.other i).imp_right fun k => Grand.GradedComplexes.form_ext (q.1.deg i) (k.2.2.2.trans ((congrArg Form.x k.2.1).trans (form_x k.1)).symm)

variable (d) in
def HasCleared (L n : ℕ) (C : ℝ) : Prop := ∀ {P R J : Type} [Divisors P] [Fintype J] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {Y : X.Over} {H}
  {𝔸} [Same (Y.all.axes H) 𝔸] {γ : Fence J Y H} {E 𝒰 𝒩 num den m η} {Z : Ops _ (Spaces R)}, letI A := Y.all.rich H
  γ.Feeds L 𝔸 E 𝒰 𝒩 num den m η Z → IsAmple A 𝔸.h → 0 ≤ m ∧ 0 ≤ η → 𝒩.Finite ∧ (∀ f ∈ 𝒩, f.1 ∈ 𝒰) → (∀ c ∈ 𝒰 ∪ .range (γ.q · |>.1), Dom A ((n : ℝ)⁻¹ • 𝔸.h) c.u.g) →
  E ∈ A.nef ∧ Dom A 𝔸.h E ∧ (E + E).1 ≤ 𝔸.h → (∀ p, 2 * n * γ.ν * γ.t.1 p ≤ E.1 p) → ∃ Q, γ.Cleared 𝒰 𝒩 num den (C * (m + η)) (C * η) Z 𝔸.h Q

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_cleared : ∃ L, ∃ C ≥ 1, ∀ᶠ n in atTop, HasCleared d L n C := by
  obtain ⟨K, big⟩ := exists_gt (d + 2 + (numbers d).b + (numbers d).N)
  have wide := (numbers d).wide.1
  obtain ⟨L, long, B, B0, all⟩ := exists_eventually_hasTwoRoundings d K (by rw [mem_Icc]; omega)
  obtain ⟨A, A1, eA⟩ : ∃ A ≥ (1 : ℝ), 3 + 2 ^ (d + 1) * (d + 2) = A := ⟨_, le_add_of_le_of_nonneg (by simp) (by positivity), rfl⟩
  have bounds {m η : ℝ} (m0 : 0 ≤ m) (η0 : 0 ≤ η) : 0 ≤ A * η ∧ 0 ≤ B * (A * η) ∧ 0 ≤ A * m ∧ 0 ≤ B * m ∧ B * m ≤ B * (A * m) :=
    ⟨by positivity, by positivity, by positivity, by positivity, mul_le_mul_of_nonneg_left (le_mul_of_one_le_left m0 A1) B0⟩
  have row : (numbers d).b ∈ Ico 1 K := mem_Ico.2 (by omega); have rows : Icc 1 (numbers d).N ⊆ Icc 1 K := Icc_subset_Icc_right (by omega)
  have ends : d + 1 ≤ L + d + 1 ∧ (numbers d).b ≤ L + d + 1 := by omega
  have last := Icc_subset_Icc_right long (Ico_subset_Icc_self row)
  refine ⟨L, 2 + A + 2 * B * A, by nlinarith, (all.and (eventually_gt_atTop 0)).mono fun n h => ?_⟩
  obtain ⟨round, n0⟩ := h
  intro P R J _ _ _ _ _ X Y H 𝔸 _ γ E 𝒰 𝒩 num den m η Z f ample ⟨m0, η0⟩ ⟨fin, sub⟩ small narrow thin
  obtain @⟨σ, _, W, e₀, carries, fair, seen, c, comm, tiny, hidden⟩ := f
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := bounds m0 η0
  have := Classical.decEq J; have two j := (γ.pencil j).choose_spec.same
  choose a above nil ratio using hidden
  obtain ⟨M, e, ι, k⟩ := exists_enlarges e₀ (γ.q · |>.1.u) (fun j => (γ.q j).1.s (γ.q j).2) a c γ.ν (fun j => (γ.q j).1.deg _) nil ratio
  have near (i) (l : i ≤ L + d + 1) : isoError (ι.app (i • 𝔸.h)) ≤ η ∧ isoError (ι.app (i • 𝔸.h + E)) ≤ η :=
    ⟨(k.near _).trans (tiny i l _ (.head _)), (k.near _).trans (tiny i l _ (.tail _ (.head _)))⟩
  replace fair := fair.map ι near
  rw [eA] at fair
  have dies q (i : q ∈ 𝒩) : ∃ (j : ℕ) (x : _), IsFraction (q.1.s q.2) q.1.u (e x) ∧ e (x ^ j) = 0 := by
    obtain ⟨x, frac, -, nil⟩ := seen q (sub q i)
    exact (nil i).imp fun j z => ⟨_, k.old frac, by rw [Prod.pow_mk, one_pow]; exact k.zero z⟩
  choose! order dies using dies
  have new j : (γ.q j).1 ∈ allCharts 𝒰 γ.q := .inr (.inr ⟨j, rfl⟩)
  obtain ⟨y, my, dom⟩ := exists_dominant (𝒰 := allCharts 𝒰 γ.q) ((fin.image fun q => (q, order q)).union (Set.finite_range (γ.q ·, γ.ν)))
    (by rintro _ (⟨q, i, rfl⟩ | ⟨j, rfl⟩); exacts [.inr (.inl (sub q i)), new j])
  obtain ⟨g, cg, ⟨more, wall⟩, u, mu, gap⟩ := γ.exists_above my (new _)
  obtain ⟨Q₀, Q, ⟨-, killed⟩, inv, kill, shadows, size⟩ := round (𝔸 := 𝔸) e (𝒰 := allCharts 𝒰 γ.q) ample ⟨m0, p₁⟩ fair
    (fun c i => ⟨by obtain rfl | i := i; exacts [.zero (PointedCone.smul_mem _ (inv_nonneg.2 n.cast_nonneg) ample.nef), small c i],
      k.fraction two (seen · · |>.imp fun _ => And.left) c i⟩) narrow cg
    ⟨u, mu, (gap · |>.1), fun p => (nsmul_eq_mul n ((g - u.g).1 p)).trans_le (by linear_combination (n : ℝ) * (gap p).2 + thin p)⟩
  have flat x i := kill _ (((dom x i).add (.zero more)).congr (add_sub_cancel ..) (add_zero _))
  have hidden j := killed (new j) (k.new j) (k.nil j)
  obtain ⟨c, keep⟩ := k.exists_carries two carries shadows (seen · · |>.imp fun _ => And.imp_right And.left) (near _ ends.1).1 (near _ ends.2).1
  refine ⟨Q, fun c i => inv c (.inr (.inl i)), fun q i => ?_, Set.forall_mem_insert.2 ⟨kill _ wall (γ.kills_wall (fun p => ?_) (hidden _)),
    Set.forall_mem_range.2 fun j => flat (γ.q j, γ.ν) (.inr ⟨j, rfl⟩) ((hidden j).of_dvd (dvd_mul_left ..))⟩, fun j i => (shadows.1 j (rows i)).trans (by linarith only [p₁, p₂, η0]),
    ⟨size.trans (by linarith only [p₁, p₂, p₃, p₄, p₅, η0, m0]), ?_⟩, (shadows.3 _ _ row).trans ((add_le_add_left (fair.2 _ last) _).trans (by linarith only [η0])),
    c.mono (by linarith only [p₁, p₂]), fun j => keep j (above j) comm⟩
  · obtain ⟨x, frac, nil⟩ := dies q i
    exact ⟨_, flat (q, order q) (.inl ⟨q, i, rfl⟩) ((killed (.inr (.inl (sub q i))) frac nil).of_dvd (dvd_mul_left ..))⟩
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left γ.ν.cast_nonneg (show (1 : ℝ) ≤ 2 * n by norm_cast; omega)) (γ.slope.2 p)).trans (thin p)
  exact (sub_le_iff_le_add.1 (abs_sub_le_iff.1 (shadows.2 _ (Ico_subset_Icc_self row))).2).trans ((add_le_add_right (fair.3 _ last) _).trans (by linarith only [p₂, p₃, p₄, p₅, η0, m0]))

end FormsAsCovers.Summit.Far.Line
