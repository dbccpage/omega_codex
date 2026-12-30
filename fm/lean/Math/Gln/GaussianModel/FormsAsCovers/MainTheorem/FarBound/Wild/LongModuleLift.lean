import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.LongPencilLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.UniformVanishingTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks Far.Lift Grand.GradedComplexes
open FormsAsCovers.Shear (tw sec)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Tests.Mods (Avoids avoids_of_nil)
open RamanujanBound.Descent (cone coneCongr)

variable {G B S P κ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n₀ : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {Y : 𝔸.Mod R} {y y' : Axes.Form 𝒜} {e e' : Y ⟶ Y} {g : G} {Z : P → ℝ}

def IsEqn (y : Axes.Form 𝒜) (e : Y ⟶ Y) : Prop := ∃ i : _ ≅ _, e.hom ≫ i.hom = Y.obj.times y.cen y.g

theorem isEqn_id (h : Avoids y Y.obj) : IsEqn y (𝟙 Y) := ⟨@asIso _ _ _ _ _ h, Category.id_comp _⟩

theorem IsEqn.mul : IsEqn y e → IsEqn y' e' → IsEqn (y * y') (e' ≫ e) := fun ⟨i, a⟩ ⟨j, b⟩ =>
  let ⟨k, h⟩ := exists_times_mul y y' Y.obj
  ⟨i ≪≫ (𝔸.twist R y.g).mapIso j ≪≫ k, by rw [h, ← b, Functor.map_comp, ← Category.assoc (Y.obj.times ..), ← comp_times, ← a]; simp⟩

theorem IsEqn.kills : IsEqn y e → (Kills (y * y') (𝟙 Y.obj) ↔ e ≫ sec y'.cen y'.g Y = 0) := fun ⟨i, a⟩ => by
  rw [← kills_iff, kills_mul, Category.id_comp, ← a]; exact ⟨fun h => by simpa using h.right i.inv, (·.right _)⟩

variable [NeZero r] (K : Cox 𝔸 P) (D : Support A)

@[ext] structure Monomial where
  l : List (Frac A)
  V : G
  mem : ∀ f ∈ l, f.1 ∈ D.charts
  nonneg : 0 ≤ K.ord V
  eq : Associated (l.map fun f => f.1.s f.2).prod (K.form V)

namespace Monomial
variable {K D}

instance instMonoid : Monoid (Monomial K D) where
  one := ⟨[], 0, nofun, by simp, by rw [K.form_zero]; rfl⟩
  mul a b := ⟨b.l ++ a.l, a.V + b.V, List.forall_mem_append.2 ⟨b.mem, a.mem⟩, by simpa using add_nonneg a.nonneg b.nonneg, by
    simpa [K.form_add a.nonneg b.nonneg, mul_comm] using a.eq.mul_mul b.eq⟩
  mul_assoc _ _ _ := Monomial.ext (List.append_assoc ..).symm (add_assoc ..)
  one_mul _ := Monomial.ext (List.append_nil _) (zero_add _)
  mul_one _ := Monomial.ext rfl (add_zero _)

variable (u : Monomial K D)

theorem pow_V (n : ℕ) : (u ^ n).V = n • u.V := n.rec (zero_nsmul _).symm fun _ i => by rw [succ_nsmul, ← i]; rfl

def op {C : Type*} [Category C] {X : C} (ω : Frac A → (X ⟶ X)) : Monomial K D →* End X :=
  ⟨⟨(·.l.foldr (ω · ≫ ·) (𝟙 X)), rfl⟩, fun a b => show (b.l ++ a.l).foldr .. = b.l.foldr (ω · ≫ ·) (𝟙 X) ≫ _ from
    b.l.rec (Category.id_comp _).symm fun _ _ i => (_ ≫= i).trans (Category.assoc ..).symm⟩

theorem isEqn (y : Inv D.charts Y) : IsEqn (K.form u.V) (fracs u.l Y) := by
  obtain ⟨l, V, m, -, w, e⟩ := u
  dsimp only
  rw [← e, ← Category.id_comp (fracs ..)]; clear e
  refine .mul ?_ (isEqn_id (Tests.Mods.avoids_iff.2 ((IsZero.iff_id_eq_zero _).2 ((Tests.Mods.avoids_one _).eq_zero ((Tests.Mods.kills_cone ..).of_dvd (w * w).isUnit.dvd)))))
  · induction l with
    | nil => exact isEqn_id (Tests.Mods.avoids_one _)
    | cons f l i =>
      obtain ⟨a, b⟩ := List.forall_mem_cons.1 m
      rw [List.map_cons, List.prod_cons, mul_comm]
      refine (i b).mul ?_
      rw [IsEqn, f.1.deg]
      exact ⟨(ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ (y _ a)), congr($(y.frac_sec a).hom)⟩

variable [Algebra ℚ R]

variable (R) in
def scalar : (D.rule R).Scalar := ⟨fracs u.l, fun y z f => (D.inv_of y).naturals (D.inv_of z) f u.mem,
  fun i => ⟨(i.1.1, u.l ++ i.1.2), List.forall_mem_append.2 ⟨u.mem, i.2⟩⟩, fun {Y} _ i => by
    change (At 𝔸 R _).map _ ≫ arrowOp .. = arrowOp _ _ Y (_, u.l ++ _)
    induction u.l with
    | nil => erw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl
    | cons f l k => erw [Functor.map_comp, Category.assoc, k, arrowOp_cons]; rfl⟩

end Monomial

variable {K D} [Algebra ℚ R] (reg : RegularFrom 𝔸 n₀)

theorem spans_flat (same : A.nef = K.nef) (f : (K.sheaves reg R).Flat Z (K.ord g)) {X} (p : (D.rule R).Probe X) (on : (K.sheaves reg R).LiesOn Z (ob p.Y)) :
    ∀ k : p.Y ⟶ (tw 𝔸 R g).obj p.Y, p.v ≫ (D.rule R).A.map k = 0 → k = 0 := by
  obtain ⟨c, dom⟩ := (D.ample.eventually g).exists
  refine p.spans ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw D.ample.nef dom ..) (by simpa using p.has.2.1.const_mul _), nofun,
    fun y m => isIso_sec.2 (Same.inverts_tw g (isIso_sec.1 (p.has.unit.3 y m)))⟩ ?_
  obtain ⟨_, ⟨x, n, rfl⟩, e⟩ := f.2 (-1)
  replace e := e _ ((Tests.Sheaves.thick_liesOn Z).twist (K.ord g) on)
  rw [neg_one_smul, ← Tests.Sheaves.twist_add _ f.neg.1 f.1, neg_add_cancel, Tests.Sheaves.twist_zero, Cox.twist_eq] at e
  exact (D.σ R).above_iff.2 fun _ b k => (tw 𝔸 R x).map_eq_zero_iff.1 (((D.window R).up (same.ge n) b).perp (p.has.1.1.of_iso (Cox.ob_eq_ob_iff_nonempty_iso.1 (e.trans (Cox.twist_eq (g := x)))).some) le_rfl _)

theorem IsEqn.mass_le (h : IsEqn (K.form g) e) (f : (K.sheaves reg R).Flat Z (K.ord g)) (p : 0 ≤ K.ord g) (on : (K.sheaves reg R).LiesOn Z (ob Y)) :
    (K.sheaves reg R).mass ((K.sheaves reg R).cone (K.ord g) (ob Y)) ≤ (2 * 1) ^ Cox.const r n₀ * ‖cone e‖ := by
  have t := Tests.Sheaves.thick_liesOn (T := K.sheaves reg R) Z
  have := f.neg.mass_le (t.cone ⟨f.1, p⟩ (t.twist (K.ord g) on))
  rw [← Tests.Sheaves.cone_twist _ ⟨f.1, p⟩ f.neg.1, ← Tests.Sheaves.twist_add _ f.neg.1 f.1, neg_add_cancel, Tests.Sheaves.twist_zero] at this
  obtain ⟨i, h⟩ := h
  refine this.trans_eq (congrArg _ ?_)
  rw [Cox.twist_eq, Cox.cone_eq]
  let j := (ObjectProperty.ι _).mapIso (Tests.Mods.twAdd Y rfl ≪≫ Tests.Mods.twZero _ (add_neg_cancel g))
  exact Cox.mass_isoClass.trans (FinPart.isNorm.iso (ObjectProperty.isoMk _ ((coneCongr j ((𝔸.twist R g).mapIso j) (comp_times (x := (K.form g).cen) (g := g) j.hom).symm).symm ≪≫
    coneCongr (f := e.hom) (f' := Y.obj.times (K.form g).cen g) (.refl _) i (by simpa using! h) ≪≫ RamanujanBound.Descent.coneMap (ObjectProperty.ι _) e)))

set_option maxHeartbeats 800000 in
variable (K D Z) in
theorem exists_bound : ∃ E ≥ 0, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := K.sheaves reg R
    (∀ Y : 𝔸.Mod R, D.Has Y → T.LiesOn Z (ob Y)) → ∀ {κ α : Type} [Finite κ] [Fintype α] (u : κ → Monomial K D) (e : α → Monomial K D) {c : α → ℝ},
    (∀ j, 0 ≤ c j ∧ T.Flat Z (K.ord (e j).V)) → ∀ ⦃t t₀⦄, (D.cls R).IsTest t → (D.cls R).IsTest t₀ → ∀ ⦃X : Ops (Lift.Sym A) (Spaces R)⦄,
    letI ω := Monomial.op (K := K) (D := D) (X.e <| .frac ·); (∀ f g, f.1 ∈ D.charts → X.e g ≫ X.e (.frac f) = X.e (.frac f) ≫ X.e g) →
    (∀ p : (D.rule R).Probe ((pencil D.charts).obj X), (∀ j, ω (u j) ≫ p.v = p.v ≫ (D.rule R).A.map (fracs (u j).l _)) →
      t p.Y - t₀ p.Y ≤ ∑ j, c j * T.mass (T.cone (K.ord (e j).V) (ob p.Y))) → D.length t X ≤ D.length t₀ X + E * ∑ j, c j * len (cokernel (ω (e j))) := by
  obtain ⟨k, dom⟩ := (D.ample.eventually 𝔸.h).exists
  have := C_pos (r := r); have := cost_twist_constant_pos r k
  let E := (2 * 1) ^ Cox.const r n₀ * (cost r k * (numbers r).C)
  refine ⟨2600 * (10 ^ 9 * (numbers r).C) * E, by positivity, fun R _ _ _ on κ α _ _ u e c flat t t₀ h h₀ X central slight => ?_⟩
  let F (u : Monomial K D) : X ⟶ X := ⟨Monomial.op (X.e <| .frac ·) u, fun g =>
    u.l.rec (motive := fun l => (∀ f ∈ l, f.1 ∈ D.charts) → letI k := l.foldr (fun f e => X.e (.frac f) ≫ e) (𝟙 _); X.e g ≫ k = k ≫ X.e g) (by simp)
      (fun f _ i m => by simp [reassoc_of% central f g (m f (by simp)), i (List.forall_mem_cons.1 m).2]) u.mem⟩
  have left (u : Monomial K D) i : arrow ((pencil D.charts).obj X) ((u.scalar R).mul i) = (F u).f ≫ arrow ((pencil D.charts).obj X) i :=
    ((u.l.rec (motive := fun l => wordOp X.e (i.1.1, l ++ i.1.2) = l.foldr (fun f e => X.e (.frac f) ≫ e) (𝟙 _) ≫ wordOp X.e i.1) (Category.id_comp _).symm
      fun _ _ i => (_ ≫= i).trans (Category.assoc ..).symm) =≫ _).trans (Category.assoc ..)
  refine (Rule.size_le_long (s := D.rule R) h h₀ (u := (u · |>.scalar R)) (e := (e · |>.scalar R)) (c := (c · * E)) (fun j => mul_nonneg (flat j).1 (by positivity))
    (fun _ => left _) (fun _ i => (left _ i).trans (arrow_comm ((pencil D.charts).map (F _)) i).symm) fun p comm => (slight p comm).trans (Finset.sum_le_sum fun j _ => ?_)).trans ?_
  · have := (flat j).1
    grw [(Monomial.isEqn _ p.has.2.2).mass_le reg (flat j).2 (Monomial.nonneg _) (on _ p.has.2), ← size_polar, size_le D.ample.nef dom, (D.window R).le_mass]
    exact le_of_eq (by simp only [Monomial.scalar, E]; ring)
  have le (u) : len (tgt ((pencil D.charts).obj X)) - rank (((pencil D.charts).map (F u)).app .one) ≤ len (cokernel (F u).f) := by
    have := rank_add_rank_le (f := (F u).f) (g := cokernel.π (𝟙 _ - X.e .row) ≫ cokernel.π ((second A _).map (F u)))
      (by simpa only [cokernel.π_desc_assoc, Category.assoc, comp_zero] using cokernel.π _ ≫= cokernel.condition ((second A _).map (F u)))
    rw [rank_of_epi (_ ≫ _), len_cokernel] at this
    rw [len_cokernel]; exact le_sub_left_of_add_le this
  rw [mul_assoc _ E, Finset.mul_sum _ _ E]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (show 0 ≤ 2600 * (10 ^ 9 * (numbers r).C) by positivity))
  have := (flat j).1
  grw [le, mul_left_comm E, mul_assoc]

variable (K D Z κ) in
structure Certificate where
  (u z : Monomial K D)
  w : κ → Monomial K D
  (guide far junk : G)
  r : ℕ
  c : ℝ
  pos : 0 < c
  nonneg : 0 ≤ K.ord guide ∧ 0 ≤ K.ord far
  apart : K.ord junk ⊓ Z = 0
  le (i : κ) : K.ord (u.V + c • u.V) ≤ K.ord ((w i).V + guide + junk)
  cover : K.ord guide ≤ K.ord (r • z.V + far)

namespace Certificate
variable (C : Certificate κ Z K D)

structure Holds {X : Spaces R} (ω : Monomial K D →* End X) (m : ℕ) : Prop where
  zero : ω ((C.u * C.z) ^ m) = 0
  dvd ⦃W⦄ (k : X ⟶ W) : (∀ i, ω (C.w i) ≫ k = 0) → ω (C.u * C.z ^ m) ≫ k = 0

def pow (k : ℕ) : Certificate κ Z K D where
  __ := C
  u := C.u ^ k
  z := C.z ^ k
  w := C.w ^ k
  guide := k • C.guide
  far := k • C.far
  junk := k • C.junk
  nonneg := by simp only [map_nsmul]; exact C.nonneg.imp (nsmul_nonneg · k) (nsmul_nonneg · k)
  apart := funext fun p => by
    obtain ⟨a, b⟩ | ⟨a, b⟩ := min_eq_iff.1 (congrFun C.apart p) <;> simp_all [mul_nonneg]
  le i p := by simpa [Monomial.pow_V, mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left (C.le i p) k.cast_nonneg
  cover p := by simpa [Monomial.pow_V, mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left (C.cover p) k.cast_nonneg

abbrev IsFlat (T : Tests.Sheaves P) : Prop := T.Flat Z (K.ord C.u.V) ∧ T.Flat Z (K.ord C.z.V) ∧ T.Flat Z (K.ord C.guide)

def all (m : ℕ) : Bool ⊕ κ → Monomial K D := Sum.elim (cond · ((C.u * C.z) ^ m) (C.u * C.z ^ m)) C.w

variable {C} in
theorem Holds.kills (same : A.nef = K.nef) (f : C.IsFlat (K.sheaves reg R)) (d : Z ∈ Set.range K.ord) {X ω m} (h : C.Holds ω m) (p : (D.rule R).Probe X)
    (on : (K.sheaves reg R).LiesOn Z (ob p.Y)) (comm : ∀ j, ω (C.all m j) ≫ p.v = p.v ≫ (D.rule R).A.map (fracs (C.all m j).l _)) :
    (K.sheaves reg R).Kills (K.ord (C.u.V + (m + ⌈m / C.c⌉₊ * (m + 1)) • (C.guide + C.z.V))) (ob p.Y) := by
  obtain ⟨x, rfl⟩ := d
  have c0 := C.pos
  have pos q : 0 ≤ K.ord C.u.V q ∧ 0 ≤ K.ord C.z.V q ∧ 0 ≤ K.ord C.guide q := ⟨C.u.nonneg q, C.z.nonneg q, C.nonneg.1 q⟩
  have mono {a b} (k : (K.sheaves reg R).Kills (K.ord a) (ob p.Y)) (l : ∀ q, K.ord a q ≤ K.ord b q) := (K.sheaves reg R).kills_mono k fun q _ => l q
  have iff j {g} (f : (K.sheaves reg R).Flat (K.ord x) (K.ord g)) (q : 0 ≤ K.ord g) : (K.sheaves reg R).Kills (K.ord ((C.all m j).V + g)) (ob p.Y) ↔
      ω (C.all m j) ≫ p.v ≫ (D.rule R).A.map (sec (K.form g).cen g p.Y) = 0 := by
    refine (K.killed_ord (by simpa using add_nonneg (C.all m j).nonneg q)).trans ?_
    rw [K.form_add (C.all m j).nonneg q, ((C.all m j).isEqn p.has.2.2).kills, ← Category.assoc, comm, Category.assoc, ← Functor.map_comp]
    exact ⟨fun e => by erw [e, Functor.map_zero, comp_zero], spans_flat reg same f p on _⟩
  suffices ∀ k n : ℕ, (K.sheaves reg R).Kills (K.ord (C.u.V + (k * C.c) • C.u.V + n • (C.guide + C.z.V))) (ob p.Y) →
      (K.sheaves reg R).Kills (K.ord (C.u.V + (n + k * (m + 1)) • (C.guide + C.z.V))) (ob p.Y) by
    refine this _ _ (mono ((iff (.inl true) (g := 0) (by simpa using .zero) (by simp)).2 ((h.1 =≫ _).trans zero_comp)) fun q => ?_)
    obtain ⟨a, b, c⟩ := pos q
    simp [all, Monomial.pow_V, show (C.u * C.z).V = _ + _ from rfl]
    nlinarith [(div_le_iff₀ c0).1 (Nat.le_ceil (m / C.c)), m.cast_nonneg (α := ℝ)]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro n kill
    let g := (k * C.c) • C.u.V + (n + 1) • (C.guide + C.z.V)
    have fl : (K.sheaves reg R).Flat (K.ord x) (K.ord g) := by
      simp only [g, map_add, map_smul, map_nsmul]; exact (f.1.smul (by positivity)).add ((f.2.2.add f.2.1).nsmul _)
    have eff : 0 ≤ K.ord g := fun q => let ⟨a, b, c⟩ := pos q; by simp [g]; positivity
    rw [show n + (k + 1) * (m + 1) = n + m + 1 + k * (m + 1) by ring]
    refine ih _ (mono ((iff (.inl false) fl eff).2 (h.2 _ fun i => (iff (.inr i) fl eff).1 ?_)) fun q => ?_)
    · have a : 0 ≤ K.ord ((C.w i).V + g) := by rw [map_add]; exact add_nonneg (C.w i).nonneg eff
      have b := C.apart.ge.trans inf_le_left
      have := (K.killed_ord (g := (C.w i).V + g + C.junk) (by rw [map_add]; exact add_nonneg a b)).1 (mono kill fun q => by
        have := C.le i q; simp [g] at this ⊢; linarith [pos q])
      rw [K.form_add a b, kills_mul] at this
      exact (K.killed_ord a).2 ((avoids_of_nil (K.noZero C.apart) ((K.liesOn_ord (C.apart.ge.trans inf_le_right)).1 on)).eq_zero this)
    · simp [all, Monomial.pow_V, show (C.u * C.z ^ m).V = _ + (C.z ^ m).V from rfl, g]; linarith [mul_nonneg m.cast_nonneg (pos q).2.2]

set_option maxHeartbeats 800000 in
theorem exists_length_le [Finite κ] (same : A.nef = K.nef) {v v'} (leg : K.IsLeg v) (leg' : K.IsLeg v') (eq : (v ⊔ 0) ⊓ (v' ⊔ 0) = Z) (d : Z ∈ Set.range K.ord) :
    ∃ b ≥ 0, ∀ m, ∃ c ≥ 0, ∀ (j : ℕ) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := K.sheaves reg R
      (∀ Y : 𝔸.Mod R, D.Has Y → T.LiesOn Z (ob Y)) → C.IsFlat T → ∀ ⦃a δ⦄, T.IsTest (T.LiesOn Z) a δ → (∀ M, T.LiesOn Z M → T.LiesOn (K.ord C.far) M → δ M = 0) →
      ∀ ⦃t t₀⦄, (D.cls R).IsTest t → (D.cls R).IsTest t₀ → (∀ Y, D.Has Y → t Y - t₀ Y ≤ |δ (ob Y)|) → ∀ ⦃X : Ops (Lift.Sym A) (Spaces R)⦄,
      letI ω := Monomial.op (K := K) (D := D) (X.e <| .frac ·)
      (∀ f g, f.1 ∈ D.charts → X.e g ≫ X.e (.frac f) = X.e (.frac f) ≫ X.e g) → (C.pow j).Holds ω m →
        D.length t X ≤ D.length t₀ X + a * (b * len (cokernel (ω (C.u ^ j))) + c * j * len (cokernel (ω (C.z ^ (C.r + 1))))) := by
  obtain ⟨b, b0, slight⟩ := exists_cones reg leg leg' eq
  obtain ⟨E, E0, bound⟩ := exists_bound Z K D reg
  obtain ⟨c, c0, slight⟩ := slight (C.z ^ (C.r + 1)).nonneg C.nonneg.2
  refine ⟨E * b, by positivity, fun m => ?_⟩
  let n := m + ⌈m / C.c⌉₊ * (m + 1)
  refine ⟨E * c * n, by positivity, fun j R _ _ _ on flat a δ test zero t t₀ h h₀ le X central holds => ?_⟩
  have a0 := test.nonneg
  have fl {u : Monomial K D} (f : (K.sheaves reg R).Flat Z (K.ord u.V)) (k : ℕ) : (K.sheaves reg R).Flat Z (K.ord (u ^ k).V) := by rw [u.pow_V, map_nsmul]; exact f.nsmul _
  refine (bound R on ((C.pow j).all m) (cond · (C.u ^ j) (C.z ^ (C.r + 1))) (c := fun i => a * cond i b (c * (n * j : ℕ)))
    (Bool.rec ⟨mul_nonneg a0 (mul_nonneg c0 (by positivity)), fl flat.2.1 _⟩ ⟨mul_nonneg a0 b0, fl flat.1 _⟩) h h₀ central fun p comm => ?_).trans_eq
    (by simp only [Fintype.sum_bool, cond, Nat.cast_mul]; ring)
  replace on := on _ p.has.2
  grw [le _ p.has.2, slight R (K.mem_div.2 d) (fl flat.2.1 _) test (fun M o k => zero M o ⟨1, by simpa⟩) (n := n * j) ⟨fl flat.1 j, Monomial.nonneg _⟩
    ⟨flat.2.2.add flat.2.1, add_nonneg C.nonneg.1 C.z.nonneg⟩ (fun q => by have := C.cover q; simp [Monomial.pow_V] at this ⊢; linarith) on
    ((K.sheaves reg R).kills_mono (holds.kills reg same ⟨fl flat.1 j, fl flat.2.1 j, (congrArg _ (map_nsmul ..)).mpr (flat.2.2.nsmul j)⟩ d p on comm) fun q _ =>
      le_of_eq (by simp [pow, Monomial.pow_V, n]; ring))]
  exact le_of_eq (by simp only [Fintype.sum_bool, cond]; ring)

end Certificate

end FormsAsCovers.Summit.Far.Wild
