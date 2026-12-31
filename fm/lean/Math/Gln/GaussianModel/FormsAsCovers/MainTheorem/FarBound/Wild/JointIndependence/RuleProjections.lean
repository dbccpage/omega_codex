import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.QuotientContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.LiftIndependence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Lift.Worlds

open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout typeOf System keep Alike)
open scoped NNReal

section
variable {A B G : Type} [Fintype B] [DecidableEq B] {C : ℝ≥0} {V : Values} (L : Layout G A B) (m : ℕ) (X : Words.Ops G V) {f f' : B → Family A C} {π : Fin 3 ↪ B}

def projections (k b : B) : ℤ := if k = b then 1 else 0

open Classical in
abbrev untagged : Layout G A B := ⟨L.arr, fun m g => if L.tag m g = 0 then 0 else 1, fun m j a => by rw [L.tag_arrow]; split_ifs <;> simp_all⟩

abbrev partOf (f : Family A C) := ((rule (fun _ : Unit => f) (0 : Unit → B → ℤ)).stage (untagged L) m X).word () X.op ((untagged L).tag m)

def IsPlain : Prop := ∀ m g, L.tag m g = 0 ∨ L.tag m g = 1 ∨ ∃ b, L.tag m g = .of b

variable {L m X}

theorem mask_word {ι H : Type} {X : ι → Words.Ops A V} (s : Words.Stage .univ B X) (i ω tag) (S : Set H) : (s.word i ω tag).mask S = s.word i ω (S.indicator tag) :=
  congrArg (Words.Ops.mk _) (funext fun g => by by_cases m : g ∈ S <;> simp [m])

theorem part_type (f : Family A C) (S p) : letI P := X.comap (L.arr m); (partOf L m X f).type (.subst p (keep S)) =
    lifted (f.limit.c V) (fun g => FreeRing.lift (0 : B → ℤ) (S.indicator ((untagged L).tag m) g) • hom P P (X.op g)) p := by
  have h := Words.Rule.isLift_stage (L := untagged L) (m := m) (X := X) (rule (fun _ : Unit => f) (0 : Unit → B → ℤ))
  rw [← Words.Ops.type_mask, partOf, mask_word, h, wordType, Fintype.sum_unique]
  dsimp only [Pi.zero_apply]

theorem rule_cuts (plain : IsPlain L) (v : L.Valid X) (f : B → Family A C) : (rule f projections).Cuts L m X fun b => ⟨_, partOf L m X (f b)⟩ := by
  have u : (untagged L).Valid X := fun m g n => v m g (n <| ite_eq_left ·)
  have key (R : Words.Rule A B) : letI Y := (R.stage (untagged L) m X).word () X.op ((untagged L).tag m)
      L.Valid Y ∧ ∀ ⦃a⦄, a ∈ Orders.polys {g | L.tag m g ≠ 0} → X.act a = 0 → Y.act a = 0 := 
    ⟨fun k g n => u.word (R.stage (untagged L) m X) (i := ()) (m := m) rfl k g (by simp [n]), fun a mem z =>
    ((R.stage (untagged L) m X).act_eq (i := ()) (ω := X.op) (fun g (n : L.tag m g ≠ 0) => ⟨v.isHom_comap (X := X.comap (L.arr m)) rfl n, by simp [n]⟩) mem).2.trans
      ((congrArg _ z).trans (Words.Stage.map_zero ..))⟩
  refine ⟨fun b => (key (rule (fun _ : Unit => f b) 0)).1, fun b => (key (rule (fun _ : Unit => f b) 0)).2, fun p => ?_⟩
  rw [rule_type, wordType, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => .trans (congrArg (lifted _ · p) (funext fun g => congrArg (fun n : ℤ => n • _) ?_)) (part_type (f b) (L.actOn m b) p).symm
  obtain e | e | ⟨k, e⟩ := plain m g <;> simp [Set.indicator, Layout.actOn, untagged, e, projections, FreeRing.of_injective.eq_iff, eq_comm (a := b), apply_ite (FreeRing.lift _)]

theorem part_onto {f g : Family A C} (h : f.Below g) : Onto .univ 0 (partOf L m X g).type (partOf L m X f).type := rule_onto _ _ 0 (fun _ : Unit => h) (untagged L) m X

theorem rule_raises (plain : IsPlain L) (same : ∀ c ≠ 2, f (π c) = f' (π c)) (le : (f (π 0)).Below (f (π 2))) : (rule f projections).Raises L (rule f' projections) π :=
  fun m _ X v => ⟨_, _, rule_cuts plain v f, rule_cuts plain v f', fun c n => congrArg (partOf L m X · |>.type) (same c n), part_onto le⟩

theorem rule_main (plain : IsPlain L) (same : ∀ c ≠ 2, f (π c) = f' (π c)) : (rule f projections).Agrees L (L.main π) m (rule f' projections) :=
  Words.Rule.agrees fun _ X v => ⟨_, _, rule_cuts plain v f, rule_cuts plain v f', fun c n => congrArg (partOf L m X · |>.type) (same c n)⟩

theorem lifted_image (f : Family A C) {X : Ops A (Spaces V.R)} (ω : G → (X ⟶ X)) (y) : lifted (f.c V) ω (.image y) = f.c V X - f.c V (cokernel (Hall.act (poly ω) y)) := by
  obtain ⟨_, H, h⟩ := (f.2 V).exists_lift
  have := h.additive
  rw [← typeOf_lifts h, typeOf_image, poly_map, ← h.rank]; rfl

omit [Fintype B] [DecidableEq B] in
variable (L m) in
theorem exists_end (w : B → ℤ) (y : FreeRing G) : ∃ z, ∀ ⦃V⦄ ⦃X : Words.Ops G V⦄, L.Valid X → letI P := X.comap (L.arr m)
    (Hall.act (poly fun g => FreeRing.lift w (L.tag m g) • hom P P (X.op g)) y).f = Hall.act (poly X.spaces.e) z := by
  refine ⟨FreeRing.lift (fun g => FreeRing.lift w (L.tag m g) • .of g) y, fun V X v => ?_⟩
  induction y with
  | neg_one => simp only [map_neg, map_one, Hall.act_one]; rfl
  | of g =>
    rw [poly_of, FreeRing.lift_of, map_zsmul, poly_of]
    by_cases e : L.tag m g = 0
    · simp only [e, map_zero, zero_smul]; rfl
    rw [hom_eq (v.isHom_comap (X := X.comap (L.arr m)) rfl e)]; rfl
  | add _ _ p q => simp only [map_add, ← p, ← q]; rfl
  | mul _ _ p q => rw [map_mul (FreeRing.lift _), ← Hall.act_comp, ← Hall.act_comp, ← p, ← q]; rfl

end

end FormsAsCovers.Summit.Far.Lift.Worlds
