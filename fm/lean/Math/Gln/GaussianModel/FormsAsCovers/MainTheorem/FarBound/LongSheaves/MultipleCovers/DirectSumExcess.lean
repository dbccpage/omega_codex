import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Excess

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open CategoryTheory Limits RamanujanBound Finset GenericFibreTheory.Rational _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Grand.Variety (Consts Serves)
open Words (Pair Case System typeOf)
open Lift.Worlds hiding hom
open scoped FormsAsCovers.Summit.Far.Lift

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {A G ι N : Type} {V V' : Values} {C : NNReal} (f : Lift.Worlds.Family A C) {X Y : RamanujanBound.Ops A (Spaces V.R)}

def jointType (a : G → (X ⟶ X)) : System (A ⊕ G) → ℝ := typeOf (X := X.obj) (Sum.elim X.e fun g => (a g).f)

theorem lifted_of_type {Y : RamanujanBound.Ops A (Spaces V'.R)} {a : G → (X ⟶ X)} {b : G → (Y ⟶ Y)} (h : jointType a = jointType b) :
    Lift.Worlds.lifted (f.limit.c V) a = Lift.Worlds.lifted (f.limit.c V') b :=
  (f.lifted_eq (s := 1) ((eventually_conj (s := 1) (s' := 1) (congrArg _ h)).mono fun _ ⟨e, k⟩ =>
    ⟨⟨⟨e.hom, (k <| .inl ·)⟩, ⟨e.inv, fun s => e.eq_inv_comp.2 ((Category.assoc ..).symm.trans (e.comp_inv_eq.2 (k (.inl s)).symm))⟩,
      RamanujanBound.Ops.hom_ext e.hom_inv_id, RamanujanBound.Ops.hom_ext e.inv_hom_id⟩, fun g => RamanujanBound.Ops.hom_ext (k (.inr g))⟩)).trans (one_smul ..)

theorem jointType_biprod (a : G → (X ⟶ X)) (b : G → (Y ⟶ Y)) : jointType (fun g => biprod.map (a g) (b g)) = jointType a + jointType b := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (RamanujanBound.Ops.forget A (Spaces V.R))
  refine (typeOf_congr ((RamanujanBound.Ops.forget A _).mapBiprod X Y) fun g => ?_).trans (typeOf_biprod ..)
  apply biprod.hom_ext <;> simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_fst, biprod.map_snd, biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  · exact g.rec (biprod.fst : X ⊞ Y ⟶ _).comm fun g => congrArg (·.f) (biprod.map_fst (a g) (b g))
  exact g.rec (biprod.snd : X ⊞ Y ⟶ _).comm fun g => congrArg (·.f) (biprod.map_snd (a g) (b g))

theorem lifted_biprod {D : Type*} [Category D] [Abelian D] [Linear ℚ D] {c : D → ℝ} (h : Lift.IsSylvester c) {X Y : D} (a : G → (X ⟶ X)) (b : G → (Y ⟶ Y)) :
    Lift.Worlds.lifted c (fun g => biprod.map (a g) (b g)) = Lift.Worlds.lifted c a + Lift.Worlds.lifted c b := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  have := l.1; have := preservesBinaryBiproducts_of_preservesBiproducts H
  simp only [← typeOf_lifts l]
  exact (typeOf_congr (H.mapBiprod X Y) fun g => by
    apply biprod.hom_ext <;> simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_fst, biprod.map_snd, biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc,
      biprod.lift_snd_assoc, ← H.map_comp]).trans (typeOf_biprod ..)

theorem lifted_image {D : Type*} [Category D] [Abelian D] [Linear ℚ D] {c : D → ℝ} (h : Lift.IsSylvester c) {X : D} (a : G → (X ⟶ X)) (y) :
    Lift.Worlds.lifted c a (.image y) = c X - c (cokernel (Hall.act (poly a) y)) := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  have := l.1
  rw [← typeOf_lifts l, typeOf_image, ← l.rank, map_act]

theorem lifted_sum [Fintype ι] [Nonempty ι] {Y : ι → RamanujanBound.Ops A (Spaces V'.R)} {a : G → (X ⟶ X)} {b : ∀ i, G → (Y i ⟶ Y i)} (h : jointType a = ∑ i, jointType (b i)) :
    Lift.Worlds.lifted (f.limit.c V) a = ∑ i, Lift.Worlds.lifted (f.limit.c V') (b i) := by
  have key (s : Finset ι) (some : s.Nonempty) : ∃ (S : RamanujanBound.Ops A (Spaces V'.R)) (c : G → (S ⟶ S)), jointType c = ∑ i ∈ s, jointType (b i) ∧
      Lift.Worlds.lifted (f.limit.c V') c = ∑ i ∈ s, Lift.Worlds.lifted (f.limit.c V') (b i) := by
    induction some using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨_, b i, by simp⟩
    | cons i s _ _ ih =>
      obtain ⟨S, c, x, y⟩ := ih
      exact ⟨_, fun g => biprod.map (b i g) (c g), by rw [jointType_biprod, x, sum_cons], by rw [lifted_biprod (f.limit.2 V'), y, sum_cons]⟩
  obtain ⟨S, c, x, y⟩ := key _ univ_nonempty
  exact (lifted_of_type f (h.trans x.symm)).trans y

variable [AddCommGroup N] [Module V.R N]

theorem type_pairs (W : Pair N V) (ω : A → Module.End V.R N) (σ : G → Module.End V.R N) :
    typeOf (X := spaceOf W) (Sum.elim (onPairs W W <| ω ·) (onPairs W W <| σ ·)) = (W.ops (Sum.elim ω σ)).type := by
  rw [← typeOf_spaces, ← spaces_ops]; exact congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

end

variable {G R S N : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring R] [SetLike S R] [AddSubgroupClass S R] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Language.Rich 𝔸} {V : Values} [AddCommGroup N] [Module V.R N]

def Lifted (p : Lift.Worlds.Part A) (W : Pair N V) (ω : Lift.Sym A → Module.End V.R N) (y : Bool → Module.End V.R N) (x : ℝ) : Prop :=
  letI X := RamanujanBound.Ops.mk (spaceOf W) (onPairs W W <| ω ·)
  ∃ u : Bool → (X ⟶ X), (∀ b, Sends W W (y b) ∧ (u b).f = onPairs W W (y b)) ∧ x = p.family.limit.c V (cokernel (u false)) - p.family.limit.c V (cokernel (biproduct.desc u))

set_option maxHeartbeats 800000 in
theorem excess_sum {K Φ B J I E κ ι : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] [Fintype κ] [Fintype ι] [Nonempty ι] {Q} {Y : Case K Φ (Lift.Sym A) B J I E Q}
    {p : κ → Lift.Worlds.Part A} {w : κ → B → ℤ} {part o} (count : Q.Countable) (rule : Y.R = ruleOf p w) (one : Y.F.letter (.inl o) = 1)
    (bits : ∀ k a, weight w part k a = 0 ∨ weight w part k a = 1) {W : ι → Pair N V} {ω : Lift.Sym A → Module.End V.R N} {σ : J ⊕ I ⊕ E → Module.End V.R N}
    (keeps : ∀ g i, Sum.elim ω σ g ∈ (W i).ring) (comm : ∀ g s, Commute (σ g) (ω s))
    (type : ((wordOf Y).ops (Sum.elim (fun s => Y.P.φ (QuaternionForms.move Y.F.J (Y.F.arrow s))) (symbols Y))).type = ∑ i, ((W i).ops (Sum.elim ω σ)).type)
    (y : Bool → FreeRing (J ⊕ I ⊕ E)) : ∃ x : ι → κ → ℝ, (∀ i k, Lifted (p k) (W i) ω (FreeRing.lift σ <| y ·) (x i k)) ∧
      ∀ a, Y.excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)) a = ∑ k, weight w part k a * ∑ i, x i k := by
  have sends g i : Sends (W i) (W i) (Sum.elim ω σ g) := ⟨(keeps g i).1, (keeps g i).2⟩
  let X i := RamanujanBound.Ops.mk (spaceOf (W i)) (onPairs (W i) (W i) <| ω ·)
  let b i g : X i ⟶ X i := ⟨onPairs _ _ (σ g), fun s =>
    ((sends (.inl s) i).comp_eq (sends (.inr g) i)).trans ((congrArg _ (comm g s).eq).trans ((sends (.inr g) i).comp_eq (sends (.inl s) i)).symm)⟩
  have same : jointType (onPencil Y) = ∑ i, jointType (b i) := .trans (congrArg (typeOf (X := spaceOf (wordOf Y))) (congrArg₂ Sum.elim
    (spaces_ops (wordOf Y) _).symm (funext fun g => (onPencil_eq Y count g).2))) ((type_pairs ..).trans (type.trans (sum_congr rfl fun i _ => (type_pairs ..).symm)))
  refine ⟨_, fun i k => ⟨fun c => Hall.act (poly (b i)) (y c), fun c => poly_onPairs (a := b i) (fun g => ⟨sends (.inr g) i, rfl⟩) (y c), rfl⟩, fun a => ?_⟩
  refine (excess_eq rule one bits y a).trans (sum_congr rfl fun k _ => congrArg _ ?_)
  have sum := lifted_sum (p k).family same
  have := congr($sum (joined y) - $sum (.image (y false)))
  simpa only [Finset.sum_apply, ← sum_sub_distrib, lifted_joined ((p k).family.limit.2 _), lifted_image ((p k).family.limit.2 _), sub_sub_sub_cancel_left] using this

end FormsAsCovers.Summit.Far.Double
