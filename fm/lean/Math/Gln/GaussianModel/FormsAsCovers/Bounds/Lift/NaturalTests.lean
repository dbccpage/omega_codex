import Gln.GaussianModel.FormsAsCovers.Bounds.Lift.Defs
import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria
import Gln.GaussianModel.Ramanujan.Module.Defs

noncomputable section
namespace FormsAsCovers.Bound.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Real Grand

def liftRank {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (σ : Stability D) (Q : D → Prop) (t : D → ℝ) {M N : D} (f : M ⟶ N) : ℝ :=
  sInf {x | ∃ (A B : D) (i : A ⟶ M) (p : M ⟶ B), IsTri i p ∧ i ≫ f = 0 ∧ Q B ∧ σ.Between (-(π / 4)) (3 * π / 4) A ∧
    σ.Between (-(π / 4)) (3 * π / 4) B ∧ x = σ.proj 0 B + t B}

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (e : ∀ C : LenCat ℚ, Enlargement C) {C : LenCat ℚ}

def complex {M : GrMod 𝒜 C} (h : GoodFrom 𝔸 M 0) : 𝔸.Mod (e C).R :=
  ⟨(𝔸.of _).obj (M.map (e C).F), GradedComplexes.fin_of_good (g := 0) fun n => ⟨good_transfer h _ n, by simp [(e C).elen_obj]⟩⟩

variable {𝔸} in
def complexMap {M N : GrMod 𝒜 C} (m : GoodFrom 𝔸 M 0) (n : GoodFrom 𝔸 N 0) (f : M ⟶ N) : complex 𝔸 e m ⟶ complex 𝔸 e n :=
  ObjectProperty.homMk ((𝔸.of _).map ((GrMod.mapCoefficientsFunctor 𝒜 (e C).F).map f))

structure Test where
  nil : Finset (Axes.Form 𝒜)
  unit : Set (Axes.Form 𝒜)
  t (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : 𝔸.Mod R → ℝ

namespace Test
variable {𝔸} (T T' : Test 𝔸)

def Dom {R : Type} [Ring R] [BigLength R] (E : 𝔸.Mod R) : Prop := (∀ y ∈ T.nil, Large.Nil y E.obj) ∧ ∀ z ∈ T.unit, IsIso (E.obj.times z.cen z.g)

structure Deep (b : ℕ) (M : GrMod 𝒜 C) : Prop where
  good : GoodFrom 𝔸 M 0
  nil : ∀ y ∈ T.nil, ∀ a a', M.act a a' (y.x ^ b) = 0
  unit : ∀ z ∈ T.unit, Inverts z.g z.x M

structure Bounded (a : ℝ) : Prop where
  additive (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {E F K : 𝔸.Mod R} : IsExt E F K → T.Dom E → T.Dom K → T.t R F = T.t R E + T.t R K
  le (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} : T.Dom E → |T.t R E| ≤ a * ‖E‖

def Agrees (η : ℝ) : Prop := ∀ ⦃P : Type 1⦄ ⦃I : Type⦄ [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] ⦃l : Filter I⦄ ⦃V W : I → View P⦄,
  Alike l V W → ∀ ⦃b⦄ ⦃M : GrMod 𝒜 P⦄ (m : ∀ i, T.Deep b (M.map (V i).F)) (m' : ∀ i, T'.Deep b (M.map (W i).F)), ∀ ε > 0, ∀ᶠ i in l,
    |(V i).c * T.t _ (complex 𝔸 e (m i).good) - (W i).c * T'.t _ (complex 𝔸 e (m' i).good)| ≤ η * ((W i).c * ‖complex 𝔸 e (m' i).good‖) + ε

variable (σ : ∀ C, Stability (𝔸.Mod (e C).R))

def rank {P : Type 1} [Category.{0} P] [Preadditive P] (V : View P) {b} {M N : GrMod 𝒜 P} (f : M ⟶ N) (m : T.Deep b (M.map V.F))
    (n : T.Deep b (N.map V.F)) : ℝ := V.c * liftRank (σ V.C) T.Dom (T.t _) (complexMap e m.good n.good ((GrMod.mapCoefficientsFunctor 𝒜 V.F).map f))

def LiftsAgree (η : ℝ) : Prop := ∀ ⦃P : Type 1⦄ ⦃I : Type⦄ [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] ⦃l : Filter I⦄ ⦃V W : I → View P⦄,
  Alike l V W → ∀ ⦃b⦄ (M : Fin 3 → GrMod 𝒜 P) (f : M 0 ⟶ M 1) (g : M 1 ⟶ M 2) (m : ∀ i k, T.Deep b ((M k).map (V i).F))
    (m' : ∀ i k, T'.Deep b ((M k).map (W i).F)), ∀ ε > 0, ∀ᶠ i in l,
      |T.rank e σ (V i) f (m i 0) (m i 1) - T.rank e σ (V i) (f ≫ g) (m i 0) (m i 2) -
        (T'.rank e σ (W i) f (m' i 0) (m' i 1) - T'.rank e σ (W i) (f ≫ g) (m' i 0) (m' i 2))| ≤
          η * ((W i).c * ‖Descent.cone (complexMap e (m' i 1).good (m' i 2).good ((GrMod.mapCoefficientsFunctor 𝒜 (W i).F).map g))‖) + ε

end Test
end FormsAsCovers.Bound.Lift
