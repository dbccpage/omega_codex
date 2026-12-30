import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionHomotopyEquivalence.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionNullHomotopy.SmallerSupport
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionNullHomotopy.NegligibleFamilyElement
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

namespace Num

def Negligible (y : Datum N A S) (B : Blk N M D.K) (I : S.Fam N) : Prop :=
  ∃ a ∈ S.U, D.IsUnitAt B.V a ∧ IsUnit (∏ i, (y.δ i (S.part {v | i ∈ I v ∧ ¬ B.Has (D.pl v 0) i} a) : A) - 1)

def ordinaryRestriction (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S) (𝒜 𝒜' : ℕ → Set (Pos D.K)) : D.patchedFlagComplex x 𝒜 y ⟶ D.patchedFlagComplex x 𝒜' y :=
  (patchingFunctor x).map fun _ => Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id)

variable {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} {𝒜 𝒜' : ℕ → Set (Pos D.K)} (le : 𝒜' ≤ 𝒜)
  (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m) ∧ D.X.IsSupp (D.lev S m) (𝒜' m))
include le su

theorem carries_ores_operator : Carries (D.ordinaryRestriction x y 𝒜 𝒜') (fun T => D.patchedOperatorEnd x 𝒜 T y) fun T => D.patchedOperatorEnd x 𝒜' T y := fun T => by
  refine ((patchingFunctor x).map_comp _ _).symm.trans (Eq.trans (congrArg (patchingFunctor x).map ?_) ((patchingFunctor x).map_comp _ _))
  funext i
  change (T i).on _ _ ≫ Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id) = Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id) ≫ (T i).on _ _
  have e : locOp (N := N) (D.lev S i.2) (fun f : GA D.K N → R i.1 => f 1) = id := by ext; simp [locOp]
  rw [Oper.on, Oper.on, dif_pos (su i.2).1, dif_pos (su i.2).2]
  refine ((T i).2 ⟨_, _, _, (su i.2).1⟩ ⟨_, _, _, (su i.2).2⟩ _ ⟨fun f => f 1, ?_, ?_⟩).symm
  · rw [e]
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
      fun _ _ _ h => h, fun s _ f _ h => Ch.mem_vanish.2 fun y m => by
        rw [List.map_id] at m
        exact Ch.mem_vanish.1 h y fun F sh => (m F sh).imp_right (.imp_right (le i.2 ·))⟩
  · simp only [locMap, e]; rfl

variable (ok : y.Ok) (ae : FactorsThroughGerm x) (full : S.Full)
include ok ae full

theorem isHomotopyEquivalence_ores_of_isUnit_sub_one (ng : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ I ∈ 𝒜 m \ 𝒜' m, IsFamily N I →
    ∃ a ∈ S.U, IsUnit (x (∏ i, (y.δ i (S.torusElementOfFamily (D.fam N S m I) a i) : StageRingProduct R)) - 1)) : IsHomotopyEquivalence (D.ordinaryRestriction x y 𝒜 𝒜') := by
  have k := ArtinAllFieldsProofs.RestrictionHomotopyEquivalence.isHomotopyEquivalence_restriction D le su ok ae full ng
  unfold ordinaryRestriction patchedFlagComplex
  with_reducible exact k

end ArtinAllFields.EF.Sh.Num
