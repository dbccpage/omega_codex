import Gln.ForMathlib.NumberField.Prime.Large
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.Basic
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP Module Filter LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {κ : Type} {a : κ → DigitProfile} {s : ℝ≥0}

variable (L : Type) [Field L]

structure SplittingHoms (R κ : Type) [CommRing R] where
  hom : R →+* κ → 𝓞 L
  surjective : ∀ (v : PadicPoint (𝓞 L)) (n : ℕ), Surjective (v.toZModPow n ∘ hom ·)

variable {L}

namespace SplittingHoms

def galois [NumberField L] : SplittingHoms L (𝓞 L) Gal(L/ℚ) where
  hom := .pi (MulSemiringAction.toRingHom _ _)
  surjective v n := v.surjective_toZModPow_smul fun _ => n

variable (L) in
def intCoordinates (ι : Type) : SplittingHoms L (ι → ℤ) ι where
  hom := (Int.castRingHom _).compLeft ι
  surjective v n := (ZMod.ringHom_surjective ((v.toZModPow n).comp (Int.castRingHom _))).comp_left

def pi {R : Type} [CommRing R] (S : SplittingHoms L R κ) (ι : Type) :
    SplittingHoms L (ι → R) (ι × κ) where
  hom := .pi fun k => (Pi.evalRingHom _ k.2).comp (S.hom.comp (Pi.evalRingHom _ k.1))
  surjective v n z := by
    choose x hx using fun i => S.surjective v n fun s => z (i, s)
    exact ⟨x, funext fun k => congrFun (hx k.1) k.2⟩

def prod {R : Type} [CommRing R] (S : SplittingHoms L R κ) : SplittingHoms L (R × R) (κ ⊕ κ) where
  hom := (RingEquiv.sumArrowEquivProdArrow ..).symm.toRingHom.comp (S.hom.prodMap S.hom)
  surjective v n z := by
    choose x hx using S.surjective v n
    exact ⟨(x (z ∘ .inl), x (z ∘ .inr)), funext (Sum.rec (congrFun (hx _)) (congrFun (hx _)))⟩

variable {Λ : Type} [CommRing Λ] (C : SplittingHoms L Λ κ) [Fintype κ] [NumberField L]
    (X : FiltrationCone L)

def digitPoint (a : κ → DigitProfile) (V : SampleSpace → Λ) : X := X.digitPoint a (C.hom ∘ V)

variable {C X} {V : SampleSpace → Λ}

instance {a} : IsCentered (C.digitPoint X a V) := inferInstanceAs (IsCentered (X.digitPoint ..))

theorem dependsOnVar_digitPoint : DependsOnVar (C.digitPoint X a V) V :=
  FiltrationCone.dependsOnVar_digitPoint.mono (.comp_left .rfl _)

theorem isFinitelySupported_digitPoint (hV : IsLocal V) :
    IsFinitelySupported (C.digitPoint X a V) :=
  dependsOnVar_digitPoint.isFinitelySupported hV

theorem digitPoint_zero : C.digitPoint X 0 V = 0 := X.digitPoint_zero

theorem digitPoint_smul : C.digitPoint X (s • a) V = s • C.digitPoint X a V := X.digitPoint_smul _

end SplittingHoms

end FiltrationCone
