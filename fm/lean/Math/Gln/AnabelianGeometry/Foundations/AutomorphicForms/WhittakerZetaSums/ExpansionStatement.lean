import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.NormalisedSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def localUnitIdeleOfResidue (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) : Ide ka K :=
  ⟨Function.update 1 v (Units.mk0 (resLift v (r : PlaceResidueField ka K v)) (resLift_ne_zero v r)),
    (Set.finite_singleton v).subset fun w hw => by
      by_contra h
      simp only [Set.mem_singleton_iff] at h
      exact hw (by simp [Function.update_of_ne h])⟩

def shiftedIdeleDivisor (d : AD l ka K) (M : B.HDiv ka K) (y : Ide ka K) : B.HDiv ka K :=
  ideleDivisor₂ y + d.K0 + M

def whittakerIdeleTerm (d : AD l ka K) (M : B.HDiv ka K) (y : Ide ka K) : PadicAlgCl l :=
  if 0 ≤ shiftedIdeleDivisor d M y then d.la (shiftedIdeleDivisor d M y) * d.ψ (d.om (ideleComponentFamily y)) else 0

def ideleOfDivisorAndResidues (d : AD l ka K) (M : B.HDiv ka K) (E : B.HDiv ka K)
    (u : ∀ w : M.support, (PlaceResidueField ka K w.1)ˣ) : Ide ka K :=
  piE d.pi (E - d.K0 - M) * residueLiftIdele M.support u

def cardConstantsCongruentOne (M : B.HDiv ka K) : ℕ :=
  Nat.card {c : Kˣ // (∀ v : B.HPlace ka K, v.1.valuation (c : K) = 1) ∧
    ∀ v : B.HPlace ka K, 0 < M v → v.1.valuation ((c : K) - 1) < 1}

def localGaussSumAtPlace (d : AD l ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (v : B.HPlace ka K) :
    PadicAlgCl l :=
  ∑ᶠ r : (PlaceResidueField ka K v)ˣ, (ch (localUnitIdeleOfResidue v r) : PadicAlgCl l) *
    d.ψ (weilDifferentialLocalForm d.om d.pi d.K0 v (resLift v (r : PlaceResidueField ka K v)))

def ZetaSumUnfolding : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) →
      ∀ ch : Ide ka K →* (PadicAlgCl l)ˣ, (∀ h ∈ principalMulCongruenceIdeles ka K M, ch h = 1) → ∀ j : ℤ,
        gradedCharacterSum (principalMulCongruenceIdeles ka K M) (fun x => (ideleDivisor₂ x).deg) ch (ideleBallFunction d M) j =
          (cardConstantsCongruentOne M : PadicAlgCl l) *
            (Nat.card ka : PadicAlgCl l) ^ (-(j + (2 * d.g - 2 + M.deg))) *
            ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = j + (2 * d.g - 2 + M.deg)),
              ∑ᶠ u : (∀ w : M.support, (PlaceResidueField ka K w.1)ˣ),
                (ch (ideleOfDivisorAndResidues d M E u) : PadicAlgCl l) * whittakerIdeleTerm d M (ideleOfDivisorAndResidues d M E u)

def ResidueSumFactorization : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → RepartitionDuality → ∀ M : B.HDiv ka K, 0 ≤ M → (∀ V, M V ≤ 1) →
      ∀ ch : Ide ka K →* (PadicAlgCl l)ˣ, (∀ h ∈ principalMulCongruenceIdeles ka K M, ch h = 1) →
        ∀ E : B.HDiv ka K, 0 ≤ E →
          ∑ᶠ u : (∀ w : M.support, (PlaceResidueField ka K w.1)ˣ),
              (ch (ideleOfDivisorAndResidues d M E u) : PadicAlgCl l) * whittakerIdeleTerm d M (ideleOfDivisorAndResidues d M E u) =
            (ch (piE d.pi (-d.K0 - M)) : PadicAlgCl l) * d.la E * (ch (piE d.pi E) : PadicAlgCl l) *
              (if ∀ v ∈ HeckeConductorPlaces M.support ch, E v = 0 then 1 else 0) *
              (∏ v ∈ HeckeConductorPlaces M.support ch, localGaussSumAtPlace d ch v) *
              ∏ v ∈ M.support \ HeckeConductorPlaces M.support ch, placeWeightAtOrder v (E v)

def GaussSumLocalProduct : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K),
    d.IsAdmissibleWhittakerData → ∀ (ch : Ide ka K →* (PadicAlgCl l)ˣ) (f : Finset (B.HPlace ka K)),
      HeckeGaussSum₂ d.ψ d.om d.pi d.K0 ch f =
        (ch (piE d.pi (-d.K0 - fD f)) : PadicAlgCl l) * ∏ v ∈ f, localGaussSumAtPlace d ch v

end FunctionFieldLFunctionRoots
end G
end PadicSections
