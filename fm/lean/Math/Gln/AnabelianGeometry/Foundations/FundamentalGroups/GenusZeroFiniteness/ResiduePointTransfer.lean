import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

def PointMovesAlongIso : Prop :=
  ∀ (l : ℕ) (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin 3 → (Fin0.Tpi K l).ker) (c' : Fin 3 → π.ker) (Ps : Fin0.TripodPairGroup K l ≃ₜ* E),
    (∀ e, π (Ps e) = Fin0.Tpi K l e) →
    (∃ f : π.ker, Ps (c ⟨0, by omega⟩ : Fin0.TripodPairGroup K l) = f * c' ⟨0, by omega⟩ * f⁻¹) →
    (∀ i, ∃ f : π.ker, (fun x : (Fin0.Tpi K l).ker => Ps (x : Fin0.TripodPairGroup K l)) ''
        (GenusZeroNumberField.KernelMarkedClosure (Fin0.Tpi K l).ker c i : Set (Fin0.Tpi K l).ker) =
      (fun x : π.ker => (f : E) * x * (f : E)⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c' i : Set π.ker)) →
  ∀ (sec : HE.GK K →* E) (u : ValuationSubring (HE.Cl K)),
    Fin0.PtAt l π c' sec u → Fin0.PtAt l (Fin0.Tpi K l) c (Ps.symm.toMulEquiv.toMonoidHom.comp sec) u

def TripodSectionKeepsPoint : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ c : Fin 3 → (Fin0.Tpi K l).ker, CuspsGenerateInertia l (GenusZeroFrobeniusCriterion.a3 K) c → GenusZeroNumberField.Keeps (Fin0.Tpi K l) c →
  ∀ sec : HE.GK K →* Fin0.TripodPairGroup K l, Continuous sec → (∀ g, Fin0.Tpi K l (sec g) = g) →
    SecGH.UnrSec (Fin0.Tpi K l) S sec →
  ∀ (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → HE.below u ∉ S → Fin0.PtAt l (Fin0.Tpi K l) c sec u →
  ∀ (p : ℕ) (g : HE.GK K), p.Prime → HE.Fr p g u 1 →
    ∃ V x, Fin0.IsOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (sec g) V

end G
end PadicSections
