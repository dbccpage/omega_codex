import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerInclusion

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData

def ExistsGaussRingWithResidueMap : Prop :=
  ∀ (F : Type) [Field F] (u : ValuationSubring F),
    ∃ (Ot : ValuationSubring (RatFunc F)) (ρ : Ot →+* RatFunc (IsLocalRing.ResidueField u)),
      (∀ f : Polynomial F, algebraMap (Polynomial F) (RatFunc F) f ∈ Ot ↔ ∀ m, f.coeff m ∈ u) ∧
      (∀ x ∈ IsLocalRing.maximalIdeal Ot, ρ x = 0) ∧
      (∀ (c : F) (hc : c ∈ u) (h : algebraMap F (RatFunc F) c ∈ Ot),
        ρ ⟨_, h⟩ = algebraMap _ (RatFunc (IsLocalRing.ResidueField u)) (IsLocalRing.residue u ⟨c, hc⟩)) ∧
      (∀ h : (RatFunc.X : RatFunc F) ∈ Ot, ρ ⟨_, h⟩ = RatFunc.X)

def ResidueMapExtendsToClosedField : Prop :=
  ∀ (L M Ω : Type) [Field L] [Field M] [Field Ω] [Algebra L M] [Algebra.IsAlgebraic L M]
    [IsAlgClosed Ω] (Ot : ValuationSubring L) (ρ : Ot →+* Ω),
    (∀ x ∈ IsLocalRing.maximalIdeal Ot, ρ x = 0) →
    ∀ (w : ValuationSubring M), w.comap (algebraMap L M) = Ot →
      ∃ j : IsLocalRing.ResidueField w →+* Ω, ∀ (f : L) (hf : f ∈ Ot) (h : algebraMap L M f ∈ w),
        j (IsLocalRing.residue w ⟨_, h⟩) = ρ ⟨f, hf⟩

theorem existsGaussData_of (hO : ExistsGaussRingWithResidueMap) (hJ : ResidueMapExtendsToClosedField) : ExistsGaussData := by
  intro K _ p l n a u _ _ _ _
  obtain ⟨Ot, ρ, hg, hm, hc, hX⟩ := hO (HE.Cl K) u
  obtain ⟨w, hw⟩ := PlacesAboveRestriction.exists_over (F := RatFunc (HE.Cl K)) (F' := MarkedLineTower l a) Ot
  let ρ' : Ot →+* AlgebraicClosure (RatFunc (ClosureResidueField u)) := (algebraMap _ _).comp ρ
  have hm' : ∀ x ∈ IsLocalRing.maximalIdeal Ot, ρ' x = 0 := fun x hx => by
    simp [ρ', hm x hx]
  obtain ⟨j, hj⟩ := hJ (RatFunc (HE.Cl K)) (MarkedLineTower l a) (AlgebraicClosure (RatFunc (ClosureResidueField u))) Ot ρ' hm' w hw
  have memO : ∀ f : RatFunc (HE.Cl K), algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f ∈ w → f ∈ Ot :=
    fun f h => by rw [← hw]; exact h
  refine ⟨⟨Ot, hg, w, hw, j, ?_, ?_⟩⟩
  · intro c hcu h
    have h0 : algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c ∈ Ot := memO _ h
    refine (hj _ h0 h).trans ?_
    simp only [ρ', RingHom.comp_apply]
    rw [hc c hcu h0]
    rfl
  · intro h
    have h0 : (RatFunc.X : RatFunc (HE.Cl K)) ∈ Ot := memO _ h
    refine (hj _ h0 h).trans ?_
    simp only [ρ', RingHom.comp_apply]
    rw [hX h0]

end G
end PadicSections
