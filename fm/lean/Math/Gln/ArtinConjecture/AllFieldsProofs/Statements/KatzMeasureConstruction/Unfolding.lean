import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

abbrev principalIdele (K : Type) [Field K] [NumberField K] : Kˣ →* (FiniteAdeles₆ K)ˣ := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom

def HeadUnfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (U : Subgroup (FiniteAdeles₆ K)ˣ) (A : Set (FiniteAdeles₆ K)ˣ),
    Set.BijOn (fun a : (FiniteAdeles₆ K)ˣ => (QuotientGroup.mk a : (FiniteAdeles₆ K)ˣ ⧸ ((principalIdele K).range ⊔ U))) A Set.univ →
    ∃ f : (Σ _a : A, Kˣ ⧸ U.comap (principalIdele K)) → (FiniteAdeles₆ K)ˣ ⧸ U, Function.Bijective f ∧
      ∀ (a : A) (l : Kˣ), f ⟨a, QuotientGroup.mk l⟩ = QuotientGroup.mk (principalIdele K l * (a : (FiniteAdeles₆ K)ˣ)⁻¹)

end ArtinAllFieldsProofs.Z.X
