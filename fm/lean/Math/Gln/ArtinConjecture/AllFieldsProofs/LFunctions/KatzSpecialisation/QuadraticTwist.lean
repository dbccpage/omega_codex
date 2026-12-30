import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.QuadraticTwistRepresentation
open ArtinSoluble

theorem smooth {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (ω : G →ₜ* ℤ_[p]ˣ)
    (h : ∀ g, ω g ^ 2 = 1) : IsLocallyConstant ω := by
  have := (Set.toFinite ({1, -1} : Set ℤ_[p]ˣ)).to_subtype
  exact (IsLocallyConstant.of_discrete (X := ({1, -1} : Set ℤ_[p]ˣ)) Subtype.val).comp_continuous
    (ω.continuous.subtype_mk fun g => (Units.inv_eq_self_iff _).mp
      (inv_eq_of_mul_eq_one_left ((sq _).symm.trans (h g))))

end ArtinAllFieldsLemmas.QuadraticTwistRepresentation

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Iwasawa MatRep in
theorem ArtinAllFieldsProofs.C.Spec.twistRep_holds : ArtinAllFieldsProofs.C.Spec.TwistRep := by
  unfold ArtinAllFieldsProofs.C.Spec.TwistRep
  intro p _ K S W _ _ _ _ ω hS h2 un
  refine (isRep_universalChar W hS).twist (.of_isLocallyConstant ((ArtinAllFieldsLemmas.QuadraticTwistRepresentation.smooth ω h2).comp
    fun u => algebraMap W (Iwasawa W (Cl K.toSubgroup S)) (algebraMap ℤ_[p] W u))) fun g ⟨w, a, b⟩ => ?_
  simp [un w a g b]
