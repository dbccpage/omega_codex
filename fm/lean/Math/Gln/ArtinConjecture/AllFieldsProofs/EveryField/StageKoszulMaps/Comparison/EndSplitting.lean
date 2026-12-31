import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.QuotientConditions
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.StageFunctors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}

theorem isSplit_of_hasBlockLattices [IsSt p R] (B : Blk n M K) (pos : n ≠ 0) (le : B.V ⊆ S) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (h : IsChar p S δ)
    {V : Rep.{0} R (GroupTimesTorus n M K)} (lv : IsSmoothOfLevel S B V) (fr : Module.Free R V) : ArtinAllFields.CyclicPatchedModules.IsSplit (chainBoundarySequence X S B δ V).incl (chainBoundarySequence X S B δ V).proj := by
  obtain ⟨-, -, s₃⟩ := isSum X le h pos
  refine PatchedFunctors.isSplit_of fun k => .of Subtype.val_injective (LinearMap.exact_subtype_ker_map _) ?_
  have su : Function.Surjective (((highChainRestriction X S B δ).app V).f k).hom := PatchedFunctors.res_surjective X _ (allow_le X S (Set.subset_univ _)) V k
  obtain ⟨_, b, -⟩ := s₃ {true} k
  have := Module.Free.of_equiv (b V lv).symm
  exact Module.projective_lifting_property _ _ su

theorem operator_comm_sqn_proj (B : Blk n M K) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (lev : IsLev p S) (T : Oper (n + 1) R X S) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    (T.nat _ _).app V ≫ (chainBoundarySequence X S B δ V).proj = (chainBoundarySequence X S B δ V).proj ≫ (T.nat _ _).app V :=
  PatchedFunctors.op_proj X B δ lev T V

end ArtinAllFieldsProofs.StageKoszulMapReduction
