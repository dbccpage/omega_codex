import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.InvariantValuation

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField
theorem combinedAuxiliaryStatement_holds : CombinedAuxiliaryStatement := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h _ _ mc K κ E _ _ _ _ _ _ _ _ _ ι j π _ _ _ _ _ lo
  classical
  obtain ⟨⟨G, hG⟩, -, -, al, -⟩ := mc.1
  obtain ⟨S, hS⟩ := lo
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := adjoin ℚ_[p] ((S ∪ G : Finset Ω) : Set Ω)
  let A := algebraicClosure F Ω
  have le : ∀ z ∈ M, z ∈ A := hG.ge.trans ((adjoin_le_iff (T := A.toSubfield.toIntermediateField fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap (A := Ω)).tower_top F))).2 fun z m =>
      A.algebraMap_mem ⟨z, subset_adjoin _ _ (Finset.mem_union_right _ m)⟩)
  have : Algebra.IsAlgebraic F Ω := ⟨fun x => ((al.1 x).ringHom_of_comp_eq ((algebraMap M Ω).codRestrict A fun z => le z z.2) (RingHom.id Ω) (RingHom.injective _) rfl).restrictScalars F⟩
  have := ProPGrothendieck.OpenSubgroupCriterionThirdCase.isGalois_of_isAlgebraic_intermediateField F
  refine ⟨F, inferInstance, inferInstance, fg_top_iff.2 (essFiniteType_iff.2 ⟨_, rfl⟩), ⟨((algebraMap (PadicAlgCl p) Ω).comp (ι.comp (algebraMap K κ))).codRestrict F fun c => ?_⟩⟩
  obtain ⟨w, hw⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F) (algebraMap _ Ω (ι (algebraMap K κ c)))).2 fun s => by
    obtain ⟨e, ⟨g, g1, g2⟩, -⟩ := hS s.toRingEquiv (fun z m => s.commutes ⟨z, subset_adjoin _ _ (Finset.mem_union_left _ m)⟩) fun c => s.commutes (algebraMap ℚ_[p] F c)
    exact (g1 _).trans (by rw [← g2, AlgEquiv.commutes]))
  exact hw ▸ w.2
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
