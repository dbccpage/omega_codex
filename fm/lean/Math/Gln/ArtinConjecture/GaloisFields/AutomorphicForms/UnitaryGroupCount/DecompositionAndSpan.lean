import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.RationalPoints
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IrreducibleSummands
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section

theorem ArtinGalois.DC.decP_holds : ArtinGalois.DC.SplitPlaceEmbeddingProperties := by
  unfold ArtinGalois.DC.SplitPlaceEmbeddingProperties ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO hN hD hH w hw h
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  refine ⟨fun x => ArtinGaloisProofs.EquivariantMapDecomposition.localProjection_localInclusion_eq F w hw h x, fun x => ArtinGaloisProofs.EquivariantMapDecomposition.localInclusion_mem_localGroup F w hw h x,
    fun x => ArtinGaloisProofs.EquivariantMapDecomposition.localInclusion_mem_level_iff F w hw h x, fun g => ?_, fun x h' hh => ?_, fun g hg h' hh e => ?_,
    fun g hg => ?_, fun δ hδ h1 => ArtinGaloisProofs.EquivariantMapDecomposition.rationalPoints_one w hδ h1⟩
  · refine ⟨(ArtinGalois.DC.jw F w hw (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) g))⁻¹ * g, ArtinGaloisProofs.EquivariantMapDecomposition.mem_Gt.2 ?_, by group⟩
    have e1 : DefiniteUnitaryGroup.prG C w ((ArtinGalois.DC.jw F w hw (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) g))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, ArtinGaloisProofs.EquivariantMapDecomposition.placeProjection_localInclusion_localProjection F w hw h, inv_mul_cancel]
    exact ⟨e1, DefiniteUnitaryGroup.UnitaryClosureOpenness.unitaryComponent_conjPlace_eq_one e1⟩
  · obtain ⟨a1, a2⟩ := ArtinGaloisProofs.EquivariantMapDecomposition.mem_Gt.1 hh
    exact FF.cm w _ (ArtinGaloisProofs.EquivariantMapDecomposition.localInclusion_mem_localGroup F w hw h x) h' (DefiniteUnitaryGroup.mem_trivialComponentsSubgroup_iff.2 fun u hu => by
      rcases hu with rfl | hu
      · exact a1
      · rw [Set.mem_singleton_iff.1 hu]; exact a2)
  · obtain ⟨a1, a2⟩ := ArtinGaloisProofs.EquivariantMapDecomposition.mem_Gt.1 hh
    have e' : h' = (ArtinGalois.DC.jw F w hw (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) g))⁻¹ * g := eq_inv_mul_of_mul_eq e.symm
    refine (FF.mem_K _).2 fun u => ?_
    by_cases hu1 : u = w
    · rw [hu1, a1, Units.val_one]; exact one_mem _
    by_cases hu2 : u = AutomorphyLiftingStatement.conjPlace k w
    · rw [hu2, a2, Units.val_one]; exact one_mem _
    rw [e', map_mul, map_inv, DefiniteUnitaryGroup.mem_Gv'.1 (ArtinGaloisProofs.EquivariantMapDecomposition.localInclusion_mem_localGroup F w hw h _) u hu1 hu2, inv_one, one_mul]
    exact (FF.mem_K g).1 hg u
  · exact (DefiniteUnitaryGroup.iw_eq_one_iff_prG_eq_one _).2 (ArtinGaloisProofs.EquivariantMapDecomposition.mem_Gt.1 hg).1

theorem ArtinGalois.DC.spanC_holds : ArtinGalois.DC.TypedFormsSpannedByConstituents := by
  unfold ArtinGalois.DC.TypedFormsSpannedByConstituents ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO hN hD hH d Λ hΛ w₁ h₁ m θ hθ hθ'
  exact ArtinGaloisProofs.EquivariantMapDecomposition.span_all (fun g => DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g) (fun u => u ∈ F.K)
    (fun u => DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w₁ h₁) u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ N m) (fun u => θ (DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w₁ h₁) u)) (fun u => Λ u)
    {π | UnitaryBaseChange.ConstA l π} (fun π h => h.2.2.1) (fun π h => h.2.2.2) (UnitaryBaseChange.AlgebraicAutomorphicForms C l)
    (TameTaylorWilesSystems.soft3' k B N C S A hU hO hN hD l)
