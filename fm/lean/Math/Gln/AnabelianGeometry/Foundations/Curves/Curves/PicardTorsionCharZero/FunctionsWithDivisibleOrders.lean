import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.SpecialisedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.BasesAndQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.OpenSubgroupSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CurveGroupSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CuspCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CuspWords
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.WordLifting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.OpenSubgroupOfLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.OpenCurveQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.PlacesDoubleCosets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.BranchPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RootsOfUnityAtCusps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.FreeGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Counting.Homomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.ComplexQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.ComplexLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.MonodromyAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.AnalyticContinuation.AnalyticMonodromy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Main

namespace PadicSections
namespace K
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord gen)
noncomputable section

private theorem puncturedLineGroup_cut_holds : AbsoluteGrothendieck.PuncturedLineGroup.GeneratorsAndQuotients :=
  AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup.generatorsAndQuotients_of_complex (AbsoluteGrothendieck.PuncturedLineGroup.In.in_sumCharTensor (AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy.analyticGenerators_of_largeCircleInertia AbsoluteGrothendieck.PuncturedLineGroup.In.in_inertiaAtInfty))
    (AbsoluteGrothendieck.PuncturedLineGroup.In.complexQuotients_of_riemannExistence AbsoluteGrothendieck.RiemannExistenceFunctionRing.riemannExistenceForLine_holds) AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂.dn_main AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount.embedding_into_complex AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding.line_restriction

private theorem puncturedLine_markingTheorem_holds : AbsoluteGrothendieck.PuncturedLineGroup.MarkingTheorem :=
  AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup.as_mark AbsoluteGrothendieck.PuncturedLineGroup.LineHomomorphismCount.homomorphism_count puncturedLineGroup_cut_holds AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding.generators_prod_one_canonical

private theorem openSubgroupHasType_holds₂ : AbsoluteGrothendieck.CurveGroupType.OpenSubgroupHasType :=
  AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.openSubgroupHasType_of_wordNormalForm AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂.nf_main AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_bas AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_word AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees.schreierBasis_statement
    AbsoluteGrothendieck.CurveGroupType.WordLifting.cuspWordLifting_statement AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_cnt (AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_con AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues.character_values_on_cusp_elements)
    (AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_zero AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues.character_values_on_cusp_elements)

private theorem curveGroupTypeTheorem_holds : AbsoluteGrothendieck.CurveGroupType.TypeTheorem :=
  AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.typeTheorem_of_openSubgroupHasType AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup.as_grp puncturedLine_markingTheorem_holds openSubgroupHasType_holds₂ AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_cap AbsoluteGrothendieck.CurveGroupType.Cv.openSubgroupOfLine_statement
    AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets.placesDoubleCosets_statement AbsoluteGrothendieck.CurveGroupType.Cv.openCurveCuspQuotient_statement AbsoluteGrothendieck.CurveSurfaceGroup.layer_statement_holds AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps.nu_main

theorem surfaceRelation_eq_one_of_commGroup {P : Type} [CommGroup P] {g : ℕ} (a b : Fin g → P) (ξ : Fin 0 → P) : CuspedSurfaceGroupWeights.rel a b ξ = 1 := by
  simp [CuspedSurfaceGroupWeights.rel]

theorem exists_locallyConstant_dual_characters (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g : ℕ}
    {α β : Fin g → F} {x : Fin 0 → F} (h : ProfiniteSurfaceGroupLocal.PreAll α β x) :
    ∃ (t : Fin (2 * g) → F →* Multiplicative (ZMod l)) (e : Fin (2 * g) → F), (∀ i, IsLocallyConstant (t i)) ∧
      ∀ i j, Multiplicative.toAdd (t i (e j)) = if j = i then 1 else 0 := by
  classical
  let ε : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  choose t ht using fun i : Fin (2 * g) => (h.2 (Multiplicative (ZMod l))
    (fun a => Multiplicative.ofAdd (if ε (Sum.inl a) = i then 1 else 0))
    (fun a => Multiplicative.ofAdd (if ε (Sum.inr a) = i then 1 else 0)) (fun _ => 1) (surfaceRelation_eq_one_of_commGroup _ _ _)).exists
  refine ⟨t, fun j => Sum.elim α β (ε.symm j), fun i => (ht i).1, fun i j => ?_⟩
  beta_reduce
  obtain ⟨a | a, rfl⟩ := ε.surjective j
  · rw [ε.symm_apply_apply, Sum.elim_inl, (ht i).2.1, toAdd_ofAdd]
  · rw [ε.symm_apply_apply, Sum.elim_inr, (ht i).2.2.1, toAdd_ofAdd]

theorem exists_independent_functions_dvd_ord (l : ℕ) [hl : Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
    [IsScalarTower k (RatFunc k) M] (hk : Cardinal.mk k ≤ Cardinal.continuum) :
    ∃ f : Fin (2 * gen k M) → M, Ind l f ∧
      ∀ (i : Fin (2 * gen k M)) (V : Place k M), (l : ℤ) ∣ ord V (f i) := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M (AlgebraicClosure M) := inferInstance
  obtain ⟨F, _, _, _, _, _, _, ρ, hρ⟩ := CurveFundamentalGroupGenerators.GeneratorsAssembly.as_ex k M (AlgebraicClosure M) ∅
  have hρ' : CurveGroupType.IsUnramifiedOutsideGroup (∅ : Finset (Place k M)) ρ := hρ
  obtain ⟨α, β, x, -, hP, -⟩ := curveGroupTypeTheorem_holds k M F 0 Fin.elim0 ∅ ρ hk
    ⟨fun a => a.elim0, fun V => ⟨fun h => absurd h (Finset.notMem_empty V), fun ⟨c, _⟩ => c.elim0⟩⟩ hρ'
  obtain ⟨t, e, ht, hte⟩ := exists_locallyConstant_dual_characters l hP
  choose γ hγ using fun j => hρ'.2.1 (e j)
  let χ : Fin (2 * gen k M) → GaM M →* Multiplicative (ZMod l) := fun i => (t i).comp ρ
  have hli : LinearIndependent (ZMod l) fun (j : Fin (2 * gen k M)) (δ : GaM M) =>
      Multiplicative.toAdd (χ j δ) := by
    refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
    have h1 := congrFun ha (γ j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, χ, MonoidHom.comp_apply, hγ, hte] at h1
    simpa using h1
  have hp0 : l ≠ 0 := hl.out.ne_zero
  have : NeZero (l : k) := ⟨Nat.cast_ne_zero.2 hp0⟩
  obtain ⟨ζ0, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l k)
    (Polynomial.degree_cyclotomic_pos l _ (Nat.pos_of_ne_zero hp0)).ne'
  have hζ : IsPrimitiveRoot (algebraMap k M ζ0) l :=
    (Polynomial.isRoot_cyclotomic_iff.1 hz).map_of_injective (algebraMap k M).injective
  set ζ := algebraMap k M ζ0
  have hζ2 : IsPrimitiveRoot (algebraMap M (AlgebraicClosure M) ζ) l :=
    hζ.map_of_injective (algebraMap M (AlgebraicClosure M)).injective
  choose r hr0 hr using fun j => exists_character_eigenvector (χ j) (((ht j) {1}).preimage hρ'.1) hζ
  have hfix : ∀ j, ∃ f : M, algebraMap M (AlgebraicClosure M) f = r j ^ l := by
    intro j
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun δ => ?_
    rw [map_pow, hr j δ, mul_pow, ← pow_mul, mul_comm _ l, pow_mul, hζ2.pow_eq_one, one_pow, one_mul]
  choose f hf using hfix
  refine ⟨f, pthPower_independent_of_eigenvectors χ hli hζ r hr0 hr f hf, fun j V => dvd_ord_of_character_unramified (χ j) V (fun O hO δ hδ => ?_) hζ2 (hr0 j) (hr j) (hf j)⟩
  have h2 : ρ δ = 1 := (hρ'.2.2 δ).2 fun N _ _ hN => hN V O δ (Finset.notMem_empty V) ⟨hO, hδ⟩
  show t j (ρ δ) = 1
  rw [h2, map_one]

end
end K
end PadicSections
