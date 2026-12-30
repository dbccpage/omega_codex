import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.GaloisInvariantQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.SmoothnessCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.Smoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyKernelCount
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.DrinfeldHomomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.IsogenyAction
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectExtension
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.SimilitudeRelation
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ShimuraVarietyExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.AdmissibleLocusClopen
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.HodgeBundle
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.TestPoints
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS KEq lieBC_holds lieD_holds lieEx_holds)
open AbS
namespace PELObjectBaseChange
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (diffHom dual_zero eq_zero_of_family isDifferential_baseChange ker_eq_range rank_base_change rank_const Φ Φ_alg Φ_tmul)
variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_descent (D : Dat k) (i : Lev D) (T : Type) [CommRing T] (s : NumberField.RingOfIntegers k →+* T)
    (u : NaiveModuliObject₃ i T) (hok : i.Ok s)
    (H : ∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₃ i Ω)
      (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₃ φ u' gA ∧ KottwitzCondition₃ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) :
    KottwitzCondition₃ D s u.X u.ι := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T D.g u.X
  obtain ⟨Dv, hD⟩ := diffHom lieD_holds d u.ι
  refine ⟨d, Dv, hD, fun j p => ?_⟩
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hok.2.2 j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have : Module.Projective T (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) := by
    rw [hP.2]
    exact Module.Projective.of_split _ _ (_root_.UnitaryShimuraModels.Adm.range_retract _ hP.1)
  have : Module.Finite T (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) := by
    rw [hP.2]; exact Module.Finite.range _
  have := Module.finitePresentation_of_projective T
    (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V)))
  refine rank_const 2 (fun x hx => ?_) p
  obtain ⟨Ω, _, _, φ, u', gA, hφ, hBC, hK', -⟩ := H x hx
  let _ := φ.toAlgebra
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds Ω D.g u'.X
  obtain ⟨e, he⟩ := lieBC_holds T Ω D.g u.X u'.X gA hBC.1 d d'
  have hD' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (u'.ι b)) ((Φ e).comp Dv b) := fun b =>
    isDifferential_baseChange hBC.1 d d' e he (hBC.2.1 b) _ (hD b)
  refine ⟨(⊥ : PrimeSpectrum Ω).comap φ, ?_, ?_⟩
  · rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    exact fun h => hφ (by simpa using h)
  · exact (EigenspaceRankBaseChange.rank_eigenspace_baseChange₃ D e s Dv hok.2.2 j ⊥).symm.trans (kottwitz_rankAtStalk_eigenspace_eq_two lieD_holds D (φ.comp s) hK' d' _ hD' j ⊥)
end PELObjectBaseChange
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (KEq)
def DescInjK : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : NumberField.RingOfIntegers k →+* T) (u : NaiveModuliObject₃ i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₃ i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₃ φ u' gA ∧ KottwitzCondition₃ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KEq u.X u.u.pol i.t
theorem injective_descent_of_kernel_descent₂ (hK : DescInjK) : DescInj := fun k _ _ D i T _ _ s u hok H =>
  ⟨PELObjectBaseChange.kottwitz_descent D i T s u hok H, hK k D i T s u hok H⟩
end SG

end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange bcHom_holds Inv rosatiCompatiblePullback_holds symmetricPullback_holds)
open AbS Cl
theorem polarization_kernel_descent_of_baseChangeHom (bh : HomBaseChange) : DescInjK := by
  intro k _ _ D i T _ _ s u hok H
  have hM : Inv u.u.pol := u.u.pol_isInvertible
  have ht0 : 0 < i.t := by have := i.ht; omega
  have htu : IsUnit (i.t : T) := hok.2.1
  have Fam : ∀ b : T, b ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ b ≠ 0 ∧ Obj.FibAt u.X u.u.pol i.t φ := by
    intro b hb
    obtain ⟨Ω, _, _, φ, u', gA, h1, h2, -, h4⟩ := H b hb
    exact ⟨Ω, inferInstance, φ, h1, u'.X, gA, u'.u.pol, h2.1, u'.u.pol_isInvertible,
      locIso_of_iso _ h2.2.2.1, h4⟩
  refine Obj.of_fib u.X hM ht0 htu (fun ι _ hK _ _ _ _ j hj ht => Obj.sub_of_fam hM ι hK j hj ht Fam) ?_
  intro Ω _ _ φ
  obtain ⟨u', gA, hb⟩ := PELObjectBaseChange.exists_nObj_baseChange symmetricPullback_holds rosatiCompatiblePullback_holds bh D i φ u
  have hM' : Inv u'.u.pol := u'.u.pol_isInvertible
  have hi : LocallyIsomorphicOnBase u'.X (pb gA u.u.pol) u'.u.pol := locIso_of_iso _ hb.2.2.1
  refine ⟨u'.X, gA, u'.u.pol, hb.1, hM', hi, Obj.kernelEq_of_torsion_subset u'.X hM' u'.u.pol_veryAmple i.t ht0
    (by simpa using (htu.map φ).ne_zero) ?_ fun S _ _ x hx => ?_⟩
  · exact (u'.u.pol_finrank Ω (RingHom.id Ω)).trans (Nat.sub_add_cancel (Nat.one_le_pow _ _ ht0))
  · refine (Obj.memKernel_baseChange_iff hb.1 hM hM' hi _ _ rfl x).2 (Obj.sub_pts u.X hM ht0 htu Fam _ _ ?_)
    rw [← map_nsmul, hx, map_zero]
theorem injective_descent_of_baseChangeHom (bh : HomBaseChange) : DescInj := injective_descent_of_kernel_descent₂ (polarization_kernel_descent_of_baseChangeHom bh)
theorem injective_descent_holds₂ : DescInj := injective_descent_of_baseChangeHom bcHom_holds
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
namespace SG.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
export _root_.UnitaryShimuraModels.Done (clCalc clRigid rosCalc)
theorem object_baseChange_holds₂ : ObjectBaseChangeCompatibility := objectBaseChange_of_baseChange bcEx_holds bcHom_holds
theorem modEx : ModEx := moduli_existence_of_baseChange bcHom_holds isogOf_holds
theorem relCalc : RelCalc := relCalc_of_rosatiCalculus rigid_holds₂ isogOf_holds factor_holds clCalc rosCalc
theorem entry : Entry := entry_of_rosatiCalculus rosCalc
theorem levelStructureCalculus_holds₃ : LevelStructureCalculus := levelStructureCalculus_of_relCalc bcEx_holds relCalc
theorem act : Act := act_holds₂
theorem shEx : ShEx := shimura_exists_of_moduli_exists modEx object_baseChange_holds₂ injective_descent_holds₂ admissible_locus_clopen levelStructureCalculus_holds₃ clos_holds
theorem heckeFull : HeckeFull :=
  heckeFull_of_levelStructureCalculus bcEx_holds bcHom_holds isogOf_holds factor_holds object_baseChange_holds₂ relCalc act entry levelStructureCalculus_holds₃
theorem heckeMap_of (ef : EtFor) : HeckeMap :=
  heckeMap_of_shimura_existence ef heckeFull etTrick_holds glue_holds₂ relCalc act entry levelStructureCalculus_holds₃ shEx
theorem towerPointCalculus_holds : TowerPointCalculus := towerPointCalculus_of_rigidity object_baseChange_holds₂ relCalc act entry clRigid bcHom_holds rigid_holds₂ lieD_holds lieBC_holds
end SG.Done

end
section
namespace SG.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
theorem etFor : EtFor := EtFor_pf3 bcEx_holds bcHom_holds glue_holds₂ levelStructureCalculus_holds₃ entry relCalc
theorem hodgeBundleExists_holds₃ : HodgeBundleExists₃ := hodgeBundleExists_of_shimura_exists shEx object_baseChange_holds₂
end SG.Done

end
end MiddleDegreeVanishing
end
end
