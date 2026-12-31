import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetFiberFinite
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinSoluble.L.Op

theorem mk_fiber_finite {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)
    (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G)) (d : DoubleCoset.Quotient (U : Set G) U) :
    Set.Finite {x : G ⧸ U | DoubleCoset.mk U U x.out = d} := by
  haveI : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  have hf : Continuous fun u : G => ((u * d.out : G) : G ⧸ U) :=
    continuous_quot_mk.comp (continuous_id.mul continuous_const)
  refine ((hc.image hf).finite_of_discrete).subset ?_
  intro x hx
  have h1 : DoubleCoset.mk U U d.out = DoubleCoset.mk U U x.out := by
    rw [hx]; exact CompatibilityTheory.DoubleCoset.out_eq' U U d
  obtain ⟨a, ha, b, hb, h⟩ := (CompatibilityTheory.DoubleCoset.eq U U d.out x.out).1 h1
  refine ⟨a, ha, ?_⟩
  show ((a * d.out : G) : G ⧸ U) = x
  rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, h]
  simpa [mul_assoc] using hb

end ArtinGaloisProofs.DoubleCosetFiberFinite

open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinSoluble.L.Op in
theorem ArtinGalois.HeckeEigenStandardLevel.doubleCosetFinite_holds : ArtinGalois.HeckeEigenStandardLevel.DoubleCosetFinite := by
  intro K _ _ N U ho hc d
  exact ArtinGaloisProofs.DoubleCosetFiberFinite.mk_fiber_finite U ho hc d
