import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.IntegralCohomologyLattice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.DoubleCosetSum
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
set_option autoImplicit false
open scoped NumberField Classical
open NumberField
open ArithmeticGroupCohomology (localComponentGL prodGL)
open AutomorphicCohomology (principalLevel₂)
noncomputable section
namespace ArtinGaloisProofs.CohomologyLatticeFinite
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems

variable {B : Base} {D : Datum B}

theorem lev_good {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) :
    IsOpen (U : Set (FiniteAdelicGL₁₁ D)) ∧ IsCompact (U : Set (FiniteAdelicGL₁₁ D)) ∧ HasTorsionFreeLocalFactor U := by
  obtain ⟨⟨hmem, -⟩, hSf, hKO, hoc, w0, htf⟩ := hL
  have hU : ∀ g, g ∈ U ↔ ∀ w, localComponentGL w g ∈ Uw w := fun g => by
    rw [hmem]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show localComponentGL w g = h from Units.ext e.symm]
  have hU' : U = prodGL Uw := SetLike.ext fun g => by
    rw [hU]; simp [prodGL, Subgroup.mem_iInf]
  let S0 : Finset (RamanujanSelberg.Pl D.K) := hSf.toFinset
  have hJ : ∀ v ∉ S0, Uw v = SymplecticTransfer.IntegralGLSubgroup v (Fin D.N) := fun v hv => (hKO v (by simpa [S0] using hv)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  obtain ⟨m, hm0, hle, hfin⟩ := ArtinGaloisProofs.l1a.exists_principal_sublevel Uw S0 hJ (fun w => (hoc w).1) (fun w => (hoc w).2)
  let J : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) := fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w D.N (m w)
  have hlev : ArithmeticGroupCohomology.IsLev J := by
    refine ⟨fun w => ⟨((UnitaryTraceFormula.os0 D.K w D.N).2.2.2.2.2.1 (m w)).1, (Subgroup.closure_le _).2 fun g hg => hg.1⟩, ?_⟩
    refine S0.finite_toSet.subset fun w hw => ?_
    by_contra h
    refine hw ?_
    show UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w D.N (m w) = _
    rw [hm0 w h]
    exact (UnitaryTraceFormula.os0 D.K w D.N).2.2.2.2.1
  have hle' : prodGL J ≤ U := hU' ▸ hle
  have hO : IsOpen (prodGL J : Set (FiniteAdelicGL₁₁ D)) := ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hlev
  have hC : IsCompact (prodGL J : Set (FiniteAdelicGL₁₁ D)) :=
    AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset ((prodGL J).isClosed_of_isOpen hO) fun g hg =>
      AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => (hlev.1 v).2 (Subgroup.mem_iInf.1 hg v)
  refine ⟨Subgroup.isOpen_mono hle' hO, ?_, w0, fun u hu k hk he => ?_⟩
  · have hf : Finite (U ⧸ (prodGL J).subgroupOf U) := hU' ▸ hfin
    have e : (U : Set (FiniteAdelicGL₁₁ D)) = ⋃ q : U ⧸ (prodGL J).subgroupOf U, (fun x => (q.out : FiniteAdelicGL₁₁ D) * x) '' (prodGL J) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hx
        refine ⟨QuotientGroup.mk ⟨x, hx⟩, ((QuotientGroup.mk (⟨x, hx⟩ : U) : U ⧸ (prodGL J).subgroupOf U).out : FiniteAdelicGL₁₁ D)⁻¹ * x,
          ?_, mul_inv_cancel_left _ _⟩
        exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Quotient.out_eq _))
      · rintro ⟨q, y, hy, rfl⟩
        exact U.mul_mem q.out.2 (hle' hy)
    rw [e]
    exact isCompact_iUnion fun q => hC.image (continuous_const.mul continuous_id)
  · obtain ⟨h, hh, e⟩ := (hmem u).1 hu w0
    have ea : atW D w0 u = h := Units.ext e.symm
    rw [ea] at he ⊢
    exact htf h hh k hk he

end ArtinGaloisProofs.CohomologyLatticeFinite
