import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaAlgebraNormality
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem o_facts (B : Base) (c : Coef B) :
    ∃ (_ : IsDomain c.O) (_ : IsDiscreteValuationRing c.O), ArtinSoluble.PComplete B.p c.O := by
  have := B.fp
  obtain ⟨⟨hD, hV, hA, -, hU, -⟩, -⟩ := coefficientRingProperties_holds B c
  have := hA
  refine ⟨hD, hV, ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hU]
  have h1 : (((B.p : c.O)) : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (B.p : ℚ_[B.p]) := by
    rw [map_natCast]; rfl
  rw [h1]
  change ‖((B.p : ℚ_[B.p]) : PadicAlgCl B.p)‖ ≠ 1
  rw [PadicAlgCl.norm_extends, Padic.norm_p]
  have : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
  exact (inv_lt_one_of_one_lt₀ this).ne

theorem isMulTorsionFree_weightGroup₂ (B : Base) (D : Datum B) : IsMulTorsionFree (WeightGroup D) := by
  obtain ⟨-, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  exact Function.Injective.isMulTorsionFree (e : WeightGroup D →* Multiplicative (Fin m → ℤ_[B.p])) e.injective

theorem normFin (B : Base) (D : Datum B) (c : Coef B) :
    IsNoetherianRing (WeightIwasawaAlgebra D c) ∧ IsIntegrallyClosed (WeightIwasawaAlgebra D c) := by
  obtain ⟨hD, hV, hP⟩ := o_facts B c
  obtain ⟨hZ, -⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  have := isMulTorsionFree_weightGroup₂ B D
  exact ⟨inferInstance, inferInstance⟩

end ArtinGaloisProofs.IwasawaAlgebraNormality
