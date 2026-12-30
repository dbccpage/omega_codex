import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PrincipalSeriesJacquet
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem pSStab_holds : ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesStable := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesStable
  intro x n C g f hf
  unfold PS at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    apply Submodule.subset_span
    obtain ⟨hU, hB⟩ := hf
    refine ⟨?_, fun b y hb => ?_⟩
    · have hc : Continuous fun k : GL (Fin n) x.K => g⁻¹ * k * g :=
        (continuous_const.mul continuous_id).mul continuous_const
      have he : {k : GL (Fin n) x.K | ∀ y, rr g f (y * k) = rr g f y} =
          (fun k : GL (Fin n) x.K => g⁻¹ * k * g) ⁻¹' {k : GL (Fin n) x.K | ∀ y, f (y * k) = f y} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        refine ⟨fun h y => ?_, fun h y => ?_⟩
        · have := h (y * g⁻¹)
          simpa [rr, mul_assoc] using this
        · have := h (y * g)
          simpa [rr, mul_assoc] using this
      rw [he]
      exact hU.preimage hc
    · show f (b * y * g) = _ * f (y * g)
      rw [mul_assoc]
      exact hB b (y * g) hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

end ArtinGalois.PrincipalSeriesJacquet
