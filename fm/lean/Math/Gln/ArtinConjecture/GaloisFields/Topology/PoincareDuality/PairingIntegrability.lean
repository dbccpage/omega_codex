import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DualCycles
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z ArtinSoluble
open scoped Classical ContDiff
noncomputable section

theorem ArtinGalois.CyclePoincareDualitySplit.pairInt_holds : ArtinGalois.CyclePoincareDualitySplit.PairInt := by
  unfold ArtinGalois.CyclePoincareDualitySplit.PairInt
  intro K _ _ N X D hD η' β hη hβ
  refine ArtinGaloisProofs.z6quo.integrableOn_slab X hD (ArtinGaloisProofs.z6quo.eqv_of hη) ⟨hβ.smooth, hβ.eqv, hβ.lev, hβ.scale, hβ.basic⟩ ?_
  obtain ⟨C, A₀, hC, hC0, hw⟩ := hη.cpt
  refine ⟨C, A₀, hC, hC0, fun x hx a h => ?_⟩
  obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, e1, e2⟩ := hw x hx (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out fun h0 => h (by
    simp [ArtinGaloisProofs.z6quo.G, Setup.top, h0])
  refine ⟨g, r, hr, x₀, hx₀, a₀, ha₀, e1, ?_⟩
  rw [← QuotientGroup.out_eq' (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), e2, QuotientGroup.mk_mul_of_mem _ hu]
  rfl
