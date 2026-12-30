import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.FreeResolution
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolutionOpenLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical

namespace ArtinGaloisProofs.IntegralCellResolution
open ArtinGalois.Z

theorem gam_eq {K : Type} [Field K] [NumberField K] {N : ℕ} (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (a : FiniteAdelicGeneralLinear₂ K N) :
    ArtinGalois.ArithmeticCohomologyFiniteness.Gam U a = MulAction.stabilizer (GL (Fin N) K) (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) U a) := by
  ext γ
  rw [MulAction.mem_stabilizer_iff]
  show a⁻¹ * iK K N γ * a⁻¹⁻¹ ∈ U ↔ (QuotientGroup.mk (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ * a) : FiniteAdelicGeneralLinear₂ K N ⧸ U) = QuotientGroup.mk a
  rw [QuotientGroup.eq]
  have e : (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ * a)⁻¹ * a = (a⁻¹ * iK K N γ * a⁻¹⁻¹)⁻¹ := by
    show (iK K N γ * a)⁻¹ * a = _
    group
  rw [e, U.inv_mem_iff]

end ArtinGaloisProofs.IntegralCellResolution

theorem ArtinGalois.ArithmeticCellResolution.arithCells_holds : ArtinGalois.ArithmeticCellResolution.ArithCells := by
  unfold ArtinGalois.ArithmeticCellResolution.ArithCells
  intro K _ _ N X hS a q
  have hLev : IntegralDuality.IsGeneralLinearLevel X.U :=
    ⟨fun x hx => ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_prodGL.2 fun w => AutomorphicRepresentationsGL.Loc.mem_Kf.1
      (AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := w) (n := N)) ▸ hS x hx w) w,
      ArtinGaloisProofs.ArithmeticGroupFiniteComplex.open_lev X.U X.opn⟩
  have hyp226 : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) X.U := fun g γ hg hfin => X.neat γ g hg hfin
  obtain ⟨G, -⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.geoGL' K N X.U X.pos hLev hyp226
  rw [ArtinGaloisProofs.IntegralCellResolution.gam_eq]
  obtain ⟨⟨F⟩, -⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.pt_fin G (IntegralDuality.cosMk (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) X.U a)
  exact ArtinGaloisProofs.IntegralCellResolution.cellRes_of_freeResolution F q
