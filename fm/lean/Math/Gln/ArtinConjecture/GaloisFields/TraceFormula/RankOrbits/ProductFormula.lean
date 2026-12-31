import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.BlockDiagonalAction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGaloisProofs.RankOrbits
def AbOne : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (a : GL (Fin r) k) (x₂ x₁ : AdelicUpperUnipotent k r),
  ab ((x₂ : RamanujanSelberg.G k r) * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) = 1
end ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements

theorem chi_of_abOne (hA : AbOne) : ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements.Chi := by
  intro k _ _ g N r hr hN hcc
  exact ⟨fun x₁ x₃ c => chi_mul g N r hN x₁ x₃ c, fun x₁ x₃ c => chi_conj g N r hN x₁ x₃ c,
    fun a x₁ x₃ y => act_rankRepresentative_blockDiagonal g hcc hN a x₁ x₃ y, fun a x₂ x₁ => hA k r a x₂ x₁, fun u => chi_bar g hcc u,
    fun a h hh => act_rankRepresentative_adelicStabiliser g hN a h hh, fun h hh => unipotentCharacter_adelicStabiliser_eq_one g hcc h hh⟩

theorem abOne_holds : AbOne := by
  intro k _ _ r a x₂ x₁
  have h₁ := unitriangular_coe_of_mem_UA x₁.2
  have h₂ := unitriangular_coe_of_mem_UA x₂.2
  set δ := a.val.det with hδd
  have hδ : δ ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit).ne_zero
  set x : RamanujanSelberg.G k r := (x₂ : RamanujanSelberg.G k r) * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r) with hx
  have hdet : (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).det = algebraMap k (RamanujanSelberg.Ad k) δ := by
    rw [hx, Units.val_mul, Units.val_mul, det_mul, det_mul, det_eq_one_of_isUnitriangularOverRing h₁, det_eq_one_of_isUnitriangularOverRing h₂, one_mul, mul_one, hδd,
      RingHom.map_det]
    rfl
  have hfin : ∀ w : RamanujanSelberg.Pl k, localAbsDet x w = (FinitePlace.equivHeightOneSpectrum.symm w) δ := by
    intro w
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    unfold localAbsDet
    have e : ((ArtinGalois.AutomorphicAnalyticInputs.cpt w x : GL (Fin r) (w.adicCompletion k)) : Matrix (Fin r) (Fin r) (w.adicCompletion k)).det =
        (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).det.2 w := by
      unfold ArtinGalois.AutomorphicAnalyticInputs.cpt
      exact (RingHom.map_det _ _).symm
    rw [e, hdet]
    rfl
  have hinf : ∀ w : InfinitePlace k, ‖(cI w x).det‖ = w δ := by
    intro w
    let φ : RamanujanSelberg.Ad k →+* ℂ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
      ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
    have e : (cI w x).det = φ (x : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).det := by
      rw [RingHom.map_det]; rfl
    rw [e, hdet]
    show ‖InfinitePlace.Completion.extensionEmbedding w ((algebraMap k (RamanujanSelberg.Ad k) δ).1 w)‖ = w δ
    rw [Isometry.norm_map_of_map_zero (InfinitePlace.Completion.isometry_extensionEmbedding w) (map_zero _),
      NumberField.AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.norm_coe]
    rfl
  unfold ab
  rw [finprod_congr hfin, finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v δ)]
  simp_rw [hinf]
  have hm : ∀ w : InfinitePlace k, w δ ^ 2 = w δ ^ w.mult := fun w => by
    rw [show w.mult = 2 from InfinitePlace.mult_isComplex ⟨w, IsTotallyComplex.isComplex w⟩]
  rw [Finset.prod_congr rfl (fun w _ => hm w), mul_comm]
  exact prod_abs_eq_one hδ

theorem chi_holds : ArtinGalois.AutomorphicHeckeAnalysis.RankOrbitStatements.Chi := chi_of_abOne abOne_holds

end ArtinGaloisProofs.RankOrbits
