import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.PureVector
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (fin_vec eqv_alg inv_alg inherit iso_congr mem_of_phi tensor line sub_alg split_of alg_eqv alg_eqv')
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN ForallGeneralLinearData VectorStatementTotallyComplex loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.HarmonicModuleConstituents
attribute [local instance] loI
set_option maxHeartbeats 800000 in
theorem vecN_holds : VectorStatementTotallyComplex := by
  intro E _ _ n _ _ l u L S hL
  have hp : Function.Surjective (eN E n) := (e0 E (n + 1)).surjective
  refine ⟨fun X t θ y y0 yI yE => ?_, fun Zs Pi y₀ z hc y00 hZ hz => ?_⟩
  · obtain ⟨Z, hZ, N, hN, hNZ, hNo, e, ea, y', hy', y'0, ee, inj⟩ := ex_N u y0
    obtain ⟨Pi, hc⟩ := u.spectralCorrespondence₂.ex Z hZ
    have yI' : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y' := fun k => by
      have := inherit hN.2.1 ea hy' ee inj (MonoidAlgebra.single k.1 1) ((pulledBackGeneralLinearLevel L).χ k : ℂ) (by
        rw [Representation.asAlgebraHom_single, one_smul]; exact yI k)
      rwa [Representation.asAlgebraHom_single, one_smul] at this
    refine ⟨Z, Pi, y', hc, y'0, fun p => hNZ hy' p trivial, fun p h0 h1 => h0 (orb_zero u (hNo hy') p h1), fun w => ?_⟩
    obtain ⟨zw, a1, a2, a3⟩ := loc_vec u hN (hasLocalIntertwiners_of_le_part u hc hN hNZ) hy' y'0 yI' w
    refine ⟨zw, a1, a2, fun x r hr => a3 r (θ x) ?_⟩
    rw [← iso_congr yI' (x := t x) (x' := MonoidAlgebra.mapDomain (inc w) r) (mem_of_phi _ hp (by
      rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hr))]
    exact inherit hN.2.1 ea hy' ee inj _ _ (yE x)
  · have hZi := (u.spectralCorrespondence₂.irr Zs Pi hc).1
    have hle : orb u.M y₀ ≤ part u.d.g u.i Zs := Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact inv_part u hZi x y₀ fun p _ => hZ p)
    obtain ⟨N, hNY, hN⟩ := (semisimple_harmonicModule u).2 (orb u.M y₀) (inv_orb _ _) fun e => y00 (by
      have := mem_orb u.M y₀
      rw [e, Submodule.mem_bot] at this; exact this)
    have hNZ := hNY.trans hle
    obtain ⟨Y, YN, Y0, YI, YE⟩ := pure_vec u hL z hz hN (hasLocalIntertwiners_of_le_part u hc hN hNZ)
    refine ⟨Y, Y0, fun p => hNZ YN p trivial, YI, fun k hk p h' => orb_zero u (hNY YN) p (hk p h'), fun t w r s hr e => ?_⟩
    rw [iso_congr YI (x := t) (x' := MonoidAlgebra.mapDomain (inc w) r) (mem_of_phi _ hp (by
      rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hr))]
    exact YE w r s e
end ArtinGalois.ArchimedeanStandardDatum
