import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.TopAssembly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.WeightReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.PrincipalLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.LevelsAndTwists
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints Flags)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_ker_prod dies_fst_of_prod dies_snd_of_prod)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map twist_dbl map_finsum_inj ideal_mono op_comp pull_ideal)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI IsStandardCuspSystem₂)
open ArtinGaloisProofs.t5_a2i (nu_loc nu_lev nu_prod groupIso_apply_inverse inverse_apply_groupIso eN_injective₂ eN_surjective₂ map_op tw_iso)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_top
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
section nu
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
theorem nu_integralGLSubgroup (x : ℝ) (w : Pl E) {r : GLv (Fin N) w} (h : r ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) : nuH E N x (localToAdelicGL w r) = 1 := by
  refine Units.ext ?_
  rw [nu_loc, SymplecticTransfer.norm_det_integralGLSubgroup h]; simp
theorem normCharacter_heckeElement (x : ℝ) (w : Pl E) {k : ℕ} (hk : k ≤ N) : (nuH E N x (localToAdelicGL w (UnitaryTraceFormula.tk w N k)) : ℂ) =
    (((SymplecticTransfer.qv w : ℝ) ^ (-(k : ℝ) * x) : ℝ) : ℂ) := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by have := SymplecticTransfer.two_le_residueCard₃ w; linarith
  rw [nu_loc]
  have e : ‖(UnitaryTraceFormula.tk w N k).val.det‖ = (SymplecticTransfer.qv w : ℝ) ^ (-(k : ℝ)) := by
    have : (UnitaryTraceFormula.tk w N k).val.det = ((SymplecticTransfer.unif w ^ k : (Fv E w)ˣ) : Fv E w) := congrArg Units.val (UnitaryTraceFormula.BoxProductExpansion.det_uniformiserDiagonal hk)
    rw [this, Units.val_pow_eq_pow_val, norm_pow, SymplecticTransfer.norm_unif, Real.rpow_neg q0.le, Real.rpow_natCast, inv_pow]
  rw [e, ← Complex.ofReal_cpow (Real.rpow_nonneg q0.le _), ← Real.rpow_mul q0.le]
theorem iso_congr {r : ℕ} {S : Finset (Pl E)} {c c' : Pl E → ℕ → ℂ} (h : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 N, c v k = c' v k)
    (hc : ArtinGalois.RCt.IsIsobaricSystem N r S c) : ArtinGalois.RCt.IsIsobaricSystem N r S c' := by
  obtain ⟨B, h1, h2, h3, h4⟩ := hc
  exact ⟨B, h1, h2, h3, fun v hv => ⟨(h4 v hv).1, fun k hk => by rw [← h v hv k hk]; exact (h4 v hv).2 k hk⟩⟩
end nu
section ops
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ}
theorem mem_level_ideal_of_mapDomain_mem {L : Level ℂ (GLa E (n + 1))} {x : MonoidAlgebra ℂ (GfN E n)}
    (h : MonoidAlgebra.mapDomain (eN E n) x ∈ L.ideal) : x ∈ (pulledBackGeneralLinearLevel L).ideal :=
  pull_ideal (eN E n) AutomorphicCohomology.TwistCharacterVanishing.eI groupIso_apply_inverse inverse_apply_groupIso L h
variable {L L₀ : Level ℂ (GLa E (n + 1))} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
theorem cmp_ops {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} {b : L₀.Act T'} {b' : (pulledBackGeneralLinearLevel L₀).Act T'} (hc : OperatorCoefficientsRelated x a a')
    (hc' : OperatorCoefficientsRelated x b b') (ν1 : ∀ u ∈ L.K, nuH E _ x u = 1) {τ : T} {t : T'} (h : a.op τ - b.op t ∈ L.ideal) :
    a'.op τ - b'.op t ∈ (pulledBackGeneralLinearLevel L).ideal := by
  apply mem_level_ideal_of_mapDomain_mem
  rw [AutomorphicCohomology.TwistCharacterVanishing.map_sub', map_op hc, map_op hc', ← map_sub]
  exact twist_ideal L _ ν1 h
theorem mapDomain_heckeElement (v : Pl E) (k : ℕ) : MonoidAlgebra.mapDomain (eN E n) (tN (n := n) v k) =
    ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) (UnitaryTraceFormula.tk v (n + 1) k) := by
  have inj : Function.Injective (MonoidAlgebra.mapDomainRingHom ℂ (eN E n)).toAddMonoidHom := fun x y e => by
    have := congrArg (MonoidAlgebra.mapDomain (AutomorphicCohomology.TwistCharacterVanishing.eI (E := E) (n := n))) e
    have key : ∀ x : MonoidAlgebra ℂ (GfN E n), MonoidAlgebra.mapDomain (AutomorphicCohomology.TwistCharacterVanishing.eI (E := E) (n := n))
        (MonoidAlgebra.mapDomain (eN E n) x) = x := fun x => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add s t hs ht => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hs, ht]
      | single h c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, inverse_apply_groupIso]
    exact (key x).symm.trans (this.trans (key y))
  refine (map_finsum_inj _ inj _ _).trans (finsum_mem_congr rfl fun h _ => ?_)
  show MonoidAlgebra.mapDomain _ (MonoidAlgebra.single _ _) = _
  rw [MonoidAlgebra.mapDomain_single, MonoidHom.comp_apply, groupIso_apply_inverse]
theorem op_sub_smul_heckeElement_rel {x : ℝ} {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} (hc : OperatorCoefficientsRelated x a a') (ν1 : ∀ u ∈ L.K, nuH E _ x u = 1) {v : Pl E}
    {k : ℕ} {t : T} (h : ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v k t) :
    a'.op t - (nuH E _ x (localToAdelicGL v (UnitaryTraceFormula.tk v (n + 1) k)) : ℂ) • tN (n := n) v k ∈ (pulledBackGeneralLinearLevel L).ideal := by
  apply mem_level_ideal_of_mapDomain_mem
  rw [AutomorphicCohomology.TwistCharacterVanishing.map_sub', map_op hc, AutomorphicCohomology.TwistCharacterVanishing.map_smul', mapDomain_heckeElement, ← twist_dbl (localToAdelicGL v) _ _ _ fun k hk => nu_integralGLSubgroup x v hk, ← map_sub]
  exact twist_ideal L _ ν1 h
theorem tw_eig {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : ArtinGalois.RCt.IsLevelOutsideGL L S) (a : L.Act T)
    (a' : (pulledBackGeneralLinearLevel L).Act T) {x : ℝ} (hc : OperatorCoefficientsRelated x a a') (θ : T →ₐ[ℂ] ℂ) (Pi' : Cusp E (Fin (n + 1)))
    (hz : ∀ w, ∃ z : (Pi'.loc w).Y, z ≠ 0 ∧
      (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi'.loc w).π g z = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z) ∧ ∀ t r,
        MonoidAlgebra.mapDomain (eN E n) (a'.op t) - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal →
          (Pi'.loc w).π.asAlgebraHom r z = θ t • z) :
    ArtinGalois.RCt.LocEig a θ (Pi'.twAbs (x : ℂ)) := fun w => by
  obtain ⟨z, z0, zK, zE⟩ := hz w
  obtain ⟨e, e1, e2⟩ := tw_iso Pi' w x
  refine ⟨e z, fun h => z0 (by simpa using h), fun g h => ?_, fun t r hr => ?_⟩
  · rw [e2, nu_lev hLS x _ h, zK g h, map_smul]; simp
  · rw [e1, zE t _ ?_, map_smul]
    rw [map_op hc, ← twist_map, ← map_sub]
    exact twist_ideal L _ (nu_lev hLS x) hr
end ops
end ArtinGaloisProofs.t5_top
