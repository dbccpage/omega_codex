import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicEigenvectors.StrongMultiplicityOne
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
open LocallySymmetricDeRham.LevelFixedVectors (iso_congr mem_of_phi alg_eqv alg_eqv' inherit)
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map)
open ArtinGaloisProofs.HarmonicModuleConstituents ArtinGaloisProofs.t5_a2i ArtinGaloisProofs.HarmonicUnramifiedEigenvectors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.EigenvalueSatakePieces
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (GfN E n)]
  {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

theorem loc_piece (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {a : L.Act (AutomorphicCohomology.TS S (n + 1))} {a' : (pulledBackGeneralLinearLevel L).Act (AutomorphicCohomology.TS S (n + 1))} {x : ℝ}
    (hc' : OperatorCoefficientsRelated (-x) a a') {θ : AutomorphicCohomology.TS S (n + 1) →ₐ[ℂ] ℂ} {Z} {Pi₀ : Cusp E (Fin (n + 1))}
    (hc : u.d.cor Z (Pi₀.twAbs (x : ℂ))) {N : Submodule ℂ u.M.Y} (hN : IsIrreducibleSubrepresentation u.M N) (hNZ : N ≤ part u.d.g u.i Z)
    {Y : u.M.Y} (hY : Y ∈ N) (Y0 : Y ≠ 0) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y)
    (hE : ∀ t, u.M.π.asAlgebraHom (a'.op t) Y = θ t • Y) : ArtinGalois.RCt.LocEig a θ Pi₀ := by
  have hp : Function.Surjective (eN E n) := (e0 E (n + 1)).surjective
  intro w
  obtain ⟨zw, a1, a2, a3⟩ := loc_vec u hN (hasLocalIntertwiners_of_le_part u hc hN hNZ) hY Y0 hI w
  obtain ⟨e, e1, e2⟩ := tw_iso Pi₀ w x
  refine ⟨e.symm zw, fun h => a1 (by simpa using congrArg e h), fun g h => ?_, fun t z hz => ?_⟩
  · apply e.injective
    have k := e2 g (e.symm zw)
    rw [e.apply_symm_apply, nu_lev hL x _ h, Units.val_one, one_smul] at k
    rw [← k, a2 g h, map_smul, e.apply_symm_apply]
  · have hinv : (nuH E (n + 1) (-x)).comp (localToAdelicGL w) = ((nuH E (n + 1) x).comp (localToAdelicGL w))⁻¹ := by
      ext g
      rw [nu_neg]; rfl
    have hm : MonoidAlgebra.mapDomain (eN E n) (a'.op t) -
        MonoidAlgebra.mapDomain (localToAdelicGL w) (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL w)) z) ∈ L.ideal := by
      rw [map_op hc', ← twist_map, ← map_sub]
      exact twist_ideal L _ (nu_lev hL _) hz
    have hY' : u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL w)) z)) Y =
        θ t • Y := by
      rw [← iso_congr hI (x := a'.op t)
        (x' := MonoidAlgebra.mapDomain (inc w) (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL w)) z))
        (mem_of_phi (p := eN E n) _ hp (by rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hm))]
      exact hE t
    have k := a3 _ (θ t) hY'
    rw [← e.apply_symm_apply zw, e1, hinv, AutomorphicCohomology.CharacterTwistCohomology.twist_inv] at k
    apply e.injective
    rw [k, map_smul]

theorem in_part (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {a : L.Act (AutomorphicCohomology.TS S (n + 1))} (sph : AutomorphicCohomology.IsSph a) {a' : (pulledBackGeneralLinearLevel L).Act (AutomorphicCohomology.TS S (n + 1))} {x : ℝ}
    (hc' : OperatorCoefficientsRelated (-x) a a') {θ : AutomorphicCohomology.TS S (n + 1) →ₐ[ℂ] ℂ} {Pi : Cusp E (Fin (n + 1))} (he : ArtinGalois.RCt.LocEig a θ Pi)
    {Zs} (hc : u.d.cor Zs (Pi.twAbs (x : ℂ))) {y : u.M.Y} (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y)
    (hE : ∀ t, u.M.π.asAlgebraHom (a'.op t) y = θ t • y) : ∀ q, u.i y q ∈ Zs := by
  have hZ := (u.spectralCorrespondence₂.irr _ _ hc).1
  obtain ⟨p, pa, pb, pc⟩ := (semisimple_harmonicModule u).1 _ (inv_part u hZ)
  have pp : ∀ m, p (p m) = p m := fun m => pc _ (pb m)
  have py' : p (y - p y) = 0 := by rw [map_sub, pp, sub_self]
  by_cases h0 : y - p y = 0
  · intro q
    have : y = p y := sub_eq_zero.1 h0
    rw [this]; exact pb y q trivial
  exfalso
  have yI' : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M (y - p y) := fun k => by
    rw [map_sub, hI k, ← pa, hI k, map_smul, smul_sub]
  have yE' : ∀ t, u.M.π.asAlgebraHom (a'.op t) (y - p y) = θ t • (y - p y) := fun t => by
    rw [map_sub, hE t, ← map_asAlgebraHom_comm_of_eqv pa, hE t, map_smul, smul_sub]
  obtain ⟨Z, hZ', N, hN, hNZ, hNo, e, ea, y'', hy'', y''0, ee, inj⟩ := ex_N u h0
  have yI'' : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y'' := fun k => by
    have := inherit hN.2.1 ea hy'' ee inj (MonoidAlgebra.single k.1 1) ((pulledBackGeneralLinearLevel L).χ k : ℂ) (by
      rw [Representation.asAlgebraHom_single, one_smul]; exact yI' k)
    rwa [Representation.asAlgebraHom_single, one_smul] at this
  have yE'' : ∀ t, u.M.π.asAlgebraHom (a'.op t) y'' = θ t • y'' := fun t =>
    inherit hN.2.1 ea hy'' ee inj _ _ (yE' t)
  obtain ⟨PiZ, hcZ⟩ := u.spectralCorrespondence₂.ex Z hZ'
  have hcZ' : u.d.cor Z ((PiZ.twAbs (-(x : ℂ))).twAbs (x : ℂ)) := by
    rwa [AutomorphicRepresentationsGL.twAbs_add, neg_add_cancel, AutomorphicRepresentationsGL.twAbs_zero]
  have hl := loc_piece u hL hc' hcZ' hN hNZ hy'' y''0 yI'' yE''
  have heq := eq_of_loc (Nat.succ_pos n) a θ hL sph hl he
  rw [heq] at hcZ'
  have hZZ : Z = Zs := u.spectralCorrespondence₂.inj _ _ _ hcZ' hc
  rw [hZZ] at hNZ
  have ho : orb u.M (y - p y) ≤ LinearMap.ker p := Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    show p (u.M.π g (y - p y)) = 0
    rw [pa, py', map_zero])
  exact y''0 ((pc _ (hNZ hy'')).symm.trans (LinearMap.mem_ker.1 (ho (hNo hy''))))
end ArtinGaloisProofs.EigenvalueSatakePieces
