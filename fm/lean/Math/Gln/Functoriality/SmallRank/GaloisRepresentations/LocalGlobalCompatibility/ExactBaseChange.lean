import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.Restriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace TotallyRealIwahoriBaseChange

theorem weakBaseChange_totallyReal_cm_exact {F K : Fld} [NumberField F] [NumberField K] [IsTotallyReal F] (cK : IsCMField K) (h : F ≤ K)
    {n : ℕ} (hn : 0 < n) (π : Cusp F (Fin n)) (π' : Cusp K (Fin n)) (u : π.Unitary) (u' : π'.Unitary)
    (bc : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn}) :
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨n, π⟩, hn, u⟩) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨n, π'⟩, hn, u'⟩) := by
  let uc : AutomorphicRepresentationsGL.UC F := ⟨⟨n, π⟩, hn, u⟩
  let ucK : AutomorphicRepresentationsGL.UC K := ⟨⟨n, π'⟩, hn, u'⟩
  obtain ⟨S, uS, hR⟩ := LocalLanglandsCorrespondence.Top.theoremC.isobaricBaseChangeCM F K h cK uc
  have key := TotallyRealModularity.Bx.res_key h uc uS hR
  have e1 : TotallyRealModularity.Bx.toI S = {AutomorphicTensorProduct.cf π' hn} := AutomorphicTensorProduct.TensorProductFromCohomology.SP_unitaryIsobaricStrongMultiplicityOne K _ _ (TotallyRealModularity.Bx.unitary_toI₂ S)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u') (by
      filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (CyclicBaseChange.SphericalDualEulerFactor.ev_sph π), bc] with w a b
      refine (key w a).2.trans ?_
      rw [b, TotallyRealModularity.Bx.satI_singleton₂])
  have c1 : Multiset.card S = 1 := by
    have := congrArg Multiset.card e1
    simpa [TotallyRealModularity.Bx.toI] using this
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c1
  have e2 : TotallyRealFunctoriality.ofUnitaryCusp p.1 = AutomorphicTensorProduct.cf π' hn := by simpa [TotallyRealModularity.Bx.toI] using e1
  have e3 : p.1 = ucK := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨n, π'⟩ : Σ n : ℕ, Cusp K (Fin n)) := congrArg Subtype.val e2
    exact Subtype.ext e0
  have e4 : p.2 = 0 := uS p (Multiset.mem_singleton_self _)
  obtain ⟨p1, p2⟩ := p
  obtain rfl : p1 = ucK := e3
  obtain rfl : p2 = 0 := e4
  rw [QuaternionJacquetLanglands.WeakBaseChangeTransfer.recS_singleton] at hR
  exact hR

theorem parameterJordanType_shift {x : WeilDeligneTheory.Pt} (c : ℝ) (φ : WeilDeligneTheory.Par x) : parameterJordanType (SymmetricPowerDeduction.Loc.shift c φ) = parameterJordanType φ := by
  unfold parameterJordanType SymmetricPowerDeduction.Loc.shift
  rw [Multiset.bind_map]

theorem parameterJordanType_baseChange_totallyReal {n : ℕ} (π : AutomorphicRepresentationsGL.FC n) [IsTotallyReal π.k] {K : Fld} [NumberField K] (cK : IsCMField K)
    (π' : Cusp K (Fin n)) (u : π.π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π.π π') (P : Ideal Zb) (hP : P.IsMaximal) :
    parameterJordanType (recT π' P hP) = parameterJordanType (π.normalizedTwistParameter P hP) := by
  obtain ⟨h, hn, w⟩ := bc
  have R := weakBaseChange_totallyReal_cm_exact cK h hn π.π π' u u' w
  have e1 := AutomorphyLifting.TrivialMonodromyCompatibility.resPt π.k K h n hn π.π π' u u' R P hP
  have hT : recT π' P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (pt K P hP) π') :=
    (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (pt K P hP) π').2.2.2.1
  have hT' : π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) :=
    (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (π.pt P hP) π.π).2.2.2.1
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (WeilDeligneTheory.ptP K inferInstance P hP) 1 :=
    ⟨h, one_mem _, by simp [WeilDeligneTheory.ptP, AutomorphicRepresentationsGL.FC.pt]⟩
  rw [hT, hT', parameterJordanType_shift, parameterJordanType_shift]
  exact (congrArg parameterJordanType e1).trans (parameterJordanType_restrict ov _)

end TotallyRealIwahoriBaseChange
end AutomorphyLifting.MonodromyCompatibility
