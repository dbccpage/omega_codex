import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC und fd)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
def toI (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K) : AutomorphicTensorProduct.Isob K := S.map fun p => TotallyRealFunctoriality.ofUnitaryCusp p.1
theorem unitary_toI₃ (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K) : AutomorphicTensorProduct.Unit (toI S) := fun c hc => by
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hc
  exact p.1.2.2
theorem spherical_and_satake_toI₂ {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) {w : AutomorphicTensorProduct.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.HasIsobaricSatake S w a) :
    SphI (toI S) w ∧ satI (toI S) w = a := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hc
    exact h.1 p hp
  · rw [h.2, satI, toI, Multiset.bind_map]
    refine Multiset.bind_congr fun p hp => ?_
    have e : p.2 = 0 := u p hp
    simp only [e, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    rfl
theorem satI_singleton_cf₂ {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : satI {cf π hn} v = AutomorphicTensorProduct.sat (π.loc v) :=
  Multiset.singleton_bind _ _
theorem res_key (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (ru : RamanujanSelberg.UnramifiedParameterRestriction₂) (h : k ≤ K) (π : UC k) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S)
    (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S)) (w : AutomorphicTensorProduct.Pl K) (s : (π.1.2.loc (und h w)).Sph) :
    SphI (toI S) w ∧ satI (toI S) w = (AutomorphicTensorProduct.sat (π.1.2.loc (und h w))).map (· ^ fd h w) := by
  let _ := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc k K := fun _ => rfl
  have e : w.under (𝓞 k) = und h w := HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have hw : RamanujanSelberg.sph π (w.under (𝓞 k)) := e ▸ s
  obtain ⟨P1, -, -⟩ := RamanujanSelberg.parS pu K S
  obtain ⟨o, r⟩ := ru k K h hi w
  obtain ⟨r1, r2⟩ := r _ ((pu k π _).1.1 hw)
  have e' := hR.1 _ w o
  have t := P1 w (e' ▸ r1)
  rw [e', r2, (pu k π _).2 hw, e, ← BaseChangeAndInduction.Q.fd_eq h w] at t
  exact spherical_and_satake_toI₂ u t
theorem bc (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch)
    (ru : RamanujanSelberg.UnramifiedParameterRestriction₂) [IsTotallyReal k] [IsTotallyReal K] (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic]
    (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) :
    ∃ πK : Cusp K (Fin 2), QuaternionJacquetLanglands.IsWeightTwo πK ∧
      (∀ w, Good (W.map (incl h)) w → (πK.loc w).Sph ∧ RamanujanSelberg.satR πK w = sE (W.map (incl h)) w) ∧
      ∀ v w, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w → AutomorphicRepresentationsGL.Cusp.par (ptV K w) πK =
        AutomorphicRepresentationsGL.resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) := by
  obtain ⟨πK, hK, hMK⟩ := mf K (W.map (incl h))
  refine ⟨πK, hK, hMK, ?_⟩
  let u : UC k := ⟨⟨2, π⟩, two_pos, hW.1⟩
  let uK : UC K := ⟨⟨2, πK⟩, two_pos, hK.1⟩
  obtain ⟨S, uS, hR⟩ := C.c6_totallyReal k K h ‹_› u
  have key := res_key pu ru h u uS hR
  have e1 : toI S = {cf πK two_pos} := sm K _ _ (unitary_toI₃ S)
    (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact hK.1) (by
      filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (gm k W).2, (gm K (W.map (incl h))).2] with w a b
      refine (key w (hM _ a).1).2.trans ?_
      rw [satI_singleton_cf₂]
      have c1 : AutomorphicTensorProduct.sat (π.loc (und h w)) = sE W (und h w) := (hM _ a).2
      have c2 : AutomorphicTensorProduct.sat (πK.loc w) = sE (W.map (incl h)) w := (hMK w b).2
      rw [c2, frobeniusRoots_baseChange B X T h W w a b]
      exact congrArg (Multiset.map _) c1)
  have c1 : Multiset.card S = 1 := by
    have := congrArg Multiset.card e1
    simpa [toI] using this
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 c1
  have e2 : TotallyRealFunctoriality.ofUnitaryCusp p.1 = cf πK two_pos := by simpa [toI] using e1
  have e3 : p.1 = uK := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, πK⟩ : Σ n : ℕ, Cusp K (Fin n)) := congrArg Subtype.val e2
    exact Subtype.ext e0
  have e4 : p.2 = 0 := uS p (Multiset.mem_singleton_self _)
  obtain ⟨p1, p2⟩ := p
  obtain rfl : p1 = uK := e3
  obtain rfl : p2 = 0 := e4
  intro v w o
  have := hR.1 v w o
  simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, SymmetricPowerDeduction.Loc.shift] using this
end TotallyRealModularity.FrobeniusRootsBaseChange
