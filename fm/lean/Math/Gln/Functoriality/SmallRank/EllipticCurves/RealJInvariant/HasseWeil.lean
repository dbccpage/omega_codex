import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
open NumberField CharactersWithLocalConditions IsDedekindDomain
open scoped Classical
noncomputable section
namespace TotallyRealModularity.RealJInvariantHasseWeil
variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k]
theorem hasse (σ : k ≃+* K) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) (v : Pl K) (hv : Good W v) :
    |(a W v : ℝ)| ≤ 2 * √(q v) := by
  have ho : AutomorphicRepresentationsGL.Over σ.symm v (AutomorphicRepresentationsGL.plE σ v) := (AutomorphicRepresentationsGL.over_placeTransport σ v).symm
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k (AutomorphicRepresentationsGL.plE σ v)
  obtain ⟨hO, hq, h1, -⟩ := EllipticTateModule.br K ((algebraMap k Qb).comp (σ.symm : K →+* k)) k W v P
    (fun x => ⟨fun h => ⟨σ ⟨x, h⟩, by simp⟩, by rintro ⟨y, rfl⟩; exact (σ.symm y).2⟩) hΔ hP
    (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.over_iff σ.symm ho e)
  have b := ((EllipticTateModule.L.goodReductionBasics₂ k _ hO).2 P _ hP (h1 hv)).2.2.1
  rw [hq] at b
  have b' : (a W v : ℝ) ^ 2 ≤ 4 * (q v : ℝ) := by exact_mod_cast b
  calc |(a W v : ℝ)| ≤ √(4 * (q v : ℝ)) := Real.abs_le_sqrt b'
    _ = 2 * √(q v) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem key {A : AutomorphicTensorProduct.Isob k} (σ : k ≃+* K) (W : WeierstrassCurve K) [W.IsElliptic]
    (hG : ∀ P hP, Good (W.map (σ.symm : K →+* k)) (pl k P hP) →
      AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt k P hP).v ∧ sI A P hP = sE (W.map (σ.symm : K →+* k)) (pl k P hP))
    (v : Pl K) (hv : Good W v) :
    AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧ SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v := by
  obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (AutomorphicRepresentationsGL.over_placeTransport σ v) W
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k (AutomorphicRepresentationsGL.plE σ v)
  have e' : pl k P hP = AutomorphicRepresentationsGL.plE σ v := HeightOneSpectrum.ext e
  obtain ⟨s, t⟩ := hG P hP (e' ▸ g1.2 hv)
  refine ⟨e' ▸ s, ?_, ?_⟩
  · have h : AutomorphicTensorProduct.satI A (pl k P hP) = sE (W.map (σ.symm : K →+* k)) (pl k P hP) := t
    rw [e'] at h
    rw [h]
    exact ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq g3 (g2 hv)
  · show ((Ideal.absNorm (AutomorphicRepresentationsGL.plE σ v).asIdeal : ℕ) : ℝ) = _
    exact_mod_cast g3
theorem factor (W : WeierstrassCurve K) (v : Pl K) {s : Multiset ℂ} (hs : s = sE W v) (z : ℂ) :
    (s.map fun α => 1 - α * ((q v : ℝ) : ℂ) ^ (1 / 2 - z)).prod =
      1 - a W v * (q v : ℂ) ^ (-z) + (q v : ℂ) ^ (1 - 2 * z) := by
  obtain ⟨r, r', hr, hsum, hprod⟩ := ModularityStatementComparison.vieta ((a W v : ℂ) / (√(q v) : ℝ))
  have hs' : s = {r, r'} := by rw [hs, sE, hr]
  rw [hs']
  refine EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.euler (ModularityStatementComparison.q_pos v) hprod ?_ z
  rw [hsum]
  field_simp [ModularityQuadraticParameters.sqrt_ne (ModularityStatementComparison.q_pos v)]
theorem ent [IsCMField k] (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) {A : AutomorphicTensorProduct.Isob k} (hU : AutomorphicTensorProduct.Unit A)
    (hC : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) (σ : k ≃+* K) (W : WeierstrassCurve K)
    (hk : ∀ v, Good W v → AutomorphicTensorProduct.SphI A (AutomorphicRepresentationsGL.plE σ v) ∧ AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) = sE W v ∧
      SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) = q v) : Ent W := by
  intro Sf hSf
  let e := AutomorphicRepresentationsGL.plE σ
  have mem : ∀ v, e v ∈ Sf.image e ↔ v ∈ Sf := fun v => by simp
  obtain ⟨L, hL, hP⟩ := hE k A (Sf.image e) hU
    (EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.no_abs fun φ => WeierstrassTwists.inf_A A hC φ) (fun u hu => by
      have h : e.symm u ∉ Sf := fun h => hu (Finset.mem_image.2 ⟨_, h, e.apply_symm_apply u⟩)
      have := (hk _ (hSf _ h)).1
      rwa [show AutomorphicRepresentationsGL.plE σ (e.symm u) = u from e.apply_symm_apply u] at this)
  refine ⟨L, hL, fun z hz => ?_⟩
  convert ((e.subtypeEquiv fun v => not_congr (mem v).symm).hasProd_iff).2 (hP z hz) using 2 with v
  obtain ⟨-, hs, hq⟩ := hk v.1 (hSf _ v.2)
  show _ = (((AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v.1)).map fun α => 1 - α * (SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v.1) : ℂ) ^ (1 / 2 - z)).prod)⁻¹
  rw [hq, factor W v.1 hs z]
end TotallyRealModularity.RealJInvariantHasseWeil
namespace TotallyRealModularity
open RealJInvariantHasseWeil
theorem realJAllOf (hR : RealJModularityAwayFrom0And1728) (hF : RealJInvariantModularity) (h0 : HasCMOfJZeroOr1728) (hC : EllipticTateModule.CMEllipticCurveModularHasseWeil) (hE : EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire) : RealJModularityCMField := by
  intro K _ _ _ W _ hc
  by_cases h : W.j = 0 ∨ W.j = 1728
  · exact hC K W (h0 K W h)
  obtain ⟨n0, n1⟩ := not_or.1 h
  obtain ⟨f, k, _, _, _, _, s, σ, -, -, -, hcm⟩ := RamanujanSelberg.ClauseTransportFieldIso.mod1 ℚ K
  have : IsCMField k := hcm inferInstance
  set W' := W.map (σ.symm : K →+* k) with hW'
  have hj : W'.j = σ.symm W.j := WeierstrassCurve.map_j _ _
  have hr : IsCMField.complexConj k W'.j = W'.j := by
    rw [hj, ← WeierstrassTwists.conj_tr σ.symm, hc]
  have hk : (W'.j : Qb) ∈ PolarisedDeformation.kp k := by
    rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal k]
    exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.coe_maximalRealSubfield_mem k ⟨W'.j, (IsCMField.complexConj_eq_self_iff (K := ↥k) _).1 hr⟩
  have m0 : W'.j ≠ 0 := by rw [hj]; exact (map_ne_zero _).2 n0
  have m1 : W'.j ≠ 1728 := by
    rw [hj]; intro e; apply n1
    have := congrArg σ e
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.trans (map_ofNat σ 1728)
  obtain ⟨A, hU, -, hCo, hG⟩ := hF k W' hk m0 m1
  exact ⟨hR K W hc n0 n1, hw2 gm K W (hasse σ W W.isUnit_Δ.ne_zero)
    (ent hE hU hCo σ W (key σ W hG))⟩
end TotallyRealModularity
