import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.HasseWeil
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex IsDedekindDomain
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace ModularityOverCMFields
namespace SphericalUnramifiedParameter
variable {k : Fld} [NumberField k]

theorem par_sph (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) {A : AutomorphicTensorProduct.Isob k} (hU : AutomorphicTensorProduct.Unit A) {v : TotallyRealModularity.Pl k} (hs : AutomorphicTensorProduct.SphI A v) :
    SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) A) ∧ SymmetricPowerDeduction.Loc.sat (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) A) = AutomorphicTensorProduct.satI A v := by
  let c' : ∀ π, π ∈ A → AutomorphicRepresentationsGL.UC k := fun π m => ⟨π.1, π.2, hU π m⟩
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨π, m, h⟩ := Multiset.mem_bind.1 ha
    exact (pu k (c' π m) v).1.1 (hs π m) a h
  · unfold LocalLanglandsCorrespondence.parI SymmetricPowerDeduction.Loc.sat AutomorphicTensorProduct.satI
    exact (Multiset.map_bind _ _ _).trans (Multiset.bind_congr fun π m => (pu k (c' π m) v).2 (hs π m))
end SphericalUnramifiedParameter
namespace Zz
open TotallyRealModularity SphericalUnramifiedParameter

theorem hasseWeilAssembly_of_parameters (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) : HasseWeilCMFieldImplication := by
  intro mf fez loz lom F _ _ _ W _
  obtain ⟨f, k, _, _, _, _, s, σ, -, -, -, hcm⟩ := RamanujanSelberg.ClauseTransportFieldIso.mod1 ℚ F
  have : IsCMField k := hcm inferInstance
  obtain ⟨A, mA⟩ := mf k (W.map (σ.symm : F →+* k))
  obtain ⟨hU, hr, hi, hG⟩ := id mA
  have hk := RealJInvariantHasseWeil.key σ W hG
  have hsat : ∀ᶠ v in Filter.cofinite, (AutomorphicTensorProduct.satI A v).prod = 1 :=
    ((gm k (W.map (σ.symm : F →+* k))).2).mono fun u hu => by
      obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k u
      have e' : pl k P hP = u := HeightOneSpectrum.ext e
      have h := (hG P hP (e' ▸ hu)).2
      have h2 : AutomorphicTensorProduct.satI A (pl k P hP) = sE (W.map (σ.symm : F →+* k)) (pl k P hP) := h
      rw [e'] at h2
      rw [h2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one]
  obtain ⟨L, Λ, A', w, hL, hΛ, hA, hw, hP, hf, he⟩ := fez k A hU hr hi hsat
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv =>
    RealJInvariantHasseWeil.hasse σ W W.isUnit_Δ.ne_zero v hv
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) A) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm goodModelTransport_holds (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hs, -⟩ := hk v hv
      obtain ⟨u1, u2⟩ := par_sph pu hU hS
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ u1, u2, hs, UnramifiedQuadraticLocalFactors.qpt, g3, sE]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      obtain ⟨-, hn2⟩ := hn v hv
      by_cases hj : IsJIntegralAt₂ W v
      · rw [(loz k _ A mA (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) hu).2 (s - 1 / 2)]
        have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v hj), map_one])
        rw [a0, hn2]; simp
      · have hj' : ¬ IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hj (TotallyRealModularity.Zz.jIntegral_of_map σ (ho v) W h)
        obtain ⟨t1, t2⟩ := TotallyRealModularity.Zz.tr σ (ho v) W
        rw [lom k _ A mA (AutomorphicRepresentationsGL.plE σ v) hj' (s - 1 / 2), g3, show s - 1 / 2 + 1 / 2 = s by ring, hn2]
        by_cases hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
        · rw [if_pos (t2.1 hS)]
          have a1 : α v = 1 := TotallyRealModularity.Zz.geo_eq2 (by rw [← hn2, ← hps v, TotallyRealModularity.Zz.ps_spl W v hv hS, hn2])
          rw [a1]; simp
        · rw [if_neg (fun g => hS (t2.2 g))]
          by_cases hM' : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
          · rw [if_pos (t1.1 hM')]
            have a1 : α v = -1 := TotallyRealModularity.Zz.geo_eq2 (by rw [← hn2, ← hps v, TotallyRealModularity.Zz.ps_non W v hv hS hM', hn2])
            rw [a1]; simp
          · rw [if_neg (fun g => hM' (t1.2 g))]
            have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv hM', map_one])
            rw [a0]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A' w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  refine ⟨fun s => L (s - 1 / 2), fun s => (A' : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), A', w,
    hL.comp (differentiable_id.sub_const _), dΛ', hA, hw, hLS, fun s hs => ?_, he'⟩
  dsimp only
  rw [hf' s hs, hd]
end Zz
end ModularityOverCMFields
