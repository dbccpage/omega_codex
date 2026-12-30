import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.BandIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint

theorem main : AdelicBasicFactsHold → ConverseTheoremPreliminaries.St_spec → ConverseTheoremPreliminaries.SimpleTypeAutomorphicCuspidal → GodementJacquet.BandVolumeFinite → SphericalBandIntegrablePairing → SeriesDifferenceProperties → SeriesPureFormPairing → SeriesAgreeOnMirabolicLocus := by
  intro kit spec cu band prK m5a m5b k _ _ _ _ m X T u₀ δ ϖ₀ hm hB hD hV hT hvT hTS hK hPz g hg
  have h0 : 0 < m := by omega
  obtain ⟨hc, hi, hb, he, hk⟩ := m5a k m X T u₀ δ ϖ₀ hB hD hV hT hTS hK g hg
  have hCu := cu k m u₀ δ ϖ₀ _ hT.2.2.1 hT.2.2.2.1 hc hi he
  have hLI : IntegrableOnDetBands (fun h => X.A (uh h * g) - X.B (uh h * g)) := fun a b => by
    have := integrableOn_translate_mul_logDetBand band (kit.ln k) h0 a b (fun h => X.A (uh h * g) - X.B (uh h * g)) (fun _ => 1) hc continuous_const hb
      (fun _ _ => ⟨1, fun _ _ => by simp⟩) 1
    simpa [PairingElementarySymmetricAdjoint.LogDetBand] using this
  have key := spec k m h0 _ hc hCu hLI (fun φ hφ a b hp =>
    prK k m h0 T _ a b hc hi hLI hk (fun φ hφ β hp hs =>
      m5b k m X h0 φ hφ (β X.v) hB hD hV hp (hs X.v hvT).1 (hs X.v hvT).2 g hg
        (hPz g hg h0 φ hφ β hp fun u hu => (hs u hu).1) a b) φ hφ hp)
  have h1 := congrFun key 1
  simp only [map_one, one_mul, Pi.zero_apply] at h1
  exact sub_eq_zero.mp h1

end GeneralLinearForms.Proofs₂.BandIdentityTheorem
