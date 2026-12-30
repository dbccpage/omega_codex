import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.CuspidalSupportModule
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
namespace ArtinSoluble.X.A12
open MeasureTheory LocalHarmonicAnalysis.FlathNumberField CuspidalSupportModule

theorem cuspidalSupport_holds : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormClaimA := fun K _ n _ _ V hn ⟨ne, h, _⟩ => by
  obtain ⟨l, Φ, co, cuspCondition₂, φ, g, ne⟩ := exists_cuspidalOnLevi_map hn ne (h · · |>.1) (h · · |>.2.1)
  obtain ⟨ρ, R, ne, inf⟩ := TwistedTraceFormula.S.tSpecI K n l _ ((cuspCondition₂ φ).cb hn g) (Function.ne_iff.2 ⟨1, by simpa only [map_one, one_mul, Pi.zero_apply] using ne⟩)
  obtain ⟨H, hH⟩ := (sec R ∘ₗ Φ).exists_extend
  have e {φ} (m : φ ∈ V) : H φ = sec R (Φ ⟨φ, m⟩) := LinearMap.congr_fun hH ⟨φ, m⟩
  refine ⟨l, ρ, R, H, ⟨⟨φ, φ.2, Function.ne_iff.2 ⟨tG g, by simpa only [e φ.2, sec_eq, jG_tG_eq_self, Pi.zero_apply] using ne⟩⟩, fun φ m => ?_⟩, inf⟩
  rw [e m]
  refine ⟨(cuspCondition₂ _).cont R hn, (cuspCondition₂ _).eqv R hn, fun g => by rw [e ((h φ m).2.2 g), co.tr ⟨φ, m⟩, sec_rightTranslate], fun μ b _ c s k => funext fun g => ?_⟩
  have res (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (f : _ → E) : ∫ x in tsupport b, b x • f x ∂μ = ∫ x, b x • f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by rw [image_eq_zero_of_notMem_tsupport n, zero_smul]
  rw [e k, ← res R.B.E]
  exact co.sec_int R hn cuspCondition₂ ⟨φ, m⟩ ⟨_, k⟩ (h φ m).2.2 ⟨isFiniteMeasure_restrict.2 s.measure_ne_top, _, s, ae_restrict_mem s.measurableSet⟩ c
    (fun _ => (res ℂ _).symm) g

end ArtinSoluble.X.A12
