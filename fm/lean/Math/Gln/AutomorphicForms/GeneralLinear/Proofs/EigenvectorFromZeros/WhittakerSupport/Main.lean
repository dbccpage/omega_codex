import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Closure
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportMain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.ClosurePreservation
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def pr (T : Finset (Pl k)) (y : G k (m + 1)) : G k m := if h : ∃ x : G k m, IsTrivialOffPlaces T x ∧ y = uh x then h.choose else 1

theorem supportedOn_projection_and_eq_adelicBlockEmbed {T : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup T μ) {y : G k (m + 1)} (hy : y ∈ μ.support) : IsTrivialOffPlaces T (pr T y) ∧ y = uh (pr T y) := by
  unfold pr; rw [dif_pos (hμ y hy)]; exact (hμ y hy).choose_spec

theorem main : AdelicBasicFactsHold → RecurrencesAndSeparation.CoefficientTranslationLinearity → TranslateSumsKeepGrowth → TranslateSumOnSetLevel → EigenvectorFromZeros.TranslateSumWeightVector := by
  intro kit coL clo levS k _ _ _ _ J c S T u₀ δ ϖ₀ M a l Θ Θβ aw μ hV hμ ha
  obtain ⟨r, hmg, -⟩ := hV.mg
  have cΘ : Continuous Θ := hmg.1
  have C := clo k (J + 1) S T μ c Θ hV.sub hμ cΘ
  obtain ⟨M₃, hM₃, -, hlev⟩ := levS k (J + 1 + 1) S M μ hV.md fun y hy =>
    ⟨(sup_inf hμ hy).1, fun w hw => (sup_inf hμ hy).2.1 w fun e => hw (by exact_mod_cast hV.sub e)⟩
  obtain ⟨C₀, hC₀, hc⟩ := hV.cpt
  have onI : ∀ h : G k (J + 1), OnI S h → ∀ y ∈ μ.support, OnI S (h * pr T y) := fun h hh y hy u hu => by
    rw [map_mul, hh u hu, (supportedOn_projection_and_eq_adelicBlockEmbed hμ hy).1.2 u (fun e => hu (hV.sub (by exact_mod_cast e))), one_mul]
  refine ⟨fun h => ∑ y ∈ μ.support, μ y * aw (h * pr T y), ⟨hV.un.1, fun D hD u hu => hV.un.2 D hD u fun e => hu e.1⟩, ⟨u₀, hV.u0.1⟩, act_cont μ cΘ, C.2.1 hV.inv,
    C.2.2.1 hV.cen, ⟨M₃, hM₃, hlev Θ hV.lev⟩, C.2.2.2.2.2.1 hV.z00, fun h y hh hy hi => ?_, hV.mgβ.1, hV.mgβ.2,
    fun u hu => ⟨(hV.sat u hu).2, (ha u hu).1, (ha u hu).2⟩,
    continuous_finset_sum _ fun y _ => continuous_const.mul (hV.awc.comp (continuous_id.mul continuous_const)), ?_⟩
  · rw [coL k (J + 1 + 1) c 0 μ Θ cΘ, act_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have cm : y * z = z * y := comm kit.cmp (Or.inl hi) fun w => by
      by_cases hw : w ∈ S
      · exact Or.inl (hy w hw)
      · exact Or.inr ((sup_inf hμ hz).2.1 w fun e => hw (hV.sub e))
    rw [mul_assoc (uh h), cm, ← mul_assoc]
    conv_lhs => rw [(supportedOn_projection_and_eq_adelicBlockEmbed hμ hz).2, ← map_mul]
    rw [hV.w _ y (onI h hh z hz) hy hi, mul_assoc, ← (supportedOn_projection_and_eq_adelicBlockEmbed hμ hz).2]
  · refine ⟨⋃ y ∈ μ.support, (fun x => x * (pr T y)⁻¹) '' C₀, μ.support.isCompact_biUnion fun y _ => hC₀.image (continuous_id.mul continuous_const), fun h hh hne => ?_⟩
    obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨n, x, hx, hn, e⟩ := hc _ (onI h hh y hy) (right_ne_zero_of_mul hy')
    exact ⟨n, x * (pr T y)⁻¹, Set.mem_biUnion hy ⟨x, hx, rfl⟩, hn, by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩

end GeneralLinearForms.Proofs₂.WhittakerSupportMain
