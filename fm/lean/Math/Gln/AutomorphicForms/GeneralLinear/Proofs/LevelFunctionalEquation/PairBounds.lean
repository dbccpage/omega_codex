import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelPairBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

variable {k : Type} [Field k] [NumberField k]

theorem levelCondition_pow {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulusBelowDifferent S M) {t : ℕ} (t0 : 0 < t) : IsModulusBelowDifferent S (M ^ t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ⟨by simp [h2.1], fun v => by simpa using pow_le_one₀ (norm_nonneg _) (h2.2.1 v), fun v a => by simp [h2.2.2 v a]⟩,
    fun D hD v hv => lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h3 D hD v hv)⟩
  simpa using pow_le_of_le_one (norm_nonneg _) (h2.2.1 v) t0.ne'

theorem nle {S : Finset (Pl k)} {M N : (Ad k)ˣ} {N₁ j t : ℕ} (hM : IsModulus₂ S M) (hN : IsModulus₂ S N) (h1 : ∀ v ∈ S, pv v M.val = N₁)
    (h2 : ∀ v ∈ S, pv v N.val = N₁ ^ j) (tj : t ≤ j) (v : Pl k) : ‖pv v N.val‖ ≤ ‖pv v (M ^ t).val‖ := by
  by_cases c : v ∈ S
  · rw [h2 v c, ← h1 v c]
    simpa using pow_le_pow_of_le_one (norm_nonneg _) (hM.2.1 v) tj
  · simp [hM.2.2 v c, hN.2.2 v c]

theorem bd (h1 : NumberFieldPlaces.St_q1) (ok : RankinSelbergIntegrals.St_ok0) {S : Finset (Pl k)} {f : Form k} {a : Sys k} (hf : Par f S a) (r : ℕ) :
    ∀ u ∉ S, ∀ z ∈ a u + Multiset.replicate r 1, (q u)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u := by
  intro u hu z hz
  have q1 : 1 < q u := lt_of_lt_of_le one_lt_two ((h1 k).1 u)
  have cs : satakeSystemTheory.Cusp S a := ⟨f, hf⟩
  have key : ∀ w ∈ a u, ‖w‖ ≤ q u := fun w hw => by
    have := ((ok.api k).uni S a cs u hu).2 w hw
    nlinarith [norm_nonneg w]
  rcases Multiset.mem_add.1 hz with hz | hz
  · refine ⟨?_, key z hz⟩
    have z0 := ((ok.api k).nrm S a cs u hu).2 z hz
    have : z⁻¹ ∈ (a u).map conj := ((ok.api k).uni S a cs u hu).1 ▸ Multiset.mem_map_of_mem _ hz
    obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 this
    have := key w hw
    rw [← RCLike.norm_conj, show (starRingEnd ℂ) w = z⁻¹ from e, norm_inv] at this
    exact (inv_le_comm₀ (by linarith) (norm_pos_iff.2 z0)).2 this
  · rw [Multiset.eq_of_mem_replicate hz, norm_one]
    exact ⟨inv_le_one_of_one_le₀ q1.le, q1.le⟩

end GeneralLinearForms.Proofs₂.LevelPairBounds
