import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_c16_a
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers

theorem hts (adl : AdelicAnalysis.AdelesLocallyCompact) (sph : WhittakerRays.St_sph) (half : WhittakerRays.St_half) (herm : RankinSelbergIntegrals.St_herm) {k : Type} [Field k] [NumberField k] (v : Pl k) (f : Form k) (hf : Eigen f)
    (a : Multiset ℂ) (ha : Sat v f.φ a) (z : ℂ) (hz : z ∈ a) : |ht v z| < 1 / 2 := by
  have := adl k
  have h1 := half k v f z (sph k v f a hf ha z hz)
  have h2 := half k v f (conj z)⁻¹ (sph k v f a hf ha _ (by rw [← herm k f v a ha]; exact Multiset.mem_map_of_mem _ hz))
  have e : ht v (conj z)⁻¹ = -ht v z := by
    unfold ht
    rw [norm_inv, Complex.norm_conj, Real.log_inv, neg_div]
  rw [e] at h2
  exact abs_lt.2 ⟨by linarith, h1⟩

theorem ht_pow (up : NumberFieldPlaces.St_up) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (w : Pl K) (z : ℂ) :
    ht w (z ^ w.asIdeal.inertiaDeg (𝓞 k)) = ht (w.under (𝓞 k)) z := by
  obtain ⟨h1, h2⟩ := (up k K).2.2 w
  unfold ht
  rw [h2, norm_pow, Real.log_pow, Real.log_pow, mul_div_mul_left _ _ (by exact_mod_cast h1.ne')]

theorem sys {k : Type} [Field k] [NumberField k] (f : Form k) (hf : Eigen f) : ∃ γ : Sys k, ∀ᶠ v in cofinite, Sat v f.φ (γ v) := by
  have hb : ∀ w, ∃ a, (∃ a, Sat w f.φ a) → Sat w f.φ a := fun w => by
    by_cases h : ∃ a, Sat w f.φ a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  exact ⟨b, hf.mono hb⟩

end GeneralLinearForms.Proofs₂.ExactTransfers_c16_a
