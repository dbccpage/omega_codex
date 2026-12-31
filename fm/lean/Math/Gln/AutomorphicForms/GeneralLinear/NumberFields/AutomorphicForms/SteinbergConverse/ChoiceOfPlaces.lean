import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.UnramifiedCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UltrametricLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
namespace Places
variable {k : Type} [Field k] [NumberField k]

theorem additiveCharacter_unramified_off_finite : ∃ S₁ : Finset (Pl k), ∀ T : Set (Pl k), ↑S₁ ⊆ T → IsUnramifiedCharacterOff 1 T := by
  have Bs := adelic_analysis_basis_statement k
  obtain ⟨D₀, hD₀⟩ := adelic_analysis_aux_one k
  have h : ∀ᶠ v in cofinite, ‖pv v D₀.val‖ = 1 := ((Bs.ae D₀.val).and (Bs.ae D₀.inv)).mono fun v ⟨a, b⟩ => by
    have e : ‖pv v D₀.val‖ * ‖pv v D₀.inv‖ = 1 := by rw [← norm_mul, ← map_mul, D₀.val_inv, map_one, norm_one]
    nlinarith [norm_nonneg (pv v D₀.val), norm_nonneg (pv v D₀.inv)]
  refine ⟨(eventually_cofinite.1 h).toFinset, fun T hT => ⟨one_ne_zero, fun D hD u hu => ?_⟩⟩
  have : ‖pv u D₀.val‖ = 1 := by_contra fun c => hu (hT (by simpa using c))
  rw [map_one, map_one, norm_one, ← this]
  exact le_antisymm (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le Bs u hD₀ hD) (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le Bs u hD hD₀)

theorem le_norm {ℓ : ℕ} (hℓ : ℓ.Prime) {v : Pl k} (h : (ℓ : 𝓞 k) ∈ v.asIdeal) : ℓ ≤ Ideal.absNorm v.asIdeal := by
  by_contra c
  have n1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have co : IsCoprime ((ℓ : ℕ) : 𝓞 k) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) :=
    Nat.Coprime.cast (Nat.coprime_of_lt_prime (by omega) (by omega) hℓ)
  obtain ⟨a, b, e⟩ := co
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))))

theorem above {ℓ : ℕ} (hℓ : ℓ.Prime) : ∃ L : Finset (Pl k), (∀ v, v ∈ L ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) ∧ L.card ≤ Module.finrank ℚ k := by
  by_cases h : ∃ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal
  · obtain ⟨v₀, h₀⟩ := h
    obtain ⟨T, c, hT⟩ := (Descent.degs k).fib (v₀.under (𝓞 ℚ))
    refine ⟨T, fun v => (hT v).trans ((Descent.degs k).mem ⟨ℓ, hℓ⟩ _ ?_ v).symm, c⟩
    change algebraMap (𝓞 ℚ) (𝓞 k) (ℓ : 𝓞 ℚ) ∈ v₀.asIdeal
    rwa [map_natCast]
  · exact ⟨∅, fun v => ⟨by simp, fun c => (h ⟨v, c⟩).elim⟩, by simp⟩

end Places

theorem s_places (k : Type) [Field k] [NumberField k] : St_places k := by
  obtain ⟨S₁, h₁⟩ := Places.additiveCharacter_unramified_off_finite (k := k)
  have := (numberFieldPlaces_residueCard_holds k).2.1
  refine (eventually_gt_atTop (S₁.sup fun v => Ideal.absNorm v.asIdeal)).mono fun ℓ big hℓ => ?_
  obtain ⟨L, hL, c⟩ := Places.above (k := k) hℓ
  obtain ⟨u₀, h₀⟩ := Infinite.exists_notMem_finset L
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert u₀ L)
  obtain ⟨δ, ϖ, hδ, hϖ⟩ := Proofs₂.AuxiliaryChoice.exists_level_and_uniformizer adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds adelic_analysis_aux_one u₀
  rw [Finset.mem_insert, not_or] at hu
  refine ⟨L, insert u₀ (insert u (S₁ ∪ L)), u₀, u, δ, ϖ, hL, c, fun v hv => h₁ _ fun w hw e => ?_, fun v hv => by simp [hv], by simp [h₀],
    by simp [hu.2], hu.1, h₁ _ fun w hw => by simp [Finset.mem_coe.1 hw], hδ, hϖ⟩
  obtain rfl : w = v := e
  exact absurd ((Places.le_norm hℓ ((hL w).1 hv)).trans (Finset.le_sup (f := fun v : Pl k => Ideal.absNorm v.asIdeal) hw)) big.not_ge

end GeneralLinearForms.Steinberg
