import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem exists_conj_action_on_kernel {p : ℕ} [Fact p.Prime] {G P E : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} (M : MarkedFreeProPExtension χ s P E) :
    ∃ c : E → P ≃ₜ* P, ∀ e q, M.j (c e q) = e * M.j q * e⁻¹ := by
  have hc : ∀ (e : E) q, ∃ r, M.j r = e * M.j q * e⁻¹ := fun e q =>
    (M.ex _).1 (by rw [map_mul, map_mul, (M.ex _).2 ⟨q, rfl⟩, map_inv, mul_one, mul_inv_cancel])
  choose c hc using hc
  have hσc : ∀ e, Continuous (c e) := fun e => by
    rw [(M.j.continuous_toFun.isClosedEmbedding M.inj).isEmbedding.continuous_iff]
    have : (M.j.toFun ∘ c e) = fun q => e * M.j q * e⁻¹ := funext (hc e)
    rw [this]
    fun_prop
  exact ⟨fun e =>
    { toFun := c e
      invFun := c e⁻¹
      left_inv := fun q => M.inj (by rw [hc, hc]; group)
      right_inv := fun q => M.inj (by rw [hc, hc]; group)
      map_mul' := fun q r => M.inj (by rw [map_mul, hc, hc, hc, map_mul]; group)
      continuous_toFun := hσc e
      continuous_invFun := hσc e⁻¹ }, hc⟩

theorem common_kernel_extension_comparison_of_lemma : ProPExtensionFiltrationProperty → CommonKernelExtensionComparison := by
  intro rg p _ G P E E' _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' U hc hU hg hE
  obtain ⟨c, H⟩ := exists_conj_action_on_kernel M
  obtain ⟨c', H'⟩ := exists_conj_action_on_kernel M'
  have key : ∀ u, M.π u ∈ U → ∃ u', M'.π u' = M.π u ∧ ∀ q, M'.j (c u q) = u' * M'.j q * u'⁻¹ := fun u hu => by
    obtain ⟨u', h1, h2⟩ := hE.2 u hu
    exact ⟨u', h1, fun q => (h2 q _ (H u q).symm).symm⟩
  refine ⟨hE.1, fun e _ => ?_⟩
  obtain ⟨e', he'⟩ := M'.surj (M.π e)
  have hβ : ∀ q, M.j (((c' e').trans (c e⁻¹)) q) = e⁻¹ * M.j (c' e' q) * e := fun q => by
    change M.j (c e⁻¹ _) = _
    rw [H, inv_inv]
    rfl
  obtain ⟨q, hq⟩ := rg p G P E n χ s M U ((c' e').trans (c e⁻¹)) hg (by
    refine ⟨fun i => ?_, fun u hu => ?_⟩
    · obtain ⟨a, ha⟩ := M.mark e i
      obtain ⟨a', ha'⟩ := M'.mark e' i
      rw [← H', hc, he'] at ha'
      refine isConj_iff.2 ⟨c e⁻¹ (a' * a⁻¹), M.inj ?_⟩
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at ha
      rw [hβ, M'.inj ha']
      simp only [map_mul, map_inv, H, ha]
      group
    · obtain ⟨u', h1, h2⟩ := key u hu
      obtain ⟨v', h3, h4⟩ := key (e * u * e⁻¹) (by rw [map_mul, map_mul, map_inv]; exact hU.conj_mem _ hu _)
      obtain ⟨a, ha⟩ := (M'.ex (e' * u' * e'⁻¹ * v'⁻¹)).1 (by simp only [map_mul, map_inv, h1, h3, he', mul_inv_cancel])
      refine ⟨e⁻¹ * M.j a * e * u, by simp [(M.ex _).2 ⟨a, rfl⟩], fun q r h => ?_⟩
      rw [← H] at h
      obtain rfl := M.inj h
      have : c' e' (c u q) = a * c (e * u * e⁻¹) (c' e' q) * a⁻¹ := M'.inj (by
        rw [map_mul, map_mul, map_inv, h4, H', H', h2, ha]
        group)
      rw [hβ, hβ, this, map_mul, map_mul, map_inv, H]
      group)
  refine ⟨e' * (M'.j q)⁻¹, by simp [(M'.ex _).2 ⟨q, rfl⟩, he'], fun a r h => ?_⟩
  have h5 := hβ (q⁻¹ * a * q)
  rw [hq] at h5
  have : c' e' (q⁻¹ * a * q) = r := M.inj (by
    rw [← h, show a = q * (q⁻¹ * a * q) * q⁻¹ by group, h5]
    group)
  change _ * M'.j a * _ = M'.j r
  rw [← this, H', map_mul, map_mul, map_inv]
  group
end ProPGrothendieck.MeasureValuedCocycles
