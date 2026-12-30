import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TameCharacterInjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.CompatibleRootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.DecompositionGroupOrder

namespace PadicSections
namespace G

open Polynomial

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem const_eq_of_valuation_sub_lt_one₇ (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W) {c c' : k}
    (h : W.valuation (algebraMap L T (algebraMap k L c) - algebraMap L T (algebraMap k L c')) < 1) :
    c = c' := by
  by_contra hne
  let i : k →+* T := (algebraMap L T).comp (algebraMap k L)
  have := valuation_const_eq_one₅ i W hk (sub_ne_zero.2 hne)
  rw [map_sub] at this
  change W.valuation (i c - i c') < 1 at h
  rw [this] at h
  exact lt_irrefl _ h

theorem exists_rootOfUnity_congr_uniformizer_quotient [Normal L K] (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    {π : T} (hπK : π ∈ K) (hπ0 : π ≠ 0) {e : ℕ} {t : L}
    (hte : W.valuation (algebraMap L T t) = W.valuation π ^ e)
    (ht1 : W.valuation (algebraMap L T t) < 1) (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) :
    ∃ c : k, c ^ e = 1 ∧ W.valuation (σ π / π - algebraMap L T (algebraMap k L c)) < 1 := by
  have hvπ : W.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have hy0 : algebraMap L T t ≠ 0 := by
    intro h; rw [h, map_zero] at hte; exact pow_ne_zero _ hvπ hte.symm
  have hq := valuation_aut_div_uniformizer_quotient_zpow W K hk hres σ hσW hπK hπ0 (K.algebraMap_mem t) hy0
    (j := (e : ℤ)) (by rw [zpow_natCast]; exact hte)
  rw [AlgEquiv.commutes, div_self hy0, zpow_natCast] at hq
  have hpow : W.valuation ((σ π / π) ^ e - 1) < 1 := by
    have := valuation_inv_sub_one_lt_one₃ W hq
    rwa [one_div, inv_inv] at this
  have hvq : W.valuation (σ π / π) = 1 := by
    rw [map_div₀, valuation_map_uniformizer_eq W K σ hσW hπK hπ0 hte ht1, div_self hvπ]
  have hqK : σ π / π ∈ K := K.div_mem (aut_apply_mem_of_normal K σ hπK) hπK
  obtain ⟨c, hc⟩ := hres _ hqK ((W.valuation_le_one_iff _).1 hvq.le)
  refine ⟨c, ?_, hc⟩
  have hc1 : W.valuation (algebraMap L T (algebraMap k L c)) = 1 :=
    valuation_eq_one_of_sub_lt_one₂ W hvq (valuation_sub_lt_one_symm₃ W hc)
  have hr := (iff_div W hc1).1 hc
  have hq0 : σ π / π ≠ 0 := div_ne_zero ((map_ne_zero σ).2 hπ0) hπ0
  have hc0 : algebraMap L T (algebraMap k L c) ≠ 0 := fun h => by
    rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have hB : W.valuation ((σ π / π) ^ e / (algebraMap L T (algebraMap k L c)) ^ e - 1) < 1 := by
    rw [← div_pow]; exact valuation_pow_sub_one_lt_one₇ W hr e
  have hAB := valuation_div_sub_one_lt_one_of_congr W (map_one _) hpow hB
  have e2 : (σ π / π) ^ e / ((σ π / π) ^ e / (algebraMap L T (algebraMap k L c)) ^ e) =
      (algebraMap L T (algebraMap k L c)) ^ e := by
    have h1 : (σ π / π) ^ e ≠ 0 := pow_ne_zero _ hq0
    have h2 : (algebraMap L T (algebraMap k L c)) ^ e ≠ 0 := pow_ne_zero _ hc0
    field_simp
  rw [e2] at hAB
  apply const_eq_of_valuation_sub_lt_one₇ W hk (c' := 1)
  rw [map_pow, map_pow, map_one, map_one]
  exact hAB

end

end G
end PadicSections
