import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.Statement

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open GenusZeroPrimeToP CrossedMapsToPoints

theorem kummerUnits_of_hilbertNinety_of_orders (h90 : HilbertNinetyRootsOfUnity) (hOrd : KummerRadicandOrderDivisible) (hCl : ClassStatement₂) (hFg : SUnitsFinitelyGenerated₂) : AuxiliaryStatementTwentyFive := by
  intro p n hp hn ka' K _ _ _ _ _ hK S hS R hR hRex u0 hu0 d0 b0 hb0 ka hka
  have hcK : CharP K p := charP_of_injective_algebraMap (algebraMap ka' K).injective p
  obtain ⟨S', hS'f, hSS', hS'⟩ := hCl p hp ka' K hK S hS
  obtain ⟨t, h, hh0, hhu, hgen⟩ := hFg p hp ka' K hK S' hS'f
  have key : ∀ x : Fin n × Fin n × Fin n, ∀ D : ℕ, ∃ e : Fin t → ℤ, x ∈ finiteCuspTriples n → 0 < D → d0 ∣ D →
      IsKummerMapOfFunction p D (ka x D) (algebraMap ka' K 1 * ∏ i, h i ^ e i) := by
    intro x D
    by_cases hc : x ∈ finiteCuspTriples n ∧ 0 < D ∧ d0 ∣ D
    swap
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hc⟩
    obtain ⟨hx, hD, hdD⟩ := hc
    obtain ⟨h1, hN, hcoc, hin, -⟩ := hka.1 x hx D hD hdD
    have hp2 : 2 ≤ p := hp.two_le
    have hQ : 1 < p ^ D := Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hD) hp2
    have hM : 0 < p ^ D - 1 := by omega
    have hpM : ¬ p ∣ p ^ D - 1 := by
      intro hd
      have h2 : p ∣ p ^ D := dvd_pow_self p (Nat.pos_iff_ne_zero.mp hD)
      have h3 : p ∣ p ^ D - (p ^ D - 1) := Nat.dvd_sub h2 hd
      rw [show p ^ D - (p ^ D - 1) = 1 by omega] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    obtain ⟨f, hf0, w, hw, hkw⟩ := h90 p hp ka' K hK (p ^ D - 1) hM hpM (ka x D) h1 hN hcoc
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hM.ne'] at hw
      exact hf0 ((algebraMap K (HE.Cl K)).injective (by rw [← hw, map_zero]))
    have hord : ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S → OrdDvd v (p ^ D - 1) f := by
      intro v hv hvS
      refine hOrd p hp ka' K hK (p ^ D - 1) hM hpM f hf0 w hw v hv ?_
      intro W hW g hg
      have hWt : W ≠ ⊤ := by
        rintro rfl
        apply hv
        rw [← hW]
        ext a
        simp [HE.below]
      have h1' := hin W hWt (by rw [hW]; exact hvS) g hg
      rw [hkw g] at h1'
      exact (div_eq_one_iff_eq hw0).mp h1'
    obtain ⟨g0, hg0, hg0v⟩ := hS' (p ^ D - 1) hM f hf0 hord
    have hu0 : f / g0 ^ (p ^ D - 1) ≠ 0 := div_ne_zero hf0 (pow_ne_zero _ hg0)
    obtain ⟨e, he⟩ := hgen _ hu0 hg0v
    refine ⟨e, fun _ _ _ => ?_⟩
    refine ⟨w / algebraMap K (HE.Cl K) g0, ?_, ?_⟩
    · rw [map_one, one_mul, ← he, div_pow, hw, map_div₀, map_pow]
    · intro g
      rw [hkw g, map_div₀, AlgEquiv.commutes]
      have hg0' : algebraMap K (HE.Cl K) g0 ≠ 0 := by
        rw [Ne, map_eq_zero]; exact hg0
      have hgw : g w ≠ 0 := by
        rw [Ne, map_eq_zero_iff g g.injective]; exact hw0
      field_simp
  choose e he using key
  refine ⟨S', hS'f, hSS', t, h, hh0, hhu, fun _ _ => 1, e, ?_⟩
  intro x hx D hD hdD
  exact ⟨one_ne_zero, he x D hx hD hdD⟩

end SUnitKummerRepresentation
end G
end PadicSections
