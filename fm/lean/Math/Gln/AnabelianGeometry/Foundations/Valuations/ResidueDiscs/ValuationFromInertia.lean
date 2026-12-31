import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def InertiaCongruenceCore : Prop :=
  ConstantPlacesFixed →
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t → ∃ γ : Om, γ ≠ 0 ∧
          (∃ (a : ℤ) (m : ℕ), (O.valuation (ev g) / O.valuation γ ^ (l ^ c)) ^ (ringChar k ^ m) =
            O.valuation (algebraMap K Om t) ^ ((ringChar k ^ m : ℕ) * iV s Q P0 P1 V + (l ^ c : ℕ) * a)) ∧
          ∀ τ : Om ≃ₐ[K] Om, MemInertiaGroupOfValuation O τ → T τ = 0 →
            O.valuation (τ γ * ev (v τ) - γ) < O.valuation γ

theorem ringChar_prime_of_frobeniusSemilinearFiniteOrbits {k K : Type} [Field k] [Field K] [Algebra k K] {Q : ℕ} {s : ConstantPreservingAut₃ k K}
    (hs : IsFrobeniusSemilinearFiniteOrbits Q s) : (ringChar k).Prime := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · exact h
  · exfalso
    obtain ⟨⟨d, hd, hQ⟩, h2, -⟩ := hs
    have := h2 0
    rw [hQ, h, zero_pow (by omega), pow_zero, map_zero, map_zero] at this
    exact zero_ne_one this

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

theorem val_of_core (h : InertiaCongruenceCore) : ValueAtValuationRing := by
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE T v hTadd hv O V hOV t ht
  obtain ⟨γ, hγ, ⟨a, m, ha⟩, hin⟩ := h hC k K hK Q s hs l c hl hc hlk Om F act eta xP cP ev
    P0 P1 g E Tl tl hSet hE T v hTadd hv O V hOV t ht
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  have hp := ringChar_prime_of_frobeniusSemilinearFiniteOrbits hs
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP Om (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k Om).injective (ringChar k)
  set p := ringChar k with hpdef
  set N : ℕ := p ^ m with hN
  have hN0 : 0 < N := pow_pos hp.pos m
  have ht0 : algebraMap K Om t ≠ 0 := (map_ne_zero _).2 (ne_zero_of_isUnif₅ ht)
  obtain ⟨b0, hb0⟩ := IsAlgClosed.exists_pow_nat_eq ((algebraMap K Om t) ^ a) hN0
  have hb00 : b0 ≠ 0 := by
    rintro rfl; rw [zero_pow hN0.ne'] at hb0; exact zpow_ne_zero a ht0 hb0.symm
  have hfix : ∀ τ : Om ≃ₐ[K] Om, τ b0 = b0 := by
    intro τ
    have h1 : (τ b0 - b0) ^ N = 0 := by
      rw [hN, sub_pow_char_pow, ← map_pow, hb0, map_zpow₀, AlgEquiv.commutes, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff hN0.ne' |>.1 h1)
  have hw : O.valuation (algebraMap K Om t) ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hvb : O.valuation b0 ^ N = O.valuation (algebraMap K Om t) ^ a := by
    rw [← map_pow, hb0, map_zpow₀]
  refine ⟨ev g / (b0 * γ) ^ (l ^ c), b0 * γ, ?_, mul_ne_zero hb00 hγ, ?_, ?_, ?_⟩
  · have hevg : ev g ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div, zero_pow hN0.ne'] at ha
      exact zpow_ne_zero _ hw ha.symm
    exact div_ne_zero hevg (pow_ne_zero _ (mul_ne_zero hb00 hγ))
  · rw [div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hb00 hγ))]
  · apply (pow_left_inj₀ (zero_le) (zero_le) hN0.ne').mp
    have e3 : (O.valuation (algebraMap K Om t) ^ a) ^ (l ^ c) =
        O.valuation (algebraMap K Om t) ^ (((l ^ c : ℕ) : ℤ) * a) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    have e4 : (O.valuation (algebraMap K Om t) ^ iV s Q P0 P1 V) ^ N =
        O.valuation (algebraMap K Om t) ^ ((N : ℤ) * iV s Q P0 P1 V) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [map_div₀, map_pow, map_mul, mul_pow, div_mul_eq_div_div_swap, div_pow, ha, ← pow_mul,
      mul_comm (l ^ c) N, pow_mul, hvb, e3, e4, zpow_add₀ hw, mul_div_cancel_right₀ _ (zpow_ne_zero _ hw)]
  · intro τ hτ hT
    have e1 : τ (b0 * γ) * ev (v τ) - b0 * γ = b0 * (τ γ * ev (v τ) - γ) := by
      rw [map_mul, hfix τ]; ring
    rw [e1, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hin τ hτ hT) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb00))

end FrobeniusTraceConstantExtension
end G
end PadicSections
