import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.Construction

namespace PadicSections
namespace G

variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]

theorem exists_algEquiv_kummer_isPrimitiveRoot [Algebra.IsAlgebraic F A] (W : ValuationSubring A) {p : ℕ} (hp : p.Prime)
    (hchar : ∀ n : ℕ, ¬ p ∣ n → (n : A) ≠ 0) {t : F} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap F A t) < 1)
    (hpar : ∀ x : F, x ≠ 0 → ∃ n : ℤ,
      W.valuation (algebraMap F A x) = W.valuation (algebraMap F A t) ^ n)
    (hμ : ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ ω : A, ω ^ N = 1 → ∃ c : F, algebraMap F A c = ω) :
    ∃ σ : A ≃ₐ[F] A, ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∀ y : A, y ^ N = algebraMap F A t →
      IsPrimitiveRoot (σ y / y) N := by
  obtain ⟨y, ζ, h0, hS, hζ, hζS⟩ := exists_compatible_roots_and_primitiveRoots hp hchar (algebraMap F A t)
  obtain ⟨Φ, hΦ⟩ := exists_algHom_apply_eq_root_of_unity_mul W ht0 hvt hpar p y ζ h0 hS (fun k => (hζ k).pow_eq_one) hζS
  let σ : A ≃ₐ[F] A := AlgEquiv.ofBijective Φ (Algebra.IsAlgebraic.algHom_bijective Φ)
  refine ⟨σ, fun N hN hpN z hz => ?_⟩
  have hyN := pow_primeToCofinalChain_eq_of_compatible h0 hS
  obtain ⟨c, hc⟩ := primeToCofinalChain_dvd (p := p) hN hpN
  set K := N
  have ht0' : algebraMap F A t ≠ 0 := by simpa using ht0
  have hy0 : y K ≠ 0 := by
    intro h; have := hyN K; rw [h, zero_pow (primeToCofinalChain_pos p K).ne'] at this; exact ht0' this.symm
  set y' := y K ^ c with hy'
  have hy'N : y' ^ N = algebraMap F A t := by rw [hy', ← pow_mul, mul_comm, ← hc, hyN]
  have hy'0 : y' ≠ 0 := pow_ne_zero _ hy0
  set ω := z / y' with hω
  have hωN : ω ^ N = 1 := by rw [hω, div_pow, hz, hy'N, div_self ht0']
  obtain ⟨c0, hc0⟩ := hμ N hN hpN ω hωN
  have hσω : σ ω = ω := by rw [← hc0]; exact σ.commutes c0
  have hzω : z = ω * y' := by rw [hω, div_mul_cancel₀ _ hy'0]
  have hσy' : σ y' = ζ K ^ c * y' := by
    show Φ (y K ^ c) = _
    rw [map_pow, hΦ, mul_pow]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hz; exact ht0' hz.symm
  have : σ z / z = ζ K ^ c := by
    rw [hzω, map_mul, hσω, hσy', ← hzω]
    field_simp
    rw [hzω]; ring
  rw [this]
  exact (hζ K).pow (primeToCofinalChain_pos p K) (by rw [hc, mul_comm])

end G
end PadicSections
