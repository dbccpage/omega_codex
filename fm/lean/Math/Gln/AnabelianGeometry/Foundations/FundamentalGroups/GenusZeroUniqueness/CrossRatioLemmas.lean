import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioCocycle

open B CrossRatioConstants

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem tM_sub_cM_ne_zero₂ (ai : k') : HR.tM l a - HR.cM l a ai ≠ 0 := by
  have e : HR.tM l a - HR.cM l a ai = algebraMap (RatFunc k') (HR.MarkedLineTower l a)
      (algebraMap (Polynomial k') (RatFunc k') (Polynomial.X - Polynomial.C ai)) := by
    simp [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  rw [e]
  refine (map_ne_zero_iff _ (algebraMap (RatFunc k') (HR.MarkedLineTower l a)).injective).2 ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k') (RatFunc k'))).2
    (Polynomial.X_sub_C_ne_zero ai)

theorem mult [IsAlgClosed k'] (ρ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hf : HR.FixesLineCoordinate l a ρ) (gs : k' ≃+* k')
    (hc : ∀ c, ρ (HR.cM l a c) = HR.cM l a (gs c)) {ai : k'} (hai : gs ai = ai) {N : ℕ} (hN : 0 < N)
    (y : HR.MarkedLineTower l a) (hy : y ^ N = HR.tM l a - HR.cM l a ai) : ∃ ζ : k', ρ y = HR.cM l a ζ * y := by
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow hN.ne'] at hy; exact tM_sub_cM_ne_zero₂ ai hy.symm
  have hq : (ρ y / y) ^ N = HR.cM l a 1 := by
    rw [div_pow, ← map_pow, hy, map_sub, hc, hai, hf, div_self (tM_sub_cM_ne_zero₂ ai), cM_one]
  obtain ⟨ζ, hζ⟩ := const_of_pow hN _ _ hq
  exact ⟨ζ, by rw [← hζ, div_mul_cancel₀ _ hy0]⟩

theorem gr {K : Type} [Field K] (p l c₀ : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (g : HE.GK K) (hg : ∀ z ∈ HE.kSet (K := K) p, g z = z) {ai am am' r rh1 rh2 ζ1 ζ2 : HE.Cl K}
    (h1n : am ≠ ai) (h2n : am' ≠ ai)
    (hr : r ^ (l ^ c₀) = (am - ai) / (am' - ai)) (h1 : rh1 ^ (l ^ c₀) = am - ai)
    (h2 : rh2 ^ (l ^ c₀) = am' - ai) (hz1 : g rh1 = ζ1 * rh1) (hz2 : g rh2 = ζ2 * rh2) :
    g r = ζ1 / ζ2 * r := by
  have hs1 : am - ai ≠ 0 := sub_ne_zero.2 h1n
  have hs2 : am' - ai ≠ 0 := sub_ne_zero.2 h2n
  have hr1 : rh1 ≠ 0 := by intro h; rw [h, zero_pow (pow_pos hl.pos _).ne'] at h1; exact hs1 h1.symm
  have hr2 : rh2 ≠ 0 := by intro h; rw [h, zero_pow (pow_pos hl.pos _).ne'] at h2; exact hs2 h2.symm
  have hz2n : ζ2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hz2
    exact hr2 ((map_eq_zero_iff g g.injective).1 hz2)
  set μ := r * rh2 / rh1 with hμ
  have hμN : μ ^ (l ^ c₀) = 1 := by
    rw [hμ, div_pow, mul_pow, hr, h1, h2]
    field_simp
  have hgμ : g μ = μ := hg μ (mu_kSet p l c₀ hp hl hpl μ hμN)
  have hrμ : r = μ * rh1 / rh2 := by rw [hμ]; field_simp
  rw [hrμ, map_div₀, map_mul, hgμ, hz1, hz2]
  field_simp

end CrossRatioCocycle
end G
end PadicSections
