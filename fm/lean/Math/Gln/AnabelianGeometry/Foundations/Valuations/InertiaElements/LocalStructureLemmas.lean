import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.RootsNearOneLemmas

noncomputable section

namespace PadicSections
namespace G

theorem algEquiv_pow_apply_eq_pow_mod₂ {E A : Type} [Field E] [Field A] [Algebra E A] (x : A ≃ₐ[E] A)
    (M a : ℕ) (b : A) (hb : (x ^ M) b = b) : (x ^ a) b = (x ^ (a % M)) b := by
  have hk : ∀ k : ℕ, ((x ^ M) ^ k) b = b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
  conv_lhs => rw [← Nat.mod_add_div a M]
  rw [pow_add, pow_mul, AlgEquiv.mul_apply, hk]

theorem valuation_eq_one_and_mem_of_pow_eq_one {A : Type} [Field A] (W : ValuationSubring A) {M : ℕ} (hM : M ≠ 0)
    {z : A} (h : z ^ M = 1) : W.valuation z = 1 ∧ z ∈ W := by
  have hv : W.valuation z = 1 := valuation_eq_one_of_pow_eq_one₅ W hM (by rw [← map_pow, h, map_one])
  exact ⟨hv, (ValuationSubring.valuation_le_one_iff _ _).1 hv.le⟩

theorem rootsOfUnity_eq_of_valuation_sub_lt_one₂ {A : Type} [Field A] (W : ValuationSubring A) {M : ℕ} (hM : 0 < M)
    (hs : ∃ s : ℕ, (M : A) * s = 1) {z1 z2 : A} (h1 : z1 ^ M = 1) (h2 : z2 ^ M = 1)
    (hv : W.valuation (z1 - z2) < 1) : z1 = z2 := by
  by_contra hne
  have hz1 : z1 ≠ 0 := by
    rintro rfl; rw [zero_pow hM.ne'] at h1; exact zero_ne_one h1
  set η := z2 * z1⁻¹ with hη
  have hηM : η ^ M = 1 := by rw [hη, mul_pow, inv_pow, h1, h2]; simp
  have hη1 : η ≠ 1 := by
    intro h; apply hne
    have : z2 = z1 := by
      have := congrArg (· * z1) h
      simpa [hη, mul_assoc, inv_mul_cancel₀ hz1] using this
    exact this.symm
  have hv1 := valuation_one_sub_rootOfUnity_eq_one W M hM hs hηM hη1
  have e : z1 - z2 = z1 * (1 - η) := by rw [hη]; field_simp
  have hvz := (valuation_eq_one_and_mem_of_pow_eq_one W hM.ne' h1).1
  rw [e, map_mul, hvz, hv1, one_mul] at hv
  exact lt_irrefl _ hv

variable {K : Type} [Field K]

theorem frobenius_inertia_mul₂ {p : ℕ} (w g : HE.GK K) (s : ValuationSubring (HE.Cl K)) (n : ℕ)
    (hw : HE.InertAt w s) (hg : HE.Fr p g s n) : HE.Fr p (w * g) s n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hw.1, hg.2.1]
  · have hga : g a ∈ s := (hg.2.1 a).2 ha
    have e : (w * g) a - a ^ (p ^ n) = (w (g a) - g a) + (g a - a ^ (p ^ n)) := by
      rw [AlgEquiv.mul_apply]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hw.2 _ hga) (hg.2.2 a ha))

theorem frobenius_mul_inertia {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p] (g w : HE.GK K)
    (s : ValuationSubring (HE.Cl K)) (n : ℕ)
    (hw : HE.InertAt w s) (hg : HE.Fr p g s n) : HE.Fr p (g * w) s n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.2.1, hw.1]
  · have hwa : w a ∈ s := (hw.1 a).2 ha
    have e : (g * w) a - a ^ (p ^ n) = (g (w a) - (w a) ^ (p ^ n)) + (w a - a) ^ (p ^ n) := by
      rw [AlgEquiv.mul_apply, sub_pow_char_pow]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hg.2.2 _ hwa) ?_)
    rw [map_pow]
    exact pow_lt_one₀ zero_le (hw.2 a ha) (pow_pos (Fact.out : p.Prime).pos n).ne'

theorem inertAt_fixes_kSet {p : ℕ} [hp : Fact p.Prime] [CharP (HE.Cl K) p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)) (hg : HE.InertAt g s) :
    ∀ c ∈ HE.kSet (K := K) p, g c = c := by
  rintro c ⟨m, hm, hc⟩
  by_cases h0 : c = 0
  · rw [h0, map_zero]
  have hpm : 2 ≤ p ^ m := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  set M := p ^ m - 1 with hMdef
  have hM : 0 < M := by omega
  have hcast : (M : HE.Cl K) = -1 := by
    rw [hMdef, Nat.cast_sub (by omega), Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
    simp
  have hs : ∃ t : ℕ, (M : HE.Cl K) * t = 1 := ⟨M, by rw [hcast]; ring⟩
  have hcM : c ^ M = 1 := by
    have : c ^ M * c = 1 * c := by
      rw [← pow_succ, hMdef, Nat.sub_add_cancel (by omega), hc, one_mul]
    exact mul_right_cancel₀ h0 this
  have hgM : (g c) ^ M = 1 := by rw [← map_pow, hcM, map_one]
  have hcs : c ∈ s := (valuation_eq_one_and_mem_of_pow_eq_one s hM.ne' hcM).2
  exact rootsOfUnity_eq_of_valuation_sub_lt_one₂ s hM hs hgM hcM (hg.2 c hcs)

end G
end PadicSections
