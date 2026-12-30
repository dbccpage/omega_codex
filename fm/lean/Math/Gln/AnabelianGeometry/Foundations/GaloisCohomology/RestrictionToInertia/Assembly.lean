import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FrobeniusPolynomialValue
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.CharacterSubspace
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.LocalCase

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

theorem res_of (hD : DecompositionElementUniformPower) (hL : InertiaConjugationActsByPower) : FrobeniusPowerResidueInclusion := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL' Om _ _ ep y ga hG
  obtain ⟨hAC, hAlg, hep, hy, hga⟩ := hG.1
  have hQ : ∃ m, 1 ≤ m ∧ Nat.card kk ^ n = p ^ m := by
    letI := Fintype.ofFinite kk
    obtain ⟨f, -, hcard⟩ := FiniteField.card kk p
    refine ⟨(f : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero f.ne_zero (by omega)), ?_⟩
    rw [Nat.card_eq_fintype_card, hcard, pow_mul]
  set Q := Nat.card kk ^ n with hQdef
  have hQ2 : 2 ≤ Q := by
    obtain ⟨m, hm, hQm⟩ := hQ
    rw [hQm]
    exact le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hy0 : y ≠ 0 := resBas_y_ne hQ2 hb hy
  obtain ⟨N₁, hN₁, hdec⟩ := hD p kk K hK S hSf hSP n hn b hb Om ep y ga hG
  refine ⟨N₁ * (Q - 1), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
    fun N hN => ⟨p + 1, fun l hl hpl _ io => ?_⟩⟩
  have hlp : l ≠ p := by omega
  refine ⟨resSub om io ep y S, rfl, fun ka hka => ?_⟩
  obtain ⟨a1, a2, ⟨E, hE, a3⟩, a4, a5⟩ := hka
  rw [aeval_Ph_X_pow_sub_C_pow_apply]
  set G := ga ^ N with hGdef
  have hnorm := resBas2_normal_iff hQ hy0 hy
  have hGc : ∀ x ∈ kO Om p, G x = x ^ (Q ^ N) := pow_apply_eq_pow_pow_of_mem_kO hga N
  have hQ1 : (Q - 1) ∣ N := dvd_trans (dvd_mul_left _ _) hN
  have hchi : chi om io ep y ga ^ N = 1 := resBas3_chi_pow hQ io hep hy0 hy ga hQ1
  have hoff : ∀ g : Om ≃ₐ[K] Om, ¬ FixesRootAndConstants p y g →
      chi om io ep y ga ^ N * ka (G * g * G⁻¹) - ((Q : ℕ) : ZMod l) ^ N * ka g = 0 := by
    intro g hg
    rw [a1 g hg, a1 _ (fun h => hg ((hnorm G g).1 h))]; ring
  refine ⟨hoff, fun h₁ h₂ h1 h2 => ?_, ?_, fun w hw _ h hh => ?_, fun g h hg hh => ?_⟩
  · have e : G * (h₁ * h₂) * G⁻¹ = (G * h₁ * G⁻¹) * (G * h₂ * G⁻¹) := by group
    simp only
    rw [e, a2 _ _ ((hnorm G h₁).2 h1) ((hnorm G h₂).2 h2), a2 _ _ h1 h2]; ring
  · obtain ⟨E', hE', hle, hfixc⟩ := resBas4_level G E
    refine ⟨E', hE', fun h hh => ?_⟩
    simp only
    rw [a3 h (fun x hx => hh x (hle hx)), a3 _ (hfixc h hh)]; ring
  · by_cases hH : FixesRootAndConstants p y h
    swap
    · exact hoff h hH
    simp only
    by_cases hS : w.comap (algebraMap K Om) ∈ S
    · obtain ⟨h1, hh1, hkeep⟩ := hdec w hw hS
      obtain ⟨j, hj⟩ := hN
      obtain ⟨ht, hht, hτ⟩ := exists_fixesRootAndConstants_mul_pow_pow_eq hQ hy0 hy ga h1 hh1 N₁ ((Q - 1) * j)
      have hNe : N₁ * ((Q - 1) * j) = N := by rw [hj]; ring
      rw [hNe] at hτ
      set τ := (h1 * ga ^ N₁) ^ ((Q - 1) * j) with hτdef
      have hτk := pow_apply_mem_iff_of_apply_mem_iff (h1 * ga ^ N₁) w hkeep ((Q - 1) * j)
      have hτc : ∀ x ∈ kO Om p, τ x = x ^ (Q ^ N) := by
        intro x hx
        rw [hτ, AlgEquiv.mul_apply, ← hGdef, hht.2 _ (algEquiv_map_mem_kO G hx), hGc x hx]
      have hloc := hL p kk K Om hAC hAlg om Q l io ep y S hl hlp ka ⟨a1, a2, ⟨E, hE, a3⟩, a4, a5⟩
        w τ (Q ^ N) (fun g hg => resBas2_normal hQ hy0 hy τ g hg) hτk hτc h hH hh
      have e : τ * h * τ⁻¹ = ht * (G * h * G⁻¹) * ht⁻¹ := by rw [hτ, ← hGdef]; group
      rw [e] at hloc
      have heq := a5 ht (G * h * G⁻¹) hht.2 ((hnorm G h).2 hH)
      rw [resBas3_chi_H io hep hy0 hht, mul_one, hloc] at heq
      rw [hchi, ← heq]; push_cast; ring
    · rw [a4 w hw hS h hh, a4 (resBas4_push G w) (resBas4_ne_top G hw)
        (by rw [resBas4_comap]; exact hS) _ (inO_conj_push G h hh)]; ring
  ·
    simp only
    have hGr : ∀ c : Om, c ^ (Q - 1) = 1 → G c = c := by
      intro c hc
      rw [hGc c (mem_kO_of_pow_sub_one_eq_one hQ hc)]
      refine pow_pow_eq_self_of_pow_eq_self₆ ?_ N
      calc c ^ Q = c ^ (Q - 1) * c := by rw [← pow_succ]; congr 1; omega
        _ = c := by rw [hc, one_mul]
    have hg' : ∀ x ∈ kO Om p, (G * g * G⁻¹) x = x := by
      intro x hx
      simp only [AlgEquiv.mul_apply]
      rw [hg _ (algEquiv_map_mem_kO G⁻¹ hx), resBas_mul_inv]
    have hchig : chi om io ep y (G * g * G⁻¹) = chi om io ep y g := by
      unfold chi
      rw [resBas2_ratio_conj hQ hy0 hy G g hGr hg]
    have e : G * (g * h * g⁻¹) * G⁻¹ = (G * g * G⁻¹) * (G * h * G⁻¹) * (G * g * G⁻¹)⁻¹ := by group
    have e1 := a5 _ _ hg' ((hnorm G h).2 hh)
    rw [hchig] at e1
    have e2 := a5 g h hg hh
    rw [e]
    linear_combination chi om io ep y ga ^ N * e1 - ((Q : ℕ) : ZMod l) ^ N * e2

end LFunctionModPrime
end G
end PadicSections
