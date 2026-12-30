import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield

noncomputable section

namespace PadicSections
namespace G
namespace SplitMonicPairAssembly

open HE LineArithmeticStep ChebotarevFiniteFieldSplit Polynomial

variable {A : Type} [Field A]

theorem conjugatePoly_monic (q d : ℕ) (a : A) : (gq q d a).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem frobeniusOrbitPolynomial_natDegree (q d : ℕ) (a : A) : (gq q d a).natDegree = d := by
  unfold gq
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem frobeniusOrbitPolynomial_eval (q d : ℕ) (a z : A) : (gq q d a).eval z = ∏ i ∈ Finset.range d, (z - a ^ (q ^ i)) := by
  unfold gq
  rw [eval_prod]
  simp

theorem exists_eq_pow_of_conjugatePoly_eval_eq_zero {q d : ℕ} {a z : A} (h : (gq q d a).eval z = 0) :
    ∃ i < d, z = a ^ (q ^ i) := by
  rw [frobeniusOrbitPolynomial_eval, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, Finset.mem_range.1 hi, sub_eq_zero.1 h⟩

theorem conjugatePoly_eval_ne_zero {q d : ℕ} {a z : A} (h : ∀ i < d, a ^ (q ^ i) ≠ z) : (gq q d a).eval z ≠ 0 := by
  intro h0
  obtain ⟨i, hi, hz⟩ := exists_eq_pow_of_conjugatePoly_eval_eq_zero h0
  exact h i hi hz.symm

theorem conjugatePoly_coeff_pow_eq (p : ℕ) [Fact p.Prime] [CharP A p] (f d : ℕ) (a : A)
    (ha : a ^ ((p ^ f) ^ d) = a) (n : ℕ) : (gq (p ^ f) d a).coeff n ^ (p ^ f) = (gq (p ^ f) d a).coeff n := by
  set fr : A →+* A := iterateFrobenius A p f with hfr
  have hfrx : ∀ y, fr y = y ^ (p ^ f) := fun y => by rw [hfr, iterateFrobenius_def]
  have hmap : (gq (p ^ f) d a).map fr = gq (p ^ f) d a := by
    unfold gq
    rw [Polynomial.map_prod]
    have hh : ∀ i, (X - C (a ^ ((p ^ f) ^ i))).map fr = X - C (a ^ ((p ^ f) ^ (i + 1))) := by
      intro i
      rw [Polynomial.map_sub, map_X, map_C, hfrx, ← pow_mul, ← pow_succ]
    simp only [hh]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [Finset.prod_range_succ (fun i => X - C (a ^ ((p ^ f) ^ (i + 1)))),
        Finset.prod_range_succ' (fun i => X - C (a ^ ((p ^ f) ^ i))), pow_zero, pow_one, ha]
  have := congrArg (fun P => P.coeff n) hmap
  simp only [coeff_map, hfrx] at this
  exact this

end SplitMonicPairAssembly
end G
end PadicSections

namespace PadicSections
namespace G
namespace SplitMonicPairAssembly

open HE LineArithmeticStep ChebotarevFiniteFieldSplit Polynomial

theorem splitMonicPairOfChebotarev_of (hC : ChebotarevTwoPoints) (hA : FiniteFieldSymbolIdentity) : SplitMonicPairOfChebotarev := by
  intro hCh p l _ hl hpl k' hk' hmu N hN Si hSi w₀ hw₀ w₁ hw₁
  have hchar : CharP (RatFuncZModClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective p
  obtain ⟨f, b, s, d, d', a, a', hf, hFk, hlb, hs, hw0s, hw1s, hO, hO', hsd, hsd', hld', hdd,
    hAv, hAv', hPh, hSp, hSp'⟩ := hC hCh p l hl hpl k' hk' hmu N hN Si hSi w₀ hw₀ w₁ hw₁
  have hco : ∀ (e : ℕ) (c : RatFuncZModClosure p), c ^ ((p ^ f) ^ e) = c → ∀ n,
      (gq (p ^ f) e c).coeff n ∈ k' := by
    intro e c hc n
    have h := conjugatePoly_coeff_pow_eq p f e c hc n
    exact hFk _ ⟨f, hf, h⟩ h
  refine ⟨gq (p ^ f) d a, gq (p ^ f) d' a', conjugatePoly_monic _ _ _, conjugatePoly_monic _ _ _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [frobeniusOrbitPolynomial_natDegree]; exact hO.1
  · rw [frobeniusOrbitPolynomial_natDegree]; exact hO'.1
  · exact fun n => ⟨hco d a hO.2.1 n, hco d' a' hO'.2.1 n⟩
  · intro c hc W hW
    rw [eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := exists_eq_pow_of_conjugatePoly_eval_eq_zero hc
      exact hSp i hi W hW
    · obtain ⟨i, hi, rfl⟩ := exists_eq_pow_of_conjugatePoly_eval_eq_zero hc
      exact hSp' i hi W hW
  · exact conjugatePoly_eval_ne_zero fun i hi => (hAv i hi).1
  · exact conjugatePoly_eval_ne_zero fun i hi => (hAv' i hi).1
  · exact fun w hw => ⟨conjugatePoly_eval_ne_zero fun i hi => (hAv i hi).2 w hw,
      conjugatePoly_eval_ne_zero fun i hi => (hAv' i hi).2 w hw⟩
  · exact hA p l hl hpl f hf b hlb s hs w₀ w₁ hw0s hw1s a a' d d' hO hO' hsd hsd' hld' hdd hAv
      hAv' hPh

end SplitMonicPairAssembly
end G
end PadicSections
