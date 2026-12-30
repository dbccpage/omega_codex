import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.DegreeChoice
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldChoiceCoeffs

open Polynomial HE LineArithmeticStep ConstantResidueUnique

theorem coeffs (p : ℕ) [Fact p.Prime] (k' : Subfield (RatFuncZModClosure p)) (w₀ : RatFuncZModClosure p)
    (w₁ : Option (RatFuncZModClosure p)) (hw₁ : ∀ w ∈ w₁, ¬ Conj p k' w₀ w) :
    ∃ S : Finset (RatFuncZModClosure p), (∀ x ∈ S, x ∈ k') ∧ ∀ w ∈ w₁, ∀ m : ℕ,
      (∀ x ∈ S, x ^ (p ^ m) = x) → ∀ j : ℕ, w₀ ^ ((p ^ m) ^ j) ≠ w := by
  classical
  rcases w₁ with _ | w
  · exact ⟨∅, by simp, by simp⟩
  have hnc := hw₁ w rfl
  unfold Conj at hnc
  push Not at hnc
  obtain ⟨P, hPk, hP0, hPw⟩ := hnc
  refine ⟨P.support.image P.coeff, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    exact hPk n
  · intro w' hw' m hm j hj
    cases hw'
    have hpz : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hc : ∀ n, P.coeff n ^ (p ^ m) = P.coeff n := by
      intro n
      by_cases hn : n ∈ P.support
      · exact hm _ (Finset.mem_image_of_mem _ hn)
      · rw [Polynomial.notMem_support_iff.mp hn, zero_pow hpz]
    have hc' : ∀ n, P.coeff n ^ (p ^ (m * j)) = P.coeff n := fun n => FrobeniusPeriodicSubfield.iter p (hc n) j
    have e := FrobeniusCommonPeriod.eval_frob p P (m * j) hc' w₀
    rw [hP0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), pow_mul, hj] at e
    exact hPw e.symm

theorem fCh_holds : ChebotarevStepInputs.ExistsFiniteFieldExactPower := by
  classical
  intro p l _ hl hpl k' hk hmu w₀ hw₀ w₁ hw₁ n₀
  have : Fact l.Prime := ⟨hl⟩
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨S, hSk, hSo⟩ := coeffs p k' w₀ w₁ (fun w hw => (hw₁ w hw).2)
  have hw0' : ∃ n, 1 ≤ n ∧ w₀ ^ (p ^ n) = w₀ := hw₀
  obtain ⟨m₀, hm₀, hw0m⟩ := hw0'
  have hw1' : ∃ m₁, 1 ≤ m₁ ∧ ∀ w ∈ w₁, w ^ (p ^ m₁) = w := by
    rcases w₁ with _ | w
    · exact ⟨1, le_rfl, by simp⟩
    · have h : ∃ n, 1 ≤ n ∧ w ^ (p ^ n) = w := (hw₁ w rfl).1
      obtain ⟨n, hn, hw⟩ := h
      exact ⟨n, hn, fun w' hw' => by cases hw'; exact hw⟩
  obtain ⟨m₁, hm₁, hw1m⟩ := hw1'
  set T := n₀.factorial * m₀ * m₁ with hT
  have hT0 : T ≠ 0 := by
    rw [hT]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by omega)) (by omega)
  obtain ⟨f, hf1, hsub, hSf, hA, hE⟩ :=
    FiniteFieldChoiceCore.core p l hl k' hk hmu S hSk (T.factorization l) (n₀ + 2)
  have hne : p ^ f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) hp1)
  have hb := (padicValNat_dvd_iff_le hne).mp hA
  have hTfs : T ∣ f * ordCompl[l] T := by
    have e := Nat.ordProj_mul_ordCompl_eq_self T l
    conv_lhs => rw [← e]
    exact Nat.mul_dvd_mul_right hE _
  have hpow : ∀ x : RatFuncZModClosure p, ∀ m : ℕ, m ∣ T → x ^ (p ^ m) = x → x ^ ((p ^ f) ^ ordCompl[l] T) = x :=
    fun x m hm hx => by rw [← pow_mul]; exact FrobeniusPeriodicSubfield.pow_dvd p hx (hm.trans hTfs)
  refine ⟨f, padicValNat l (p ^ f - 1), ordCompl[l] T, hf1, fun x _ hx => hsub x hx,
    pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd hne, by omega, fun _ => by omega, ?_,
    Nat.ordCompl_pos l hT0, Nat.not_dvd_ordCompl hl hT0, ?_, ?_, ?_, ?_⟩
  · calc n₀ < l ^ n₀ := Nat.lt_pow_self hl.one_lt
      _ ≤ l ^ padicValNat l (p ^ f - 1) := Nat.pow_le_pow_right hl.pos (by omega)
  · exact (Dvd.intro _ (by rw [hT, mul_assoc])).trans hTfs
  · exact hpow w₀ m₀ ⟨n₀.factorial * m₁, by rw [hT]; ring⟩ hw0m
  · exact fun w hw => hpow w m₁ (Dvd.intro_left _ rfl) (hw1m w hw)
  · exact fun w hw j => hSo w hw f hSf j

end FiniteFieldChoiceCoeffs
end G
end PadicSections
