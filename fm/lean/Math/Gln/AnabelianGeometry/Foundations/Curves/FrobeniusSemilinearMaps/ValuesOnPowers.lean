import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace PsiValuesOnPowers

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [NeZero p] [CharP K p] (Dq : PsiSemilinearData.Dat K p)
  (hsi : ∀ x, Dq.si x = x ^ p)
include hsi

theorem psi_dec (b : Fin p → K) :
    PsiSemilinearData.psi Dq (∑ i, b i ^ p * Dq.y ^ (i : ℕ)) = b ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ := by
  have h : (∑ i, b i ^ p * Dq.y ^ (i : ℕ)) = (Equiv.ofBijective _ Dq.dec) b := by
    rw [Equiv.ofBijective_apply]; simp only [hsi]
  unfold PsiSemilinearData.psi
  rw [h, Equiv.symm_apply_apply]

theorem exp (x : K) : ∃ b : Fin p → K, x = ∑ i, b i ^ p * Dq.y ^ (i : ℕ) := by
  obtain ⟨b, hb⟩ : ∃ b, (Equiv.ofBijective _ Dq.dec).symm x = b := ⟨_, rfl⟩
  have h := Equiv.ofBijective_apply_symm_apply _ Dq.dec x
  rw [hb] at h
  simp only [hsi] at h
  exact ⟨b, h.symm⟩

omit hsi in
def psiAddMonoidHom₂ : K →+ K :=
  AddMonoidHom.mk' (PsiSemilinearData.psi Dq) (fun a b => (SemilinearSection.semi_holds K p Dq a b 0).1)

omit hsi in
theorem psiAddMonoidHom_apply (x : K) : psiAddMonoidHom₂ Dq x = PsiSemilinearData.psi Dq x := rfl

theorem psi_smul (c x : K) : PsiSemilinearData.psi Dq (c ^ p * x) = c * PsiSemilinearData.psi Dq x := by
  rw [← hsi]; exact (SemilinearSection.semi_holds K p Dq x x c).2

theorem psi_y_pow_eq_ite₂ (i : ℕ) (hi : i < p) : PsiSemilinearData.psi Dq (Dq.y ^ i) = if i = 0 then 1 else 0 := by
  have h : Dq.y ^ i = ∑ k : Fin p, ((Pi.single (⟨i, hi⟩ : Fin p) (1 : K) : Fin p → K) k) ^ p * Dq.y ^ (k : ℕ) := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin p)]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_pow (NeZero.ne p), zero_mul]
    · simp
  rw [h, psi_dec Dq hsi]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [if_neg h0, Pi.single_eq_of_ne]; intro he; exact h0 (congrArg Fin.val he).symm

omit hsi in
theorem cast_pow (n : ℕ) : ((n : K)) ^ p = n := by
  have h := map_natCast (frobenius K p) n
  rwa [frobenius_def] at h

theorem psi_y_sub_pow_pow_eq_neg_pow (B : K) (k : ℕ) (hk : k < p) :
    PsiSemilinearData.psi Dq ((Dq.y - B ^ p) ^ k) = (-B) ^ k := by
  have hB : -B ^ p = (-B) ^ p := by rw [neg_pow, neg_one_pow_char K p, neg_one_mul]
  rw [sub_eq_add_neg, hB, add_pow, ← psiAddMonoidHom_apply, map_sum]
  have e : ∀ i ∈ Finset.range (k + 1), psiAddMonoidHom₂ Dq (Dq.y ^ i * ((-B) ^ p) ^ (k - i) * (k.choose i : K)) =
      if i = 0 then (-B) ^ k else 0 := by
    intro i hi
    have hik : i < p := by rw [Finset.mem_range] at hi; omega
    have : Dq.y ^ i * ((-B) ^ p) ^ (k - i) * (k.choose i : K) =
        ((-B) ^ (k - i) * (k.choose i : K)) ^ p * Dq.y ^ i := by
      rw [mul_pow, cast_pow (K := K) (p := p), ← pow_mul, ← pow_mul, mul_comm (k - i) p]; ring
    rw [this, psiAddMonoidHom_apply, psi_smul Dq hsi, psi_y_pow_eq_ite₂ Dq hsi i hik]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range (k + 1)) 0]
  simp

theorem exists_decomposition_sub_pow (B : K) (x : K) : ∃ c : Fin p → K, x = ∑ k, c k ^ p * (Dq.y - B ^ p) ^ (k : ℕ) := by
  set t := Dq.y - B ^ p with ht
  let S : AddSubmonoid K :=
    { carrier := {x | ∃ c : Fin p → K, x = ∑ k, c k ^ p * t ^ (k : ℕ)}
      zero_mem' := ⟨0, by simp [zero_pow (NeZero.ne p)]⟩
      add_mem' := by
        rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
        refine ⟨c + d, ?_⟩
        simp only [Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib] }
  have hone : ∀ (e : K) (m : ℕ), m < p → e ^ p * t ^ m ∈ S := by
    intro e m hm
    refine ⟨Pi.single (⟨m, hm⟩ : Fin p) e, ?_⟩
    rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin p)]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_pow (NeZero.ne p), zero_mul]
    · simp
  have hy : Dq.y = t + B ^ p := by rw [ht]; ring
  have hterm : ∀ (a : K) (i : ℕ), i < p → a ^ p * Dq.y ^ i ∈ S := by
    intro a i hi
    rw [hy, add_pow, Finset.mul_sum]
    apply AddSubmonoid.sum_mem
    intro m hm
    have hmp : m < p := by rw [Finset.mem_range] at hm; omega
    have : a ^ p * (t ^ m * (B ^ p) ^ (i - m) * (i.choose m : K)) =
        (a * B ^ (i - m) * (i.choose m : K)) ^ p * t ^ m := by
      rw [mul_pow, mul_pow, cast_pow (K := K) (p := p), ← pow_mul, ← pow_mul, mul_comm (i - m) p]; ring
    rw [this]; exact hone _ m hmp
  obtain ⟨b, rfl⟩ := exp Dq hsi x
  exact AddSubmonoid.sum_mem S (fun i _ => hterm (b i) i i.2)

end PsiValuesOnPowers
end G
end PadicSections
