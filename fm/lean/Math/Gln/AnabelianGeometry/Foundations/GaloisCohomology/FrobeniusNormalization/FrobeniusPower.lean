import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.FieldSizeExponents
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.ExponentDifferences
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Rationality

noncomputable section

namespace PadicSections
namespace G

open HE

private theorem coprime_pow_sub_one_prime {p A : ℕ} (hp : p.Prime) (hA : 0 < A) :
    Nat.Coprime (p ^ A - 1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h1 : 1 ≤ p ^ A := Nat.one_le_pow _ _ hp.pos
  have h2 : p ∣ p ^ A := dvd_pow_self p hA.ne'
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right h1 h2).1 h))

private theorem pow_pow_eq_self_of_pow_succ_dvd {K : Type} [Field K] {p l A e : ℕ} (hp : p.Prime)
    (hd : l ^ (e + 1) ∣ p ^ A - 1) {x : Cl K} (hx : x ^ (l ^ e) = 1) : x ^ (p ^ A) = x := by
  have h1 : 1 ≤ p ^ A := Nat.one_le_pow _ _ hp.pos
  have h3 : x ^ (l ^ (e + 1)) = 1 := by rw [pow_succ, pow_mul, hx, one_pow]
  obtain ⟨c, hc⟩ := hd
  have h4 : x ^ (p ^ A - 1) = 1 := by rw [hc, pow_mul, h3, one_pow]
  conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, h4, one_mul]


theorem frobeniusPowerOfRelations_holds : FrobeniusPowerOfRelations := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR si si' si₀ si₀' siz siz' n₁ n₁' n₂ n₂' hau hau₀ hauz
    hn₁ hn₂ hr₁ hr₂
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (K := K) (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  choose A hA0 hA using fun b => ConstantFieldTowerCard.exists_Qb_eq_prime_pow (D := D) hp hl hpl (b + 1)
  have hdiv : ∀ b, A b ∣ A (b + 1) := fun b =>
    ConstantFieldTowerCard.exponent_dvd_of_Qb_eq_pow (D := D) hp hl hpl (b + 1) _ _ (hA b) (hA (b + 1))
  have hldiv : ∀ b, l ^ (b + 1) ∣ p ^ A b - 1 := fun b => by
    rw [← hA b]; exact ConstantFieldTowerCard.pow_dvd_Qb_sub_one hp hl hpl hR.2.1 (b + 1)
  have hunb : ∀ M : ℕ, ∃ b, M < A b := by
    intro M
    refine ⟨p * M, ?_⟩
    by_contra hc
    push_neg at hc
    have h1 : p ^ A (p * M) ≤ p ^ M := Nat.pow_le_pow_right hp.pos hc
    have h2 : p ^ M ≤ 2 ^ (p * M) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le M
    have h3 : 2 ^ (p * M + 1) ≤ l ^ (p * M + 1) := Nat.pow_le_pow_left hl.two_le _
    have h4 : l ^ (p * M + 1) ≤ p ^ A (p * M) - 1 :=
      Nat.le_of_dvd (by have := Nat.one_lt_pow (hA0 (p * M)).ne' hp.one_lt; omega) (hldiv _)
    have h5 : 2 ^ (p * M) < 2 ^ (p * M + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  choose j hj hjx using fun b => TwistFrobeniusPower.frob_pow hau (hA0 b)
  choose j₀ hj₀ hj₀x using fun b => TwistFrobeniusPower.frob_pow hau₀ (hA0 b)
  choose jz hjz hjzx using fun b => TwistFrobeniusPower.frob_pow hauz (hA0 b)
  have hjc : ∀ b, j (b + 1) % A b = j b := fun b =>
    FrobeniusExponentCompatibility.frobenius_exponent_mod_compat (hA0 b) (hdiv b) (hj b) (hjx b) (hjx (b + 1))
  have hj₀c : ∀ b, j₀ (b + 1) % A b = j₀ b := fun b =>
    FrobeniusExponentCompatibility.frobenius_exponent_mod_compat (hA0 b) (hdiv b) (hj₀ b) (hj₀x b) (hj₀x (b + 1))
  have hjzc : ∀ b, jz (b + 1) % A b = jz b := fun b =>
    FrobeniusExponentCompatibility.frobenius_exponent_mod_compat (hA0 b) (hdiv b) (hjz b) (hjzx b) (hjzx (b + 1))
  choose ze hze using fun b => FrobeniusExponentCompatibility.prim (K := K) (p := p) (hA0 b)
  have hzeq : ∀ b, ze b ^ (Qb l D (b + 1) - 1) = 1 := fun b => by rw [hA b]; exact (hze b).pow_eq_one
  have hJ : ∀ (jj : ℕ → ℕ), (∀ b, jj b < A b) → (∀ b, jj (b + 1) % A b = jj b) →
      ∀ (s : HE.Cl K → HE.Cl K) (n n' : ℤ), n ≠ 0 →
      (∀ b, ∀ x : HE.Cl K, x ^ (p ^ A b) = x → s x = x ^ (p ^ jj b)) →
      TwistPowerRelation l D s siz n n' →
      ∃ i : ℤ, ∀ b, (A b : ℤ) ∣ i - (jj b : ℤ) + (jz b : ℤ) := by
    intro jj hjj hjjc s n n' hn hsx hr
    set J : ℕ → ℕ := fun b => (jj b + (A b - jz b)) % A b with hJdef
    have hd : ∀ b, ((p ^ A b - 1 : ℕ) : ℤ) ∣ n * (p : ℤ) ^ J b - n' := fun b =>
      ExponentDifferenceCongruence.rel_dvd (hA0 b) (hjz b) (hsx b) (hjzx b) (hze b) (hr (b + 1) (by omega) _ (hzeq b))
    have hn' : n' ≠ 0 := by
      intro h0
      obtain ⟨b, hb⟩ := hunb n.natAbs
      have h := hd b
      rw [h0, sub_zero] at h
      have h' : (p ^ A b - 1) ∣ n.natAbs * p ^ J b := by
        have := Int.natAbs_dvd_natAbs.2 h
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have h'' := (Nat.Coprime.pow_right (J b) (coprime_pow_sub_one_prime hp (hA0 b))).dvd_of_dvd_mul_right h'
      have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 hn) h''
      have h4 : A b < p ^ A b := Nat.lt_pow_self hp.one_lt
      omega
    have hJc : ∀ b, J (b + 1) % A b = J b := fun b =>
      ExponentDifferenceCongruence.exponent_difference_mod_compat (hA0 b) (hdiv b) (hjz b) (hjz (b + 1)) (hjjc b) (hjzc b) (hjj b)
    obtain ⟨i, hi, -⟩ := freeRat_holds p 1 n n' A J hp one_pos hn hn' hA0 hdiv hunb
      (fun b => Nat.mod_lt _ (hA0 b)) hJc (fun b => by rw [Nat.gcd_one_left, Nat.div_one]; exact hd b)
    refine ⟨i, fun b => ?_⟩
    have hx : (A b : ℤ) ∣ ((jj b + (A b - jz b) : ℕ) : ℤ) - (J b : ℤ) :=
      Nat.modEq_iff_dvd.1 (Nat.mod_modEq _ _)
    have hy : (A b : ℤ) ∣ i - (J b : ℤ) := (hi b).dvd
    obtain ⟨c1, hc1⟩ := hx
    obtain ⟨c2, hc2⟩ := hy
    refine ⟨c2 - c1 + 1, ?_⟩
    push_cast [Nat.cast_sub (hjz b).le] at hc1
    linear_combination hc2 - hc1
  obtain ⟨i₁, hi₁⟩ := hJ j hj hjc si n₁ n₁' hn₁ hjx hr₁
  obtain ⟨i₂, hi₂⟩ := hJ j₀ hj₀ hj₀c si₀ n₂ n₂' hn₂ hj₀x hr₂
  have key : ∀ b, (A b : ℤ) ∣ (i₁ - i₂) + (j₀ b : ℤ) - (j b : ℤ) := fun b => by
    obtain ⟨c1, h1⟩ := hi₁ b
    obtain ⟨c2, h2⟩ := hi₂ b
    exact ⟨c1 - c2, by linear_combination h1 - h2⟩
  have hfx : ∀ (x : HE.Cl K) (e k : ℕ), x ^ (l ^ e) = 1 → (x ^ (p ^ k)) ^ (p ^ A e) = x ^ (p ^ k) :=
    fun x e k hx => by rw [← pow_mul, mul_comm, pow_mul, pow_pow_eq_self_of_pow_succ_dvd hp (hldiv e) hx]
  rcases le_or_gt 0 (i₁ - i₂) with hk | hk
  · refine ⟨(i₁ - i₂).toNat, Or.inl ?_⟩
    rintro x ⟨e, hxe⟩
    have hfix := pow_pow_eq_self_of_pow_succ_dvd hp (hldiv e) hxe
    rw [hjx e x hfix, hj₀x e _ (hfx x e _ hxe), ← pow_mul, ← pow_add, TwistFrobeniusPower.pow_mod_exp hfix,
      TwistFrobeniusPower.pow_mod_exp hfix ((i₁ - i₂).toNat + j₀ e)]
    have h1 : j e ≡ (i₁ - i₂).toNat + j₀ e [MOD A e] := by
      rw [Nat.modEq_iff_dvd]
      push_cast
      rw [Int.toNat_of_nonneg hk]
      exact key e
    rw [h1]
  · refine ⟨(i₂ - i₁).toNat, Or.inr ?_⟩
    rintro x ⟨e, hxe⟩
    have hfix := pow_pow_eq_self_of_pow_succ_dvd hp (hldiv e) hxe
    rw [hj₀x e x hfix, hjx e _ (hfx x e _ hxe), ← pow_mul, ← pow_add, TwistFrobeniusPower.pow_mod_exp hfix,
      TwistFrobeniusPower.pow_mod_exp hfix ((i₂ - i₁).toNat + j e)]
    have h1 : j₀ e ≡ (i₂ - i₁).toNat + j e [MOD A e] := by
      rw [Nat.modEq_iff_dvd]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      obtain ⟨c, hc⟩ := key e
      exact ⟨-c, by linear_combination -hc⟩
    rw [h1]

end G
end PadicSections
