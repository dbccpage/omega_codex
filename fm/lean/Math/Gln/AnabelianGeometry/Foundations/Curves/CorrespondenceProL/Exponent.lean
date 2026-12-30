import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.FiniteField

noncomputable section

namespace PadicSections
namespace G

theorem exists_goodExponent_of_eq_prime_pow (p : ℕ) [hp : Fact p.Prime] (d Q k : ℕ) (hk : 1 ≤ k) (hQ : Q = p ^ k) :
    ∃ e, HE.IsFactorialSplittingExponent p d Q e := by
  set P := p ^ padicValNat p d.factorial with hPdef
  have hPd : P ∣ d.factorial := pow_padicValNat_dvd
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hp.out.pos
  have hQ1 : 1 ≤ Q - 1 := by
    have : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
    have h2 := hp.out.two_le
    simp at this; omega
  set n := d.factorial * (Q - 1) / P with hndef
  have hn : n = d.factorial / P * (Q - 1) := (Nat.div_mul_right_comm hPd _).symm
  have hc1 : Nat.Coprime p (d.factorial / P) := by
    have h := Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero d)
    rwa [Nat.factorization_def _ hp.out] at h
  have hc2 : Nat.Coprime p (Q - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdv
    have hdq : p ∣ Q := hQ ▸ dvd_pow_self p (by omega)
    have := Nat.dvd_sub hdq hdv
    rw [show Q - (Q - 1) = 1 by omega] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  have hco : Nat.Coprime P n := by
    rw [hn]; exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hc1 hc2)
  have hn1 : 1 ≤ n := by
    rw [hn]
    have : 1 ≤ d.factorial / P := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos d) hPd) (by omega)
    nlinarith
  obtain ⟨c, hc0, hc1'⟩ := Nat.chineseRemainder hco 0 1
  refine ⟨c + P * n, by nlinarith, ?_, ?_⟩
  · exact dvd_add ((Nat.modEq_zero_iff_dvd).mp hc0) (dvd_mul_right _ _)
  · rw [Nat.add_mul_mod_self_right]; exact hc1'

theorem kummerExponentExists_holds : KummerExponentExists := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 b hb d
  have hQ := two_le_card_rootsField hKo b hb
  obtain ⟨k, hk, hQk⟩ := exists_card_rootsField_eq_pow D b (datum_natCast_char_eq_zero (ka := ka) D hRD) hQ
  exact exists_goodExponent_of_eq_prime_pow p d _ k hk hQk

theorem kummerRootsExist_holds₂ : KummerRootsExist := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp
  have hQ := two_le_card_rootsField hKo b hb
  have h0 : 0 < HE.Qb l D b - 1 := by omega
  exact ⟨fun α => Classical.choose (IsAlgClosed.exists_pow_nat_eq ((bivariateTransport e1 Bp).eval α) h0),
    fun α _ => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((bivariateTransport e1 Bp).eval α) h0)⟩

end G
end PadicSections

end
