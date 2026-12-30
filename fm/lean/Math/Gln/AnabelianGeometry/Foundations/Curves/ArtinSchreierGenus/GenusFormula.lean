import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.DimensionUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.DimensionLowerBound
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem artinSchreier_finrank_and_isGenus [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    (hd : 0 < f.natDegree) (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hz : Transcendental K z)
    (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    IsFunField K Y ∧ Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p ∧
      IsGenus K Y (((p - 1) * (f.natDegree - 1) / 2 : ℕ) : ℤ) := by
  classical
  have hF := isFunField_of_artinSchreier_generators hp.two_le f z y hz hy hgen
  obtain ⟨hrk, P, hzP, hoff, hPv⟩ := artinSchreier_pole_valuation hp f hd hpd z y hz hy hgen
  obtain ⟨⟨g, hg⟩, -, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K Y hF
  refine ⟨hF, hrk, ?_⟩
  set d := f.natDegree with hdd
  set n : ℕ := 2 * g + d * p with hn
  set D : HDiv K Y := Finsupp.single P (n : ℤ) with hD
  have hdegD : HDiv.deg D = n := by
    unfold HDiv.deg
    rw [hD, Finsupp.sum_single_index (by simp), hdeg1 P]
    simp
  have hRR := riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_by_repartitions hF g hg D (by rw [hdegD]; omega)
  have hfd : FiniteDimensional K (LSp D) := (hg.1 D).1
  have hup := riemannRochSpace_single_le_span_monomials hp f hd hpd z y hz hy hgen P hzP (fun t ht => (hPv t ht).1) n
  set S := WeightedExponentSet p d n
  have hup2 : Module.finrank K (LSp D) ≤ S.card := by
    have h1 := Submodule.finrank_mono (R := K) (M := Y) (s := LSp D)
      (t := Submodule.span K (↑(S.image (fun q : ℕ × ℕ => z ^ q.1 * y ^ q.2)) : Set Y))
      (by rw [Finset.coe_image]; exact hup)
    have h2 := finrank_span_finset_le_card (R := K) (S.image (fun q : ℕ × ℕ => z ^ q.1 * y ^ q.2))
    have h3 := Finset.card_image_le (s := S) (f := fun q : ℕ × ℕ => z ^ q.1 * y ^ q.2)
    exact h1.trans (h2.trans h3)
  have hlow := card_weightedExponentSet_le_finrank hp f hd hpd z y hz hy P hzP hoff hPv n hfd
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  have hcnt := two_mul_card_weightedExponentSet_add (n := n) hp.one_lt.le hd hcop
    (by rw [hn]; have := Nat.mul_le_mul_left d (Nat.sub_le p 1); omega)
  have heq : Module.finrank K (LSp D) = S.card := le_antisymm hup2 hlow
  rw [heq, hdegD] at hRR
  have hg2 : 2 * g = (p - 1) * (d - 1) := by
    have : (2 * S.card : ℤ) = 2 * ((n : ℤ) + 1 - g) := by rw [hRR]
    have h4 : ((2 * S.card + (p - 1) * (d - 1) : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) := by
      rw [hcnt]
    push_cast at h4
    have h5 : ((p - 1) * (d - 1) : ℕ) = (((p - 1) * (d - 1) : ℕ) : ℤ) := rfl
    zify [hp.one_lt.le, hd] at h4 ⊢
    linarith
  have hgq : (((p - 1) * (d - 1) / 2 : ℕ) : ℤ) = (g : ℤ) := by
    rw [← hg2]; push_cast; omega
  rw [hgq]
  exact hg

theorem natDegree_X_pow_two_mul_add_C_mul_X_pow (t : K) {M : ℕ} (hM : 0 < M) :
    (X ^ (2 * M) + C t * X ^ M : K[X]).natDegree = 2 * M := by
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_X_pow]
    calc (C t * X ^ M : K[X]).natDegree ≤ M := by
          refine (natDegree_C_mul_le t _).trans ?_
          rw [natDegree_X_pow]
      _ < 2 * M := by omega

theorem artinSchreier_degree_genus : ArtinSchreierDegreeGenus := by
  intro p hp hp2 K _ _ _ M hM hpM t Y _ _ z y hz hrel hgen
  have hfd := natDegree_X_pow_two_mul_add_C_mul_X_pow t hM
  have hpd : ¬ p ∣ (X ^ (2 * M) + C t * X ^ M : K[X]).natDegree := by
    rw [hfd]
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · exact hpM h
  have hy : y ^ p - y = aeval z (X ^ (2 * M) + C t * X ^ M : K[X]) := by
    rw [hrel]; simp
  obtain ⟨h1, h2, h3⟩ := artinSchreier_finrank_and_isGenus hp _ (by rw [hfd]; omega) hpd z y hz hy hgen
  refine ⟨h1, h2, ?_⟩
  rw [hfd] at h3
  exact h3

end G
end PadicSections
