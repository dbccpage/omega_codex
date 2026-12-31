import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.CyclotomicSquareRoots
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.CyclicExtension

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.DecompositionGroupSplitting
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)

lemma int_mem {p : ℕ} [Fact p.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (z : ℤ)
    (hz : (z : Zb) ∈ P) : (z : ZMod p) = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ z * ((((z : ZMod p)⁻¹).val : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ h, sub_self]
  have e : (1 : Zb) = (z : Zb) * ((((z : ZMod p)⁻¹).val : ℕ) : Zb) - (p : Zb) * (k : Zb) := by
    have := congrArg (fun x : ℤ => (x : Zb)) hk
    push_cast at this
    linear_combination -this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.sub_mem (P.mul_mem_right _ hz) (P.mul_mem_right _ hp)))

lemma smul_int (g : AbsGaloisRat) (z : ℤ) : g • (z : Zb) = z := by
  apply NumberField.RingOfIntegers.ext
  rw [CharactersWithLocalConditions.coe_smul]
  simp

lemma no_neg {p : ℕ} [Fact p.Prime] (h7 : 7 ≤ p) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    {n : ℕ} (hn : ¬ p ∣ n) (hsq : IsSquare (n : ZMod p)) {y : Qb} (hy : y ^ 2 = (n : Qb))
    {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt P) (hgy : g y = -y) : False := by
  have hint : IsIntegral ℤ y := ⟨Polynomial.X ^ 2 - Polynomial.C (n : ℤ),
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
  let Y : Zb := ⟨y, hint⟩
  have hYc : (Y : Qb) = y := rfl
  obtain ⟨b, hb⟩ := hsq
  have hBb : (((b.val : ℕ) : ℤ) : ZMod p) = b := by simp
  set B : ℤ := ((b.val : ℕ) : ℤ) with hB
  have hdiv : (((n : ℤ) - B * B : ℤ) : Zb) ∈ P := by
    obtain ⟨k, hk⟩ : (p : ℤ) ∣ (n : ℤ) - B * B := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hBb, hb]; ring
    rw [hk]; push_cast; exact P.mul_mem_right _ hp
  have hYY : (Y - (B : Zb)) * (Y + (B : Zb)) = (((n : ℤ) - B * B : ℤ) : Zb) := by
    apply NumberField.RingOfIntegers.ext
    push_cast
    simp only [hYc]
    linear_combination hy
  have hgY : g • Y = -Y := by
    apply NumberField.RingOfIntegers.ext
    rw [CharactersWithLocalConditions.coe_smul]
    push_cast
    rw [hYc, hgy]
    exact (congrArg Neg.neg hYc).symm
  have key : ((2 * B : ℤ) : Zb) ∈ P := by
    rcases hP.isPrime.mem_or_mem (hYY ▸ hdiv) with h1 | h1
    · have h2 := (CharactersWithLocalConditions.smul_mem_iff_of_Dec hg _).2 h1
      rw [smul_sub, hgY, smul_int] at h2
      have := P.neg_mem (P.add_mem h1 h2)
      convert this using 1; push_cast; ring
    · have h2 := (CharactersWithLocalConditions.smul_mem_iff_of_Dec hg _).2 h1
      rw [smul_add, hgY, smul_int] at h2
      have := P.add_mem h1 h2
      convert this using 1; push_cast; ring
  have e := int_mem hP hp _ key
  push_cast at e
  rw [hBb] at e
  rcases mul_eq_zero.1 e with h | h
  · exact ArtinGaloisProofs.DihedralCocycleKernel.two_ne h7 h
  · apply hn
    rw [← ZMod.natCast_eq_zero_iff, hb, h, mul_zero]

lemma fix_of_prod {g : AbsGaloisRat} {u v w : Qb} (hw : u * v = w ∨ u * v = -w) (hu : u ≠ 0) (gu : g u = u)
    (gw : g w = w) : g v = v := by
  have : g (u * v) = u * v := by rcases hw with h | h <;> rw [h] <;> simp [gw]
  rw [map_mul, gu] at this
  exact mul_left_cancel₀ hu this

lemma sq_ne {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ 0 := by
  intro h
  have := ArtinGaloisProofs.b1_i3inf.sq_sq a
  rw [h] at this
  have e : algebraMap ℚ Qb a = 0 := by rw [← this]; ring
  exact ha ((map_eq_zero_iff _ (algebraMap ℚ Qb).injective).1 e)

lemma prod_sq (a b : ℚ) : ArtinGalois.Data.sq a * ArtinGalois.Data.sq b = ArtinGalois.Data.sq (a * b) ∨
    ArtinGalois.Data.sq a * ArtinGalois.Data.sq b = -ArtinGalois.Data.sq (a * b) :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [mul_pow, ArtinGaloisProofs.b1_i3inf.sq_sq, ArtinGaloisProofs.b1_i3inf.sq_sq, ArtinGaloisProofs.b1_i3inf.sq_sq, map_mul])

lemma ne_of_unr {p l : ℕ} (hl : l.Prime) (h4 : (4 : ℤ) ∣ (l : ℤ) - 1) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) (hfix : ∀ g ∈ Ine P, g (ArtinGalois.Data.sq (l : ℚ)) = ArtinGalois.Data.sq (l : ℚ)) : p ≠ l := by
  rintro rfl
  obtain ⟨g, hg, hne⟩ := ArtinGaloisProofs.b1_i9onto.exists_inertia_map_sqrt_ne hl (a := (p : ℤ)) (Or.inl rfl) h4 hP hpP
  rw [Int.cast_natCast] at hne
  exact hne (hfix g hg)

lemma sq_nat (n : ℕ) : ArtinGalois.Data.sq (n : ℚ) ^ 2 = (n : Qb) := by simp [ArtinGaloisProofs.b1_i3inf.sq_sq]

lemma split_l1 {p : ℕ} [Fact p.Prime] (h7 : 7 ≤ p) {l1 l2 : ℕ} (h1 : l1.Prime) (h2 : l2.Prime)
    (m1 : (4 : ℤ) ∣ (l1 : ℤ) - 1) (m2 : (4 : ℤ) ∣ (l2 : ℤ) - 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P)
    (hunr : ∀ g ∈ Ine P, g (ArtinGalois.Data.sq (l1 : ℚ)) = ArtinGalois.Data.sq (l1 : ℚ) ∧
      g (ArtinGalois.Data.sq ((l1 : ℚ) * l2)) = ArtinGalois.Data.sq ((l1 : ℚ) * l2))
    (hin : ∃ g ∈ DecompositionGroupAt P, g (ArtinGalois.Data.sq ((l1 : ℚ) * l2)) = -ArtinGalois.Data.sq ((l1 : ℚ) * l2))
    {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt P) (hgt : g (ArtinGalois.Data.sq ((l1 : ℚ) * l2)) = ArtinGalois.Data.sq ((l1 : ℚ) * l2)) :
    g (ArtinGalois.Data.sq (l1 : ℚ)) = ArtinGalois.Data.sq (l1 : ℚ) := by
  have hp : p.Prime := Fact.out
  have n1 : ArtinGalois.Data.sq (l1 : ℚ) ≠ 0 := sq_ne (by exact_mod_cast h1.ne_zero)
  have n2 : ArtinGalois.Data.sq (l2 : ℚ) ≠ 0 := sq_ne (by exact_mod_cast h2.ne_zero)
  have pl1 : p ≠ l1 := ne_of_unr h1 m1 hP hpP fun g hg => (hunr g hg).1
  have pl2 : p ≠ l2 := ne_of_unr h2 m2 hP hpP fun g hg =>
    fix_of_prod (prod_sq _ _) n1 (hunr g hg).1 (hunr g hg).2
  have hnd1 : ¬ p ∣ l1 := fun h => pl1 ((Nat.prime_dvd_prime_iff_eq hp h1).1 h)
  have hnd2 : ¬ p ∣ l2 := fun h => pl2 ((Nat.prime_dvd_prime_iff_eq hp h2).1 h)
  have hnd12 : ¬ p ∣ l1 * l2 := fun h => ((Nat.Prime.dvd_mul hp).1 h).elim hnd1 hnd2
  have nsq : ¬ IsSquare ((l1 * l2 : ℕ) : ZMod p) := by
    intro hs
    obtain ⟨h, hh, ht⟩ := hin
    refine no_neg h7 hP hpP hnd12 hs (y := ArtinGalois.Data.sq ((l1 : ℚ) * l2)) ?_ hh ht
    rw [ArtinGaloisProofs.b1_i3inf.sq_sq]; simp
  have either : IsSquare (l1 : ZMod p) ∨ IsSquare (l2 : ZMod p) := by
    by_contra hc
    rw [not_or] at hc
    apply nsq
    have e1 := (legendreSym.eq_neg_one_iff p (a := (l1 : ℤ))).2 (by simpa using hc.1)
    have e2 := (legendreSym.eq_neg_one_iff p (a := (l2 : ℤ))).2 (by simpa using hc.2)
    have e := legendreSym.mul p l1 l2
    rw [e1, e2] at e
    norm_num at e
    have ne : (((l1 : ℤ) * l2 : ℤ) : ZMod p) ≠ 0 := by
      have : (((l1 * l2 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hnd12
      simpa using this
    have := (legendreSym.eq_one_iff p ne).1 e
    simpa using this
  rcases either with hs | hs
  · rcases ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg g (l1 : ℚ) with h | h
    · exact h
    · exact (no_neg h7 hP hpP hnd1 hs (sq_nat l1) hg h).elim
  · have g2 : g (ArtinGalois.Data.sq (l2 : ℚ)) = ArtinGalois.Data.sq (l2 : ℚ) := by
      rcases ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg g (l2 : ℚ) with h | h
      · exact h
      · exact (no_neg h7 hP hpP hnd2 hs (sq_nat l2) hg h).elim
    refine fix_of_prod (u := ArtinGalois.Data.sq (l2 : ℚ)) ?_ n2 g2 hgt
    simpa only [mul_comm (l2 : ℚ) (l1 : ℚ)] using prod_sq (l2 : ℚ) (l1 : ℚ)

end ArtinGaloisProofs.DecompositionGroupSplitting
