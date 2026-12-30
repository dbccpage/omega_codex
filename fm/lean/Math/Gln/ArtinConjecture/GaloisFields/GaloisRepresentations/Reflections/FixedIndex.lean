import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedIrreducibility.AbsolutelyIrreducible
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.ConjugateValues
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.AdditiveCharacterPowers
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ReflectionFixedIndex
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem sq_ne_neg {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ -ArtinGalois.Data.sq a := by
  intro h
  have h2 : (2 : Qb) * ArtinGalois.Data.sq a = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · have := sq_spec a
    rw [h3] at this
    simp at this
    exact ha (by exact_mod_cast this.symm)

theorem quad_mul {a : ℚ} (ha : a ≠ 0) (g h : AbsGaloisRat) : quad a (g * h) = quad a g * quad a h := by
  have hne := sq_ne_neg ha
  have hn : -ArtinGalois.Data.sq a ≠ ArtinGalois.Data.sq a := fun e => hne e.symm
  rcases ArtinGaloisProofs.ReflectionExistence.galois_sqrt_eq_or_eq_neg₂ a h with h1 | h1 <;> rcases ArtinGaloisProofs.ReflectionExistence.galois_sqrt_eq_or_eq_neg₂ a g with g1 | g1 <;>
    simp [quad, AlgEquiv.mul_apply, h1, g1, map_neg, hn]

theorem l1_ne : (d2.l1 : ℚ) ≠ 0 := by exact_mod_cast d2.prime.2.2.1.ne_zero

theorem omega_mul₂ (g h : AbsGaloisRat) : d2.ω (g * h) = d2.ω g * d2.ω h := quad_mul l1_ne g h

theorem omega_eq_one_or_neg_one₃ (g : AbsGaloisRat) : d2.ω g = 1 ∨ d2.ω g = -1 := by
  unfold I2.ω quad; split_ifs <;> simp

theorem omega_inv₃ (g : AbsGaloisRat) : d2.ω g⁻¹ = d2.ω g := by
  have h := omega_mul₂ (d2 := d2) g⁻¹ g
  have w1 : d2.ω (1 : AbsGaloisRat) = 1 := (quad_one_iff _ _).mpr rfl
  rw [inv_mul_cancel, w1] at h
  rcases omega_eq_one_or_neg_one₃ (d2 := d2) g with e | e <;> rcases omega_eq_one_or_neg_one₃ (d2 := d2) g⁻¹ with f | f <;> rw [e, f] at h ⊢ <;> simp at h ⊢

theorem omega_mul_self₃ (g : AbsGaloisRat) : d2.ω g * d2.ω g = 1 := by
  rcases omega_eq_one_or_neg_one₃ (d2 := d2) g with e | e <;> rw [e] <;> norm_num

theorem two_ne (h7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem c_inv (d6 : I6 d5) {t : AbsGaloisRat} (ht : t ∈ Gal d2.kp) : d6.c t⁻¹ = -((d2.ω t : ℤ) : ZMod p) * d6.c t := by
  have e := d6.cocyc _ (inv_mem ht) _ ht
  rw [inv_mul_cancel, ArtinGaloisProofs.InducedMonomialMatrix.c_one', omega_inv₃] at e
  linear_combination -e

theorem c_conj (d6 : I6 d5) {t g : AbsGaloisRat} (ht : t ∈ Gal d2.kp) (hg : g ∈ Gal d2.kp) (hω : d2.ω g = -1) :
    d6.c (t⁻¹ * g * t) = ((d2.ω t : ℤ) : ZMod p) * (d6.c g - 2 * d6.c t) := by
  rw [mul_assoc, d6.cocyc _ (inv_mem ht) _ (mul_mem hg ht), d6.cocyc _ hg _ ht, c_inv d6 ht, omega_inv₃, hω]
  push_cast; ring

theorem c_left (d6 : I6 d5) {e X : AbsGaloisRat} (he : e ∈ Gal d2.kp) (hce : d6.c e = 0) (hX : X ∈ Gal d2.kp) :
    d6.c (e⁻¹ * X) = ((d2.ω e : ℤ) : ZMod p) * d6.c X := by
  rw [d6.cocyc _ (inv_mem he) _ hX, c_inv d6 he, hce, omega_inv₃]; ring

theorem omega_cast_ne_zero (g : AbsGaloisRat) : ((d2.ω g : ℤ) : ZMod p) ≠ 0 := by
  rcases omega_eq_one_or_neg_one₃ (d2 := d2) g with e | e <;> rw [e] <;> simp

theorem mul_self_mem_gal_dihedralField (d6 : I6 d5) {G : AbsGaloisRat} (hG : G ∈ Gal d2.kp) (hω : d2.ω G = -1) : G * G ∈ Gal d6.Mt := by
  refine (d6.hMt _).mpr ⟨mul_mem hG hG, ?_, ?_⟩
  · rw [d6.cocyc _ hG _ hG, hω]; push_cast; ring
  · rw [omega_mul₂, hω]; norm_num

theorem cc_sq {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') : c' * c' = 1 :=
  AlgEquiv.ext fun z => ArtinGaloisProofs.ReflectionExistence.cc_invol hc' z

theorem cc_inv {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') : c'⁻¹ = c' := inv_eq_of_mul_eq_one_right (cc_sq hc')

theorem cc_c_zero (h7 : 7 ≤ p) (d6 : I6 d5) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hkp : c' ∈ Gal d2.kp) :
    d6.c c' = 0 := by
  have hω : d2.ω c' = 1 := (quad_one_iff _ _).mpr (ArtinGaloisProofs.ReflectionExistence.cc_pos hc' (by exact_mod_cast d2.prime.2.2.1.pos))
  have e := d6.cocyc _ hkp _ hkp
  rw [cc_sq hc', ArtinGaloisProofs.InducedMonomialMatrix.c_one', hω] at e
  have e2 : (2 : ZMod p) * d6.c c' = 0 := by push_cast at e; linear_combination -e
  rcases mul_eq_zero.mp e2 with h | h
  · exact absurd h (two_ne h7)
  · exact h

theorem c_inj (d6 : I6 d5) {kf : Fld} (hkp : d2.kp ≤ kf) {tt : Fin p → AbsGaloisRat} (htt : Cosets kf (kf ⊔ d6.M) tt)
    {a b : Fin p} (h : d6.c (tt a) = d6.c (tt b)) : a = b := by
  have ha : tt a ∈ Gal d2.kp := gal_anti hkp (htt.1 a)
  have hb : tt b ∈ Gal d2.kp := gal_anti hkp (htt.1 b)
  have w1 : d2.ω (1 : AbsGaloisRat) = 1 := (quad_one_iff _ _).mpr rfl
  have hz := ArtinGaloisProofs.InducedMonomialMatrix.c_conj_zero d6 ha hb (one_mem _) w1 (by rw [ArtinGaloisProofs.InducedMonomialMatrix.c_one', h, sub_self])
  rw [mul_one] at hz
  refine htt.2.1 a b (gal_sup.mpr ⟨mul_mem (inv_mem (htt.1 a)) (htt.1 b), ?_⟩)
  exact (d6.hM _).mpr ⟨mul_mem (inv_mem ha) hb, hz⟩

theorem fixed_index (h7 : 7 ≤ p) (d6 : I6 d5) {kf : Fld} (hkp : d2.kp ≤ kf) {tt : Fin p → AbsGaloisRat}
    (htt : Cosets kf (kf ⊔ d6.M) tt) (y : ZMod p) :
    ∃ a0, 2 * d6.c (tt a0) = y ∧ ∀ a, 2 * d6.c (tt a) = y → a = a0 := by
  have hinj : Function.Injective fun a => d6.c (tt a) := fun a b h => c_inj d6 hkp htt h
  have hbij : Function.Bijective fun a => d6.c (tt a) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [ZMod.card]⟩
  obtain ⟨a0, ha0⟩ := hbij.2 (y * 2⁻¹)
  have h2 := two_ne h7
  refine ⟨a0, ?_, fun a ha => hinj ?_⟩
  · simp only at ha0; rw [ha0]; field_simp
  · simp only at ha0 ⊢; rw [ha0]; field_simp; linear_combination ha

end ArtinGaloisProofs.ReflectionFixedIndex
