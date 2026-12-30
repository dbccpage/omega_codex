import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.SplittingInGroundField
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.Anticyclotomic.ConjugateDifference
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.IndexTwoExtension
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.RationalRankOne
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.IndependentPair
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

theorem sq_spec' (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem sq_ne_zero' {a : ℚ} (ha : a < 0) : ArtinGalois.Data.sq a ≠ 0 := by
  intro h
  have := sq_spec' a
  rw [h, zero_pow two_ne_zero] at this
  have h2 : a = 0 := (algebraMap ℚ Qb).injective (by rw [← this, map_zero])
  linarith

theorem galois_sqrt_eq_or_eq_neg (a : ℚ) (τ : AbsGaloisRat) : τ (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ τ (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  have h : τ (ArtinGalois.Data.sq a) ^ 2 = ArtinGalois.Data.sq a ^ 2 := by rw [← map_pow, sq_spec', AlgEquiv.commutes]
  have : (τ (ArtinGalois.Data.sq a) - ArtinGalois.Data.sq a) * (τ (ArtinGalois.Data.sq a) + ArtinGalois.Data.sq a) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact sub_eq_zero.1 h1
  · right; exact eq_neg_of_add_eq_zero_left h1

theorem sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem E_stab (a : ℚ) (τ : AbsGaloisRat) {x : Qb} (hx : x ∈ sqrtF a) : τ x ∈ sqrtF a := by
  have h1 : τ x ∈ (sqrtF a).map τ.toAlgHom := ⟨x, hx, rfl⟩
  have h2 : (sqrtF a).map τ.toAlgHom = IntermediateField.adjoin ℚ (τ.toAlgHom '' {ArtinGalois.Data.sq a}) :=
    IntermediateField.adjoin_map ℚ {ArtinGalois.Data.sq a} τ.toAlgHom
  rw [h2, Set.image_singleton] at h1
  refine (IntermediateField.adjoin_simple_le_iff.2 ?_) h1
  rcases galois_sqrt_eq_or_eq_neg a τ with h | h
  · change τ (ArtinGalois.Data.sq a) ∈ sqrtF a; rw [h]; exact sq_mem a
  · change τ (ArtinGalois.Data.sq a) ∈ sqrtF a; rw [h]; exact neg_mem (sq_mem a)

theorem mem_Gal_sq {a : ℚ} {τ : AbsGaloisRat} (h : τ (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) : τ ∈ Gal (sqrtF a) := by
  have hle : sqrtF a ≤ IntermediateField.fixedField (Subgroup.zpowers τ) :=
    IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_fixedField_iff _ _).2 fun f hf => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hm : τ ∈ MulAction.stabilizer AbsGaloisRat (ArtinGalois.Data.sq a) := MulAction.mem_stabilizer_iff.2 h
      exact MulAction.mem_stabilizer_iff.1 (zpow_mem hm k))
  exact (IntermediateField.mem_fixingSubgroup_iff _ τ).2 fun x hx =>
    ((IntermediateField.mem_fixedField_iff _ _).1 (hle hx)) τ (Subgroup.mem_zpowers τ)

theorem cc_neg {a : ℚ} (ha : a < 0) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  rcases galois_sqrt_eq_or_eq_neg a c with h | h
  · exfalso
    obtain ⟨φ, hφ⟩ := hc
    have h1 := hφ (ArtinGalois.Data.sq a)
    rw [h] at h1
    have hre : ((φ (ArtinGalois.Data.sq a)).re : ℂ) = φ (ArtinGalois.Data.sq a) := Complex.conj_eq_iff_re.1 h1.symm
    have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = (a : ℂ) := by rw [← map_pow, sq_spec']; simp
    rw [← hre] at h2
    have h3 : (φ (ArtinGalois.Data.sq a)).re ^ 2 = (a : ℝ) := by exact_mod_cast h2
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    nlinarith [sq_nonneg (φ (ArtinGalois.Data.sq a)).re]
  · exact h

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
