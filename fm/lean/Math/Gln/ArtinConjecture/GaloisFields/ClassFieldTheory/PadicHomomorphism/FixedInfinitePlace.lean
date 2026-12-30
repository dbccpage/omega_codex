import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicHomomorphism
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.BaseFieldProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.BaseFields

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data NumberField

noncomputable section
namespace ArtinGaloisProofs.FixedInfinitePlace

lemma sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a := by
  unfold ArtinGalois.Data.sq; exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

lemma phi_rat (φ : Qb →+* ℂ) (a : ℚ) : φ (algebraMap ℚ Qb a) = (a : ℂ) :=
  eq_ratCast (φ.comp (algebraMap ℚ Qb)) a

lemma sq_two_cases (g : AbsGaloisRat) (a : ℚ) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a := by
  have h : (g (ArtinGalois.Data.sq a)) ^ 2 = (ArtinGalois.Data.sq a) ^ 2 := by rw [← map_pow, sq_spec, AlgEquiv.commutes]
  have : (g (ArtinGalois.Data.sq a) - ArtinGalois.Data.sq a) * (g (ArtinGalois.Data.sq a) + ArtinGalois.Data.sq a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact sub_eq_zero.1 h1
  · right; exact eq_neg_of_add_eq_zero_left h1

lemma nr_neg {y : ℂ} {a : ℚ} (ha : a < 0) (h : y ^ 2 = (a : ℂ)) : star y ≠ y := by
  intro h'
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h'
  rw [hr] at h
  have h3 : (r ^ 2 : ℝ) = ((a : ℚ) : ℝ) := by exact_mod_cast h
  have : ((a : ℚ) : ℝ) < 0 := by exact_mod_cast ha
  nlinarith [sq_nonneg r]

lemma nr_quad {y : ℂ} (h : y ^ 2 + y + 1 = 0) : star y ≠ y := by
  intro h'
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h'
  rw [hr] at h
  have : r ^ 2 + r + 1 = 0 := by exact_mod_cast h
  nlinarith [sq_nonneg (r + 1 / 2)]

lemma phi_sq (φ : Qb →+* ℂ) (a : ℚ) : (φ (ArtinGalois.Data.sq a)) ^ 2 = (a : ℂ) := by
  rw [← map_pow, sq_spec, phi_rat]

lemma cc_neg {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) {a : ℚ} (ha : a < 0) : g (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a := by
  rcases sq_two_cases g a with h | h
  · exfalso
    obtain ⟨φ, hφ⟩ := hg
    exact nr_neg ha (phi_sq φ a) (by rw [← hφ, h])
  · exact h

lemma cc_pos {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) {a : ℚ} (ha : 0 < a) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  rcases sq_two_cases g a with h | h
  · exact h
  · exfalso
    obtain ⟨φ, hφ⟩ := hg
    have h1 : star (φ (ArtinGalois.Data.sq a)) = - φ (ArtinGalois.Data.sq a) := by rw [← hφ, h, map_neg]
    have h2 := phi_sq φ a
    have hre : (φ (ArtinGalois.Data.sq a)).re = 0 := by
      have := congrArg Complex.re h1
      rw [← starRingEnd_apply, Complex.conj_re, Complex.neg_re] at this
      linarith
    have h3 := congrArg Complex.re h2
    rw [pow_two, Complex.mul_re, hre, Complex.ratCast_re] at h3
    have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq a)).im]

lemma cc_root {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) {e : ℕ} (he : 0 < e) {z : Qb} (hz : z ^ e = 1) : g z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := hg
  apply φ.injective
  rw [hφ, map_inv₀]
  have h1 : ‖φ z‖ = 1 := by
    have : ‖φ z‖ ^ e = 1 := by rw [← norm_pow, ← map_pow, hz, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he.ne').1 this
  have h2 : φ z * star (φ z) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  exact eq_inv_of_mul_eq_one_right h2

lemma cc_inv {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsComplexConjugationElement g) (x : Qb) : g (g x) = x := by
  obtain ⟨φ, hφ⟩ := hg
  exact φ.injective (by rw [hφ, hφ, star_star])

def eqF (f g : AbsGaloisRat) : Fld :=
  (AlgHom.equalizer (f : Qb →ₐ[ℚ] Qb) (g : Qb →ₐ[ℚ] Qb)).toIntermediateField (fun x hx => by
    rw [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀, map_inv₀]; exact congrArg _ hx)

lemma mem_equalizerField_iff {f g : AbsGaloisRat} {x : Qb} : x ∈ eqF f g ↔ f x = g x := Iff.rfl

lemma sqrtField_le_equalizerField {f g : AbsGaloisRat} {a : ℚ} (h : f (ArtinGalois.Data.sq a) = g (ArtinGalois.Data.sq a)) : sqrtF a ≤ eqF f g :=
  IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (mem_equalizerField_iff.2 h))

lemma cyclotomic_le_equalizerField {f g : AbsGaloisRat} {e : ℕ} (h : ∀ z : Qb, z ^ e = 1 → f z = g z) : cyc e ≤ eqF f g :=
  IntermediateField.adjoin_le_iff.2 (fun z hz => mem_equalizerField_iff.2 (h z hz))

lemma eq_id_or_conj_of_norm_embedding_eq {K : Type} [Field K] [NumberField K] (σ : K ≃+* K) (ψ : K →+* ℂ)
    (h : ∀ x, ‖ψ (σ x)‖ = ‖ψ x‖) : (∀ x, σ x = x) ∨ (∀ x, star (ψ (σ x)) = ψ x) := by
  have hm : InfinitePlace.mk (ψ.comp (σ : K →+* K)) = InfinitePlace.mk ψ := by
    refine InfinitePlace.ext _ _ fun x => ?_
    rw [InfinitePlace.apply, InfinitePlace.apply]
    exact h x
  rcases InfinitePlace.mk_eq_iff.1 hm with h1 | h1
  · left; intro x; exact ψ.injective (RingHom.congr_fun h1 x)
  · right; intro x
    have := RingHom.congr_fun h1 x
    rw [ComplexEmbedding.conjugate_coe_eq] at this
    exact this

end ArtinGaloisProofs.FixedInfinitePlace
