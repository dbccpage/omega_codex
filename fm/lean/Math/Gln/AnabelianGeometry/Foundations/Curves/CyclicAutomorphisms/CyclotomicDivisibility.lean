import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.PrimitiveRootCriterion
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LtL_MC_F
open PadicSections.G.LtL_MC_E

variable {l : ℕ} [Fact l.Prime]

theorem inj_map : Function.Injective (Polynomial.map (Int.castRingHom ℚ_[l])) :=
  Polynomial.map_injective _ (RingHom.injective_int _)

theorem not_root (m : ℕ) (a : ℂ_[l]) (hp : IsPrimitiveRoot a (l ^ (m + 1))) (h : a ^ l ^ m = 1) : False := by
  have := (hp.pow_eq_one_iff_dvd _).1 h
  have hl := (Fact.out : l.Prime).one_lt
  have := Nat.le_of_dvd (pow_pos (by omega) _) this
  have : l ^ m < l ^ (m + 1) := Nat.pow_lt_pow_right hl (by omega)
  omega

theorem isCoprime_X_pow_sub_one_of_no_common_root (m : ℕ) (f : ℤ[X]) (hf : ∀ a : ℂ_[l], eval₂ (Int.castRingHom ℂ_[l]) a f = 0 → a ^ l ^ m = 1 → False) :
    IsCoprime (f.map (Int.castRingHom ℚ)) (X ^ l ^ m - 1) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ_[l] _ _).2 fun a => ?_
  by_contra hc
  push_neg at hc
  rw [ev_rat] at hc
  apply hf a hc.1
  have := hc.2
  simp only [map_sub, map_pow, aeval_X, map_one] at this
  exact sub_eq_zero.1 this

theorem sc_a (hMP : ArtinSchreierPicard.CyclotomicMinimalPolynomial) (m : ℕ) (hl : l ≠ 2) (θ₀ : ℂ_[l]) (hθ : IsPrimitiveRoot θ₀ (l ^ (m + 1))) (p : ℤ[X])
    (hp : p.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ₀) :
    Polynomial.cyclotomic (l ^ (m + 1)) ℤ ∣ p.comp X ∧ IsCoprime ((p.comp X).map (Int.castRingHom ℚ)) (X ^ l ^ m - 1) := by
  have hpos : 0 < l ^ (m + 1) := pow_pos (Fact.out : l.Prime).pos _
  obtain ⟨h1, -⟩ := hMP l (m + 1) θ₀ hl (Nat.succ_pos m) hθ
  have hpe : p = Polynomial.cyclotomic (l ^ (m + 1)) ℤ := inj_map (hp.trans h1.symm)
  rw [comp_X]
  refine ⟨hpe ▸ dvd_refl _, isCoprime_X_pow_sub_one_of_no_common_root m p fun a ha h => ?_⟩
  have := isPrimitiveRoot_of_aeval_minpoly θ₀ _ hpos hθ a (by rw [ev_min p θ₀ hp]; exact ha)
  exact not_root m a this h

theorem sc_b (hMP : ArtinSchreierPicard.CyclotomicMinimalPolynomial) (m : ℕ) (hl : l ≠ 2) (θ₀ : ℂ_[l]) (hθ : IsPrimitiveRoot θ₀ (l ^ (m + 1))) (p : ℤ[X])
    (hp : p.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] (θ₀ + θ₀⁻¹)) :
    Polynomial.cyclotomic (l ^ (m + 1)) ℤ ∣ p.comp (X + X ^ (l ^ (m + 1) - 1)) ∧
      IsCoprime ((p.comp (X + X ^ (l ^ (m + 1) - 1))).map (Int.castRingHom ℚ)) (X ^ l ^ m - 1) := by
  have hpos : 0 < l ^ (m + 1) := pow_pos (Fact.out : l.Prime).pos _
  obtain ⟨-, P, -, hP, hdv⟩ := hMP l (m + 1) θ₀ hl (Nat.succ_pos m) hθ
  have hpe : p = P := inj_map (hp.trans hP.symm)
  refine ⟨hpe ▸ hdv, isCoprime_X_pow_sub_one_of_no_common_root m _ fun a ha h => ?_⟩
  have hN : a ^ l ^ (m + 1) = 1 := by rw [pow_succ, pow_mul, h, one_pow]
  rw [eval₂_comp] at ha
  simp only [eval₂_add, eval₂_X, eval₂_X_pow] at ha
  have := isPrimitiveRoot_of_aeval_minpoly_add_inv θ₀ _ hpos hθ a hN (by rw [ev_min p _ hp]; exact ha)
  exact not_root m a this h

end PadicSections.G.LtL_MC_F
