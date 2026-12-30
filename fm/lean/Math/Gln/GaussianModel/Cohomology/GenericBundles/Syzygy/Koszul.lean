import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.Matrix.Mul

namespace GaussianCohomology.Angles.Syzygy
open Matrix MvPolynomial Finset RamanujanBound

variable (k : Type) [CommRing k] (r n : ℕ)

abbrev Face := {T : Finset (Fin (r + 1)) // #T + n = r + 2}

noncomputable def boundary : Matrix (Face r (n + 1)) (Face r n) (MvPolynomial (Fin (r + 1)) k) := .of fun a b => Koszul.coef X b.1 a.1

variable {k r n}

theorem vecMul_boundary (c : Finset (Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) :
    (fun a => c a.1) ᵥ* boundary k r n = fun b => Koszul.d (X (R := k)) c b.1 := by
  funext b
  rw [Koszul.d_eq_sum, vecMul, dotProduct]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun T h => ?_) fun a => by exact mul_comm (c a.1) _
  rw [Koszul.coef_eq_zero _ fun e => h ⟨⟨T, by have := b.2; omega⟩, rfl⟩, zero_smul]

theorem boundary_mul : boundary k r (n + 1) * boundary k r n = 0 := by
  funext a
  have := vecMul_boundary (k := k) (n := n) (Koszul.d (X (R := k)) (Pi.single a.1 1))
  rw [Koszul.d_d] at this
  simp only [Koszul.d_eq_sum, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at this
  exact this

theorem boundary_homogeneous (a : Face r (n + 1)) (b : Face r n) : (boundary k r n a b).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (#b.1 - #a.1) := by
  rw [show (#b.1 - #a.1 : ℤ) = 1 by have := a.2; have := b.2; omega]
  refine (weightedHomogeneousSubmodule k _ _).sum_mem fun i _ => ?_
  split_ifs
  exacts [zsmul_mem (by exact isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) i) _, zero_mem _]

theorem boundary_exact (u : Face r (n + 1) → MvPolynomial (Fin (r + 1)) k) (h : u ᵥ* boundary k r n = 0) (z : n = 0 → ∀ a, constantCoeff (u a) = 0) :
    ∃ w, w ᵥ* boundary k r (n + 1) = u := by
  let c (T : Finset (Fin (r + 1))) := if h : #T + (n + 1) = r + 2 then u ⟨T, h⟩ else 0
  have e : (fun a => c a.1) = u := funext fun a => by simp [c, a.2]
  suffices ∃ b, Koszul.d (X (R := k)) b = c from this.elim fun b hb => ⟨fun a => b a.1, by rw [vecMul_boundary, hb, e]⟩
  refine Koszul.exists_d_eq_of_regular _ (fun a p => ?_) (funext fun T => ?_) ?_
  · simp only [smul_eq_mul, Ideal.mul_top, mem_ideal_span_X_image]
    intro H m hm
    obtain ⟨i, l, hi⟩ := H (.single a 1 + m) (by rwa [mem_support_iff, coeff_X_mul, ← mem_support_iff])
    exact ⟨i, l, by simpa [(Set.mem_Iio.1 l).ne'] using hi⟩
  · by_cases t : #T + n = r + 2
    · rw [← e, vecMul_boundary] at h
      exact congr_fun h ⟨T, t⟩
    refine sum_eq_zero fun i hi => ?_
    have : #(T.erase i) + (n + 1) ≠ r + 2 := by have := card_erase_add_one hi; omega
    simp only [c, this, ↓reduceDIte, smul_zero]
  have : constantCoeff (c univ) = 0 := by
    unfold c
    split_ifs with t
    exacts [z (by rw [card_fin] at t; omega) _, map_zero _]
  rw [smul_eq_mul, Ideal.mul_top, ← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  by_contra! H
  obtain rfl : m = 0 := Finsupp.ext fun i => H i trivial
  exact mem_support_iff.1 hm this

end GaussianCohomology.Angles.Syzygy
