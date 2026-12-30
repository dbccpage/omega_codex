import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.GaussNorm

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

section Core

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def polynomialAdjoinSubring (O : Subring K) (x : L) : Subring L :=
  (eval₂RingHom ((algebraMap K L).comp O.subtype) x).range

theorem mem_polynomialAdjoinSubring_iff (O : Subring K) (x y : L) :
    y ∈ polynomialAdjoinSubring O x ↔ ∃ p : K[X], (∀ i, p.coeff i ∈ O) ∧ aeval x p = y := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.map O.subtype, fun i => by simp [coeff_map], ?_⟩
    simp [aeval_def, eval₂_map]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := O.subtype) p).2
      (fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩))
    refine ⟨q, ?_⟩
    simp [← hq, aeval_def, eval₂_map]

theorem polynomialAdjoinSubring_alg (O : Subring K) (x : L) {a : K} (ha : a ∈ O) :
    algebraMap K L a ∈ polynomialAdjoinSubring O x :=
  (mem_polynomialAdjoinSubring_iff O x _).2 ⟨C a, fun i => by
    rw [coeff_C]; split_ifs
    · exact ha
    · exact zero_mem _, by simp⟩

theorem polynomialAdjoinSubring_x (O : Subring K) (x : L) : x ∈ polynomialAdjoinSubring O x :=
  (mem_polynomialAdjoinSubring_iff O x _).2 ⟨X, fun i => by
    rw [coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _, by simp⟩

theorem polynomialAdjoinSubring_aeval (O : Subring K) (x : L) {p : K[X]} (hp : ∀ i, p.coeff i ∈ O) :
    aeval x p ∈ polynomialAdjoinSubring O x := (mem_polynomialAdjoinSubring_iff O x _).2 ⟨p, hp, rfl⟩

theorem minpolyDiv_mem (O : Subring K) (x : L)
    (hmin : ∀ i, (minpoly K x).coeff i ∈ O) (i : ℕ) :
    (minpolyDiv K x).coeff i ∈ polynomialAdjoinSubring O x := by
  have key : ∀ n i, (minpolyDiv K x).natDegree + 1 ≤ i + n →
      (minpolyDiv K x).coeff i ∈ polynomialAdjoinSubring O x := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ n ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      exact add_mem (polynomialAdjoinSubring_alg O x (hmin _))
        (mul_mem (ih (i + 1) (by omega)) (polynomialAdjoinSubring_x O x))
  exact key ((minpolyDiv K x).natDegree + 1) i (by omega)

theorem euler_derivative_minpoly_mul_mem_adjoin [FiniteDimensional K L] (O : Subring K) (x : L)
    (hx : Algebra.adjoin K {x} = ⊤) (hmin : ∀ i, (minpoly K x).coeff i ∈ O) (z : L)
    (htr : ∀ i : ℕ, Algebra.trace K L (z * x ^ i) ∈ O) :
    aeval x (derivative (minpoly K x)) * z ∈ polynomialAdjoinSubring O x := by
  by_cases h0 : aeval x (derivative (minpoly K x)) = 0
  · rw [h0, zero_mul]; exact zero_mem _
  have hKx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsepx : IsSeparable K x := by
    rw [IsSeparable, separable_iff_derivative_ne_zero (minpoly.irreducible hKx)]
    intro h; apply h0; rw [h, map_zero]
  have htop : IntermediateField.adjoin K {x} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hKx.isAlgebraic).2 hx
  have : Algebra.IsSeparable K (IntermediateField.adjoin K {x}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 hsepx
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {x})
      ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  let pb := (Algebra.adjoin.powerBasis' hKx).map
    ((Subalgebra.equivOfEq _ _ hx).trans (Subalgebra.topEquiv))
  have pbgen : pb.gen = x := by simp [pb]
  have hz := pb.basis.traceDual.sum_repr z
  rw [← hz, Finset.mul_sum]
  refine Subring.sum_mem _ (fun i _ => ?_)
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq, pbgen,
    Algebra.traceForm_apply, pb.basis_eq_pow, pbgen, Algebra.smul_def, mul_left_comm,
    mul_div_cancel₀ _ h0]
  exact mul_mem (polynomialAdjoinSubring_alg O x (htr _)) (minpolyDiv_mem O x hmin _)

theorem derivative_multiple_mul_mem_polynomialAdjoinSubring [FiniteDimensional K L] (O : Subring K) (x : L)
    (hx : Algebra.adjoin K {x} = ⊤) (hmin : ∀ i, (minpoly K x).coeff i ∈ O) (F G : K[X])
    (hFG : F = minpoly K x * G) (hG : ∀ i, G.coeff i ∈ O) (z : L)
    (htr : ∀ i : ℕ, Algebra.trace K L (z * x ^ i) ∈ O) :
    aeval x (derivative F) * z ∈ polynomialAdjoinSubring O x := by
  have : aeval x (derivative F) = aeval x (derivative (minpoly K x)) * aeval x G := by
    rw [hFG]; simp [derivative_mul, minpoly.aeval]
  rw [this, mul_right_comm]
  exact mul_mem (euler_derivative_minpoly_mul_mem_adjoin O x hx hmin z htr) (polynomialAdjoinSubring_aeval O x hG)

end Core

end

end AbsoluteGrothendieck.GaussFields.H0
