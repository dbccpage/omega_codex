import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
open Matrix

theorem exists_smithNormalForm_generators {O ι : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Fintype ι]
    (N : Submodule O (ι → O)) : ∃ (q : ℕ) (b : Fin q → ι → O) (d : Fin q → O) (la : Fin q → ι → O),
    (∀ j, b j ∈ N ∧ d j ≠ 0) ∧ ∀ v ∈ N, ∃ a : Fin q → O, v = ∑ j, a j • b j ∧ ∀ j, a j * d j = ∑ t, la j t * v t := by
  classical
  obtain ⟨q, S⟩ := N.smithNormalForm (Pi.basisFun O ι)
  refine ⟨q, fun j => S.bN j, S.a, fun j t => S.bM.repr (Pi.single t 1) (S.f j), fun j => ⟨(S.bN j).2, fun h => ?_⟩,
    fun v hv => ⟨fun j => S.bN.repr ⟨v, hv⟩ j, ?_, fun j => ?_⟩⟩
  · have h1 := S.snf j
    rw [h, zero_smul] at h1
    exact S.bN.ne_zero j (Subtype.ext h1)
  · have := congrArg Subtype.val (S.bN.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  · have h1 := S.repr_apply_embedding_eq_repr_smul ⟨v, hv⟩ (i := j)
    have h2 : v = ∑ t, v t • (Pi.single t 1 : ι → O) := by
      ext t
      simp [Pi.single_apply]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [mul_comm, ← h1]
    change S.bM.repr v (S.f j) = _
    conv_lhs => rw [h2]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem fg_det {S : Type} [CommRing S] [IsDomain S] [CharZero S] {k : ℕ} (A : Matrix (Fin k) (Fin k) S) :
    ∃ N : ℕ, ∀ n, N ≤ n → (Matrix.scalar (Fin k) (n : S) + A).det ≠ 0 := by
  have h1 : {x : S | (-A).charpoly.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot (-A).charpoly_monic.ne_zero
  have h2 := h1.preimage (f := fun n : ℕ => (n : S)) Nat.cast_injective.injOn
  obtain ⟨N, hN⟩ := h2.bddAbove
  refine ⟨N + 1, fun n hn h => ?_⟩
  have : n ≤ N := hN (by
    change Polynomial.eval _ _ = 0
    rw [Matrix.eval_charpoly, sub_neg_eq_add, h])
  omega

theorem fg_inj {S : Type} [CommRing S] [IsDomain S] [CharZero S] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (PowerSeries S)) : ∃ N : ℕ, ∀ (x : PowerSeries S) (w : Fin k → PowerSeries S),
    (∀ i (n : ℕ), (n : S) * PowerSeries.coeff n (w i) + PowerSeries.coeff n (∑ l, A i l * w l) =
      PowerSeries.coeff n (x * PowerSeries.X * w i)) →
    (∀ n, n < N → ∀ i, PowerSeries.coeff n (w i) = 0) → w = 0 := by
  obtain ⟨N, hN⟩ := fg_det (A.map (PowerSeries.coeff 0))
  refine ⟨N, fun x w hw h0 => ?_⟩
  have key : ∀ n i, PowerSeries.coeff n (w i) = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_cases hn : n < N
    · exact h0 n hn
    have e : ∀ (a : PowerSeries S) l, PowerSeries.coeff n (a * w l) =
        PowerSeries.coeff 0 a * PowerSeries.coeff n (w l) := fun a l => by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
      · rintro ⟨u, v⟩ h1 h2
        have h3 := Finset.mem_antidiagonal.1 h1
        have : v < n := by
          rcases Nat.eq_zero_or_pos u with rfl | hu
          · exact absurd (by rw [← h3]; simp) h2
          · simp only at h3; omega
        rw [ih v this, mul_zero]
      · simp
    have h4 : (Matrix.scalar (Fin k) (n : S) + A.map (PowerSeries.coeff 0)) *ᵥ
        (fun i => PowerSeries.coeff n (w i)) = 0 := by
      funext i
      have h5 := hw i n
      rw [e, map_sum] at h5
      simp only [e] at h5
      rw [add_mulVec, Pi.add_apply, scalar_apply, mulVec_diagonal]
      simpa [mulVec, dotProduct] using h5
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hN n (not_lt.1 hn)) h4) i
  funext i
  ext n
  simp [key]

end AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
