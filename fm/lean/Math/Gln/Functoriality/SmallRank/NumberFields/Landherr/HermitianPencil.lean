import Mathlib

open Polynomial Matrix
open scoped ComplexOrder

namespace UnitaryTraceComparison.LandherrPencil

theorem res_fin (f g : ℂ[X][X]) (hf : f.Monic) (hd : f.natDegree ≠ 0)
    (h : ∀ z, (f.map (evalRingHom 0)).eval z = 0 → (g.map (evalRingHom 0)).eval z ≠ 0) :
    {ε : ℂ | ∃ z, (f.map (evalRingHom ε)).eval z = 0 ∧ (g.map (evalRingHom ε)).eval z = 0}.Finite := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hd)
  have hc : IsCoprime (f.map (evalRingHom 0)) (g.map (evalRingHom 0)) :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z => by
      by_cases hz : (f.map (evalRingHom 0)).eval z = 0
      · exact Or.inr (by simpa using h z hz)
      · exact Or.inl (by simpa using hz)
  have h0 : resultant f g ≠ 0 := fun h0 => by
    have h1 := resultant_map_map f g f.natDegree g.natDegree (evalRingHom (0 : ℂ))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := evalRingHom (0 : ℂ)) (p := g))
    rw [h0, map_zero, hj, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hf.natDegree_map (evalRingHom (0 : ℂ)),
      (hf.map _).coeff_natDegree, one_pow, one_mul] at h1
    exact resultant_ne_zero _ _ hc h1
  refine (finite_setOfPred_isRoot h0).subset ?_
  rintro ε ⟨z, a, b⟩
  have := congrArg (fun p => (p.map (evalRingHom ε)).eval z) e
  simpa [a, b] using this.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem herm_iff {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    X ^ 2 ∣ A.charpoly ↔ A.rank + 2 ≤ Fintype.card ι := by
  have h : X ^ 2 ∣ A.charpoly ↔ 2 ≤ A.charpoly.roots.count 0 := by
    rw [count_roots, le_rootMultiplicity_iff A.charpoly_monic.ne_zero]; simp
  rw [h, hA.roots_charpoly_eq_eigenvalues, hA.rank_eq_card_non_zero_eigs, Multiset.count_map,
    Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    fun i => hA.eigenvalues i ≠ 0
  have e : (Multiset.filter (fun a => (0 : ℂ) = (RCLike.ofReal ∘ hA.eigenvalues) a) Finset.univ.val).card =
      (Finset.univ.filter fun i => ¬ hA.eigenvalues i ≠ 0).card := by
    change (Finset.univ.filter _).card = _
    congr 1; ext i; simp [eq_comm (a := (0 : ℂ))]
  rw [e, Finset.card_univ] at *
  omega

theorem base {S H : Matrix ι ι ℂ} (hS : S.IsHermitian) (hs : S.charpoly.Separable) (hH : H.PosDef) (z : ℂ)
    (hz : (scalar ι z + S).det = 0) : ¬ X ^ 2 ∣ ((scalar ι z + S) * H * (scalar ι z + S)).charpoly := by
  have hr : star z = z := by
    have : -z ∈ S.charpoly.roots := by
      rw [mem_roots S.charpoly_monic.ne_zero, IsRoot, eval_charpoly, map_neg, ← neg_add', det_neg, hz, mul_zero]
    rw [hS.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at this
    obtain ⟨i, -, hi⟩ := this
    rw [← neg_neg z, ← hi]; simp
  have hA : (scalar ι z + S).IsHermitian := by
    refine IsHermitian.add ?_ hS
    simp [IsHermitian, diagonal_conjTranspose, Pi.star_def, hr]
  obtain ⟨c, hc, rfl⟩ : ∃ c : Matrix ι ι ℂ, IsUnit c ∧ H = cᴴ * c := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
  have e : (scalar ι z + S) * (cᴴ * c) * (scalar ι z + S) =
      (c * (scalar ι z + S))ᴴ * (c * (scalar ι z + S)) := by
    rw [conjTranspose_mul, hA.eq]; simp only [Matrix.mul_assoc]
  rw [e, herm_iff (isHermitian_conjTranspose_mul_self _), rank_conjTranspose_mul_self,
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 hc), ← herm_iff hA]
  intro h
  have e2 : scalar ι z + S = S - scalar ι (-z) := by rw [map_neg]; abel
  rw [e2, charpoly_sub_scalar] at h
  have h2 := map_dvd (compRingHom (X + C z)) h
  simp only [coe_compRingHom_apply, comp_assoc] at h2
  simp at h2
  exact not_isUnit_X_add_C z (hs.squarefree _ (by rwa [← sq]))

theorem pencil [Nonempty ι] {S H : Matrix ι ι ℂ} (b b' : Matrix ι ι ℂ) (hS : S.IsHermitian)
    (hs : S.charpoly.Separable) (hH : H.PosDef) : {ε : ℂ | ∃ z,
      X ^ 2 ∣ ((scalar ι z + (S + ε • b')) * H * (scalar ι z + (S + ε • b))).charpoly}.Finite := by
  let Y : Matrix ι ι ℂ → Matrix ι ι ℂ[X] := fun b => S.map C + (X : ℂ[X]) • b.map C
  let W : Matrix ι ι ℂ → Matrix ι ι ℂ[X][X] := fun b => scalar ι X + (Y b).map C
  let G := W b' * (H.map C).map C * W b
  let φ : ℂ → ℂ → ℂ[X][X] →+* ℂ := fun ε z => (evalRingHom z).comp (mapRingHom (evalRingHom ε))
  have hW : ∀ ε z b, (W b).map (φ ε z) = scalar ι z + (S + ε • b) := fun ε z b => by
    ext i j; by_cases h : i = j <;> simp [W, Y, φ, h, mul_comm ε]
  have hH' : ∀ ε z, ((H.map C).map C).map (φ ε z) = H := fun ε z => by ext i j; simp [φ]
  have hd : ∀ b, (-Y b).charpoly = (W b).det := fun b => by
    rw [charpoly, charmatrix]; congr 1; ext i j : 2; simp [W]
  have h0 : ∀ ε z b, φ ε z (-Y b).charpoly = (scalar ι z + (S + ε • b)).det := fun ε z b => by
    rw [hd, RingHom.map_det, RingHom.mapMatrix_apply, hW]
  have h1 : ∀ ε z, φ ε z (G.charpoly.coeff 1) =
      ((scalar ι z + (S + ε • b')) * H * (scalar ι z + (S + ε • b))).charpoly.coeff 1 := fun ε z => by
    rw [← coeff_map, ← charpoly_map, Matrix.map_mul, Matrix.map_mul, hW, hW, hH']
  refine (res_fin ((-Y b').charpoly * (-Y b).charpoly) (G.charpoly.coeff 1)
    ((charpoly_monic _).mul (charpoly_monic _)) ?_ fun z hz h => ?_).subset ?_
  · rw [(charpoly_monic _).natDegree_mul (charpoly_monic _)]; simp
  · change φ 0 z _ = 0 at hz h
    rw [map_mul, h0, h0] at hz
    rw [h1] at h
    simp only [zero_smul, add_zero, mul_self_eq_zero] at hz h
    refine base hS hs hH z hz (X_pow_dvd_iff.2 fun d hd => ?_)
    interval_cases d
    · have := det_eq_sign_charpoly_coeff ((scalar ι z + S) * H * (scalar ι z + S))
      rw [det_mul, hz, mul_zero] at this
      simpa using this
    · exact h
  · rintro ε ⟨z, h⟩
    rw [X_pow_dvd_iff] at h
    refine ⟨z, ?_, (h1 ε z).trans (h 1 one_lt_two)⟩
    change φ ε z _ = 0
    have := det_eq_sign_charpoly_coeff ((scalar ι z + (S + ε • b')) * H * (scalar ι z + (S + ε • b)))
    rw [h 0 two_pos, mul_zero, det_mul, det_mul, mul_right_comm] at this
    rw [map_mul, h0, h0]
    exact (mul_eq_zero.1 this).resolve_right hH.det_pos.ne'

end UnitaryTraceComparison.LandherrPencil
