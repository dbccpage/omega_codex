import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.Graph

namespace ArthurParameters.Spectator

open Round Polynomial

class IsPower (k : Type) [Field k] (q : ℕ) : Prop where
  out (R : Type) [CommRing R] [Algebra k R] : IsFrob R q

theorem exists_root {k B : Type} [Field k] [CommRing B] [Nontrivial B] [Algebra k B] {n : ℕ} (pos : n ≠ 0) {u : B} {φ : B →ₐ[k] B} (h : φ u = u ^ n) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : Algebra k R) (_ : IsScalarTower k B R) (U : R) (e : Module.Basis (Fin n) B R) (back : R →+* B),
      U ^ n = algebraMap _ _ u ∧ (∀ i, e i = U ^ i.1) ∧ (∀ x, back (algebraMap _ _ x) = φ x) ∧ back U = u :=
  ⟨AdjoinRoot (X ^ n - C u), inferInstance, inferInstance, inferInstance, inferInstance, .root _,
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C u pos)).basis.reindex (finCongr natDegree_X_pow_sub_C), AdjoinRoot.lift φ u (by simp [h]),
    sub_eq_zero.1 (by have := AdjoinRoot.eval₂_root (X ^ n - C u); rwa [eval₂_sub, eval₂_X_pow, eval₂_C] at this), fun i => (Module.Basis.reindex_apply ..).trans (PowerBasis.basis_eq_pow ..), by simp, by simp⟩

namespace Herm

variable (k : Type) [Field k] (q : ℕ) [hq : IsPower k q]

structure Coords where
  φ : Herm k q →ₐ[k] Herm k q
  φ_u : φ (u k q) = u k q ^ q ^ 2
  φ_y : φ (y k q) = y k q ^ q ^ 2
  l : Fin (q ^ 2) → Herm k q →ₗ[k] Herm k q
  mul (i z x) : l i (φ z * x) = z * l i x
  sum (x) : ∑ i, φ (l i x) * u k q ^ i.1 = x
  one : ∃ i, l i 1 = 1

theorem nonempty_coords : Nonempty (Coords k q) := by
  have h := hq.out (Herm k q)
  have := isDomain (k := k) h.two_le
  have pos : 0 < q ^ 2 := by nlinarith [h.two_le]
  have eq := equation k q
  rw [pow_succ, ← frob_apply, ← frob_apply] at eq
  have eq' := congr(frob q $eq)
  simp only [map_add, map_mul] at eq'
  obtain ⟨φ, φ_u, φ_y⟩ := exists_lift (k := k) (q := q) (a := u k q ^ q ^ 2) (b := y k q ^ q ^ 2) (by
    simpa only [sq, pow_mul, pow_succ _ q, ← frob_apply, map_add, map_mul] using congr(frob q $eq'))
  obtain ⟨R, _, _, _, _, U, e, back, hU, he, back_of, back_U⟩ := exists_root pos.ne' φ_u
  have := hq.out R
  have comm (x) : algebraMap (Herm k q) R (frob q x) = frob q (algebraMap _ _ x) := map_pow ..
  have E := congr(algebraMap _ R $eq)
  have E' := congr(algebraMap _ R $eq')
  simp only [map_add, map_mul, comm, sq, pow_mul, ← frob_apply] at E E' hU
  obtain ⟨ψ, ψ_u, ψ_y⟩ := exists_lift (k := k) (q := q) (a := U) (b := frob q U * U - frob q (frob q U * U) + algebraMap _ _ (y k q)) (by
    simp only [pow_succ, ← frob_apply, map_add, map_sub, map_mul, hU]; linear_combination E)
  have ψ_φ (x) : ψ (φ x) = algebraMap _ _ x := by
    induction x using induction with
    | const c => simp [← IsScalarTower.algebraMap_apply]
    | u => rw [φ_u, map_pow, ψ_u, sq, pow_mul]; exact hU
    | y => rw [φ_y, map_pow, ψ_y]; simp only [sq, pow_mul, ← frob_apply, map_add, map_sub, map_mul, hU]; linear_combination E' - E
    | _ _ _ a b => simp [a, b]
  have back_ψ (x) : back (ψ x) = x := by
    have comm (x) : back (frob q x) = frob q (back x) := map_pow ..
    induction x using induction with
    | const c => rw [ψ.commutes, IsScalarTower.algebraMap_apply k (Herm k q), back_of, φ.commutes]
    | u => rw [ψ_u, back_U]
    | y => simp only [ψ_y, map_add, map_sub, map_mul, comm, back_U, back_of, φ_y, sq, pow_mul, ← frob_apply]; linear_combination eq' - eq
    | _ _ _ a b => simp [a, b]
  let l (i) := (e.coord i).restrictScalars k ∘ₗ ψ.toLinearMap
  have mul (i z x) : l i (φ z * x) = z * l i x := by simp [l, ψ_φ, ← Algebra.smul_def]
  refine ⟨φ, φ_u, φ_y, l, mul, fun x => ?_, ⟨0, pos⟩, by simpa [he, l] using congr($(e.repr_self ⟨0, pos⟩) ⟨0, pos⟩)⟩
  have hl (i) : l i x = e.repr (ψ x) i := rfl
  simpa only [map_sum, Algebra.smul_def, map_mul, back_of, he, map_pow, back_U, back_ψ, hl] using congr(back $(e.sum_repr (ψ x)))

variable {k q}

def Coords.Bounded (B : Coords k q) (b : ℕ) : Prop := ∀ i (m : ℤ), ∀ x ∈ F k q ((q ^ 2 : ℕ) * m), B.l i x ∈ F k q (m + b)

omit hq in
theorem Coords.bounded (B : Coords k q) : ∃ b, ∀ c ≥ b, B.Bounded c := by
  obtain ⟨φ, φ_u, φ_y, l, mul, _, _⟩ := B
  choose d hd using fun i : Fin (q ^ 2) × Fin (q ^ 2) × Fin (q ^ 2) => exhaustive (l i.1 (u k q ^ i.2.1.1 * y k q ^ i.2.2.1))
  obtain ⟨b, le⟩ := Finite.exists_le d
  refine ⟨b.toNat, fun c _ i m => ?_⟩
  have pos := i.pos
  refine F_le (W := (F k q _).comap (l i)) fun s t h => ?_
  rw [Submodule.mem_comap, show u k q ^ s * y k q ^ t = φ (u k q ^ (s / q ^ 2) * y k q ^ (t / q ^ 2)) * (u k q ^ (s % q ^ 2) * y k q ^ (t % q ^ 2)) by
    rw [map_mul, mul_mul_mul_comm]; simp only [map_pow, φ_u, φ_y, ← pow_mul, ← pow_add, Nat.div_add_mod], mul]
  have := mono ((le _).trans (show b ≤ c by omega)) (hd (i, ⟨_, s.mod_lt pos⟩, ⟨_, t.mod_lt pos⟩))
  refine SetLike.mul_mem_graded (A := F k q) (i := m) (j := c) (monomial_mem (le_of_mul_le_mul_left (le_trans ?_ h) (by omega))) this
  norm_cast
  linarith [s.mul_div_le (q ^ 2), t.mul_div_le (q ^ 2)]

end Herm

end ArthurParameters.Spectator
