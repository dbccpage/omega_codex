import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Matrix

private theorem h4_eq {X : Type} [Fintype X] (π : Equiv.Perm X) (n : ℕ) (hn : 0 < n) (h1 : π ^ n = 1) (hf : ∀ i x, (π ^ i) x = x → n ∣ i) :
    ∃ (Y : Type) (e : Fin n × Y ≃ X), ∀ (i : Fin n) y, π (e (i, y)) = e (⟨(i + 1) % n, Nat.mod_lt _ hn⟩, y) := by
  have hm : ∀ k, π ^ (k % n) = π ^ k := fun k => (pow_eq_pow_mod k h1).symm
  let f : Fin n × Quotient (Equiv.Perm.SameCycle.setoid π) → X := fun z => (π ^ (z.1 : ℕ)) z.2.out
  have key : ∀ (i j : Fin n) a, i ≤ j → (π ^ (i : ℕ)) a = (π ^ (j : ℕ)) a → i = j := by
    intro i j a hij h
    have := hf (j - i) ((π ^ (i : ℕ)) a) (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij, h])
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    have : (i : ℕ) ≤ j := hij
    ext; omega
  refine ⟨_, Equiv.ofBijective f ⟨?_, ?_⟩, fun i y => ?_⟩
  · rintro ⟨i, y⟩ ⟨j, y'⟩ h
    have hy : y = y' := by
      rw [← Quotient.out_eq y, ← Quotient.out_eq y']
      apply Quotient.sound
      change π.SameCycle _ _
      have : π.SameCycle ((π ^ (i : ℕ)) y.out) ((π ^ (j : ℕ)) y'.out) := by
        have h' : (π ^ (i : ℕ)) y.out = (π ^ (j : ℕ)) y'.out := h
        rw [h']
      simpa using this
    subst hy
    rcases le_total i j with hij | hij
    · rw [key i j _ hij h]
    · rw [key j i _ hij h.symm]
  · intro x
    have : π.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x).out x := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) x
    obtain ⟨k, hk⟩ := this.exists_nat_pow_eq
    exact ⟨(⟨k % n, Nat.mod_lt _ hn⟩, Quotient.mk _ x), by simp only [f]; rw [hm, hk]⟩
  · change π ((π ^ (i : ℕ)) y.out) = (π ^ ((i + 1) % n)) y.out
    rw [hm, pow_succ', Equiv.Perm.mul_apply]

theorem thH4 : H4 := by
  classical
  intro X _ π n r hn h1 hf hc Θ hΘ
  obtain ⟨Y, e, he⟩ := h4_eq π n hn h1 hf
  have : Finite Y := Finite.of_injective (fun y => e (⟨0, hn⟩, y)) fun a b h => by simpa using h
  let _ := Fintype.ofFinite Y
  have hY : Fintype.card Y = r := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, hc] at this
    exact Nat.eq_of_mul_eq_mul_left hn this
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  let P : Matrix X X ℂ := (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrixAlgEquiv' Θ)
  let V : Matrix X X ℂ := reindex e e (blockDiagonal fun _ : Y => vandermonde fun i : Fin n => ζ ^ (i : ℕ))
  let d : X → ℂ := fun x => ζ ^ ((e.symm x).1 : ℕ)
  have hV : V.det ≠ 0 := by
    simp only [V]
    rw [det_reindex_self, det_blockDiagonal, Finset.prod_ne_zero_iff]
    intro _ _
    rw [det_vandermonde_ne_zero_iff]
    intro i j h
    exact Fin.ext (hζ.pow_inj i.2 j.2 h)
  have hPV : P * V = V * diagonal d := by
    ext x x'
    have : (P * V) x x' = V (π x) x' := by
      simp [P, mul_apply, LinearMap.toMatrixAlgEquiv'_apply, hΘ, Pi.single_apply, apply_ite]
    rw [this, mul_diagonal]
    obtain ⟨⟨i, y⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨j, y'⟩, rfl⟩ := e.surjective x'
    rw [he]
    simp only [V, d, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, vandermonde_apply]
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_succ, mul_pow]
    split_ifs <;> simp
  have hk : ∀ k, P ^ k * V = V * diagonal d ^ k := fun k => (SemiconjBy.pow_right (a := V) hPV.symm k).symm
  have hall : (P - 1 + ∑ i ∈ Finset.range n, P ^ i) * V = V * diagonal fun x => d x - 1 + ∑ i ∈ Finset.range n, d x ^ i := by
    have : (diagonal fun x => d x - 1 + ∑ i ∈ Finset.range n, d x ^ i) = diagonal d - 1 + ∑ i ∈ Finset.range n, diagonal d ^ i := by
      have := map_add (diagonalRingHom X ℂ) (d - 1) (∑ i ∈ Finset.range n, d ^ i)
      rw [map_sub, map_one, map_sum] at this
      simp only [map_pow, diagonalRingHom_apply] at this
      rw [← this]
      congr 1
      ext x
      simp
    rw [this, add_mul, sub_mul, mul_add, mul_sub, hPV, Finset.sum_mul, Finset.mul_sum]
    simp [hk]
  have hd := congrArg det hall
  rw [det_mul, det_mul, mul_comm, mul_right_inj' hV, det_diagonal] at hd
  have hL : ((LinearMap.det (Θ - 1 + ∑ i ∈ Finset.range n, Θ ^ i) : ℝ) : ℂ) = det (P - 1 + ∑ i ∈ Finset.range n, P ^ i) := by
    rw [← LinearMap.det_toMatrix']
    change algebraMap ℝ ℂ (det (LinearMap.toMatrixAlgEquiv' (Θ - 1 + ∑ i ∈ Finset.range n, Θ ^ i))) = _
    rw [RingHom.map_det]
    simp only [map_add, map_sub, map_one, map_sum, map_pow, P]
  have hp : ‖∏ i : Fin n, (ζ ^ (i : ℕ) - 1 + ∑ k ∈ Finset.range n, (ζ ^ (i : ℕ)) ^ k)‖ = (n : ℝ) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.prod_univ_eq_prod_range (fun i => ζ ^ i - 1 + ∑ k ∈ Finset.range (m + 1), (ζ ^ i) ^ k), Finset.prod_range_succ', norm_mul]
    have h2 := congrArg norm hζ.prod_one_sub_pow_eq_order
    rw [norm_prod] at h2 ⊢
    rw [Finset.prod_congr rfl (g := fun k => ‖1 - ζ ^ (k + 1)‖), h2]
    · simp only [pow_zero, one_pow, sub_self, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_succ, Complex.norm_natCast, sq]
    · intro k hk
      have hne : ζ ^ (k + 1) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by simpa using hk)
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, norm_sub_rev]
      simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hL, hd, ← e.prod_comp, Fintype.prod_prod_type_right]
  simp only [d, Equiv.symm_apply_apply]
  rw [Finset.prod_const, norm_pow, hp, Finset.card_univ, hY, pow_mul]
end ProPGrothendieck.MeasureValuedCocycles
