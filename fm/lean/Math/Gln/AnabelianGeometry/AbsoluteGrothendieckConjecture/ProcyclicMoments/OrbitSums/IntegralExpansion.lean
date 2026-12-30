import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.IntegralCoordinates

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {e : ℚ_[p] → ℂ_[p]}

theorem int_coeff_int (i j : ℕ) : ∃ c : ℤ, ((X - C (1 : ℚ_[p])) ^ i).coeff j = (c : ℚ_[p]) := by
  refine ⟨((X - C (1 : ℤ)) ^ i).coeff j, ?_⟩
  have h : ((X - C (1 : ℚ_[p])) ^ i) = ((X - C (1 : ℤ)) ^ i).map (Int.castRingHom ℚ_[p]) := by
    simp [Polynomial.map_pow, Polynomial.map_sub]
  rw [h, coeff_map]; simp

theorem int_comp_coeff_le {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N))
    (R : ℚ_[p][X]) (hR : R.natDegree < (p ^ N).totient) (j : ℕ) :
    ‖(R.comp (X - C 1)).coeff j‖ ≤ p * ‖aeval (ζ - 1) R‖ := by
  classical
  have hexp : R.comp (X - C 1) =
      ∑ i ∈ Finset.range ((p ^ N).totient), C (R.coeff i) * (X - C 1) ^ i := by
    conv_lhs => rw [as_sum_range' R _ hR]
    rw [comp, eval₂_finsetSum]
    apply Finset.sum_congr rfl; intro i _; rw [eval₂_monomial]
  rw [hexp, finsetSum_coeff]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [coeff_C_mul, norm_mul]
  obtain ⟨c, hc⟩ := int_coeff_int (p := p) i j
  rw [hc]
  calc ‖R.coeff i‖ * ‖(c : ℚ_[p])‖ ≤ ‖R.coeff i‖ * 1 :=
        mul_le_mul_of_nonneg_left (Padic.norm_int_le_one c) (norm_nonneg _)
    _ ≤ p * ‖aeval (ζ - 1) R‖ := by rw [mul_one]; exact int_coeff_le hN hζ R hR i

theorem exists_bounded_character_expansion (he : AbsoluteGrothendieck.SecondMomentDistributions.IsAddCharWithIntegerKernel p e) (N : ℕ) {T : Type} (s : Finset T) (z : T → ℚ_[p])
    (n : T → ℤ) :
    ∃ a : ℕ → ℚ_[p], ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) =
        ∑ j ∈ Finset.range (p ^ N), algebraMap ℚ_[p] ℂ_[p] (a j) * e ((j : ℚ_[p]) / (p : ℚ_[p]) ^ N) ∧
      ∀ j, ‖a j‖ ≤ p * ‖∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N)‖ := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set ζ := e (1 / (p : ℚ_[p]) ^ N) with hζdef
  have hζ : IsPrimitiveRoot ζ (p ^ N) := int_prim he N
  set P : ℚ_[p][X] := ∑ t ∈ s, C (z t) * X ^ (n t % ((p : ℤ) ^ N)).toNat with hPdef
  have hP : aeval ζ P =
      ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) := by
    rw [hPdef, map_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [map_mul, aeval_C, map_pow, aeval_X, int_e_int_div he]
  have he_j : ∀ j : ℕ, e ((j : ℚ_[p]) / (p : ℚ_[p]) ^ N) = ζ ^ j := fun j => int_e_nat_div he N j
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have hy0 : ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ 0) =
        algebraMap ℚ_[p] ℂ_[p] (∑ t ∈ s, z t) := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro t _
      rw [pow_zero, div_one, int_e_int he, mul_one]
    refine ⟨fun j => if j = 0 then ∑ t ∈ s, z t else 0, ?_, ?_⟩
    · rw [hy0, pow_zero, Finset.range_one, Finset.sum_singleton]
      dsimp only
      rw [if_pos rfl, he_j 0, pow_zero, mul_one]
    · intro j
      rw [hy0, norm_algebraMap']
      dsimp only
      split_ifs
      · exact le_mul_of_one_le_left (norm_nonneg _) hp1
      · rw [norm_zero]; positivity
  set φ := (p ^ N).totient with hφ
  set M : ℚ_[p][X] := (cyclotomic (p ^ N) ℚ_[p]).comp (X + C 1) with hMdef
  have hMmon : M.Monic := (cyclotomic.monic _ _).comp_X_add_C 1
  have hMdeg : M.natDegree = φ := by
    rw [hMdef, natDegree_comp, natDegree_cyclotomic, natDegree_X_add_C, mul_one]
  have hcyc : aeval ζ (cyclotomic (p ^ N) ℚ_[p]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (isRoot_cyclotomic_iff_charZero (pow_pos (Fact.out : p.Prime).pos N)).2 hζ
  have hMroot : aeval (ζ - 1) M = 0 := by
    rw [hMdef, aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel, hcyc]
  set R := (P.comp (X + C 1)) %ₘ M with hRdef
  have hR : aeval (ζ - 1) R = aeval ζ P := by
    rw [hRdef, aeval_modByMonic_eq_self_of_root hMroot, aeval_comp, map_add, aeval_X,
      aeval_C, map_one, sub_add_cancel]
  have hφpos : 0 < φ := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)
  have hM1 : M ≠ 1 := by
    intro h; have := congrArg natDegree h; rw [hMdeg, natDegree_one] at this; omega
  have hRdeg : R.natDegree < φ := hMdeg ▸ natDegree_modByMonic_lt _ hMmon hM1
  set G := R.comp (X - C 1) with hGdef
  have hGdeg : G.natDegree < p ^ N := by
    calc G.natDegree = R.natDegree * 1 := by rw [hGdef, natDegree_comp, natDegree_X_sub_C]
      _ < φ := by omega
      _ ≤ p ^ N := Nat.totient_le _
  have hG : aeval ζ G = aeval ζ P := by
    rw [hGdef, aeval_comp, map_sub, aeval_X, aeval_C, map_one, hR]
  refine ⟨G.coeff, ?_, ?_⟩
  · rw [← hP, ← hG, aeval_eq_sum_range' hGdeg]
    apply Finset.sum_congr rfl; intro j _; rw [Algebra.smul_def, he_j]
  · intro j; rw [← hP, ← hR]; exact int_comp_coeff_le hN hζ R hRdeg j

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
