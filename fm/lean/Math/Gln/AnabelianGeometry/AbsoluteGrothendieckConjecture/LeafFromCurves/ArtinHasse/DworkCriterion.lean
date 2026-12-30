import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.DworkCriterionLemmas

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

theorem dwork_criterion_padic (f E : PowerSeries ℚ_[p]) (hf0 : constantCoeff f = 1)
    (hE : ∀ m, ‖coeff m (E - 1)‖ ≤ (p : ℝ)⁻¹)
    (hrel : f ^ p = f.subst (X ^ p : PowerSeries ℚ_[p]) * E) : ∀ m, ‖coeff m f‖ ≤ 1 := by
  have hpp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hpp.ne_zero
  have hs : HasSubst (X ^ p : PowerSeries ℚ_[p]) := HasSubst.X_pow hp0
  intro m
  induction m using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, hf0, norm_one]
  set z : ℕ → ℤ_[p] := fun m => if h : m < n then (⟨coeff m f, ih m h⟩ : ℤ_[p]) else 0 with hz
  set V' : Polynomial ℤ_[p] := ∑ m ∈ Finset.range n, Polynomial.monomial m (z m) with hV'
  set V : Polynomial ℚ_[p] := V'.map ι with hV
  have hVc : ∀ j, V.coeff j = if j < n then coeff j f else 0 := by
    intro j
    rw [hV, Polynomial.coeff_map, hV', Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · have hzj : z j = (⟨coeff j f, ih j hj⟩ : ℤ_[p]) := dif_pos hj
      rw [hzj]; rfl
    · simp
  have hVn : ∀ j, ‖V.coeff j‖ ≤ 1 := by
    intro j; rw [hVc]; split_ifs with hj
    · exact ih j hj
    · simp
  set w : PowerSeries ℚ_[p] := PowerSeries.mk fun m => coeff (m + n) f with hw
  set A : PowerSeries ℚ_[p] := (V : PowerSeries ℚ_[p]) with hA
  have hsplit : f = A + X ^ n * w := by
    ext j
    rw [map_add, hA, Polynomial.coeff_coe, hVc, coeff_X_pow_mul', hw, coeff_mk]
    by_cases hj : j < n
    · rw [if_pos hj, if_neg (by omega), add_zero]
    · rw [if_neg hj, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]
  have hA0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hA, Polynomial.coeff_coe, hVc, if_pos hn,
      coeff_zero_eq_constantCoeff_apply, hf0]
  have hw0 : constantCoeff w = coeff n f := by
    rw [← coeff_zero_eq_constantCoeff_apply, hw, coeff_mk, zero_add]
  obtain ⟨Q, hQ⟩ := exists_add_pow_eq_add_sq_mul A (X ^ n * w) p
  have hL : coeff n (f ^ p) = coeff n (A ^ p) + (p : ℚ_[p]) * coeff n f := by
    have e1 : (p : PowerSeries ℚ_[p]) * A ^ (p - 1) * (X ^ n * w) =
        X ^ n * (C (p : ℚ_[p]) * (A ^ (p - 1) * w)) := by
      rw [← map_natCast (C (R := ℚ_[p])) p]; ring
    have e2 : (X ^ n * w) ^ 2 * Q = X ^ (2 * n) * (w ^ 2 * Q) := by ring
    have h3 : coeff n (X ^ (2 * n) * (w ^ 2 * Q)) = 0 := coeff_X_pow_mul_lt _ (by omega)
    have h4 : coeff n (X ^ n * (C (p : ℚ_[p]) * (A ^ (p - 1) * w))) = (p : ℚ_[p]) * coeff n f := by
      rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
        map_mul, map_mul, map_pow, hA0, hw0, constantCoeff_C, one_pow, one_mul]
    conv_lhs => rw [hsplit]
    rw [hQ, map_add, map_add, e1, e2, h3, h4, add_zero]
  have hR : coeff n (f.subst (X ^ p : PowerSeries ℚ_[p]) * E) =
      coeff n (A.subst (X ^ p : PowerSeries ℚ_[p]) * E) := by
    have e3 : (X ^ n * w).subst (X ^ p : PowerSeries ℚ_[p]) * E =
        X ^ (p * n) * (w.subst (X ^ p : PowerSeries ℚ_[p]) * E) := by
      rw [subst_mul hs, subst_pow hs, subst_X hs, ← pow_mul]; ring
    rw [hsplit, subst_add hs, add_mul, map_add, e3,
      coeff_X_pow_mul_lt _ (by nlinarith [hpp.two_le]), add_zero]
  have hAe : A.subst (X ^ p : PowerSeries ℚ_[p]) = ((Polynomial.expand ℚ_[p] p V : Polynomial ℚ_[p]) :
      PowerSeries ℚ_[p]) := by
    ext j
    rw [coeff_subst_X_pow hp0, hA, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_expand hpp.pos]
    split_ifs <;> simp
  have hS : ∀ i, ‖coeff i (A.subst (X ^ p : PowerSeries ℚ_[p]))‖ ≤ 1 := by
    intro i
    rw [hAe, Polynomial.coeff_coe, Polynomial.coeff_expand hpp.pos]
    split_ifs
    · exact hVn _
    · simp
  have hF : ∀ i, ‖coeff i (A.subst (X ^ p : PowerSeries ℚ_[p]) - A ^ p)‖ ≤ (p : ℝ)⁻¹ := by
    intro i
    have e4 : A.subst (X ^ p : PowerSeries ℚ_[p]) - A ^ p =
        (((Polynomial.expand ℤ_[p] p V' - V' ^ p).map ι : Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) := by
      rw [hAe, hA, Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, ← hV,
        Polynomial.coe_sub, Polynomial.coe_pow]
    rw [e4, Polynomial.coeff_coe, Polynomial.coeff_map]
    exact (PadicInt.norm_def).symm.le.trans (frobenius_norm_coeff_expand_sub_pow_le_inv V' i)
  have hD : ‖coeff n (A.subst (X ^ p : PowerSeries ℚ_[p]) * E - A ^ p)‖ ≤ (p : ℝ)⁻¹ := by
    have e5 : A.subst (X ^ p : PowerSeries ℚ_[p]) * E - A ^ p =
        A.subst (X ^ p : PowerSeries ℚ_[p]) * (E - 1) + (A.subst (X ^ p : PowerSeries ℚ_[p]) - A ^ p) := by
      ring
    rw [e5, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_coeff_integral_mul_le _ _ hS (by positivity) hE n) (hF n))
  have hkey : (p : ℚ_[p]) * coeff n f = coeff n (A.subst (X ^ p : PowerSeries ℚ_[p]) * E - A ^ p) := by
    rw [map_sub, ← hR, ← hrel, hL]; ring
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have := hD
  rw [← hkey, norm_mul, hpn] at this
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hpos

end

end AbsoluteGrothendieck.TiltCurvesLeaf
