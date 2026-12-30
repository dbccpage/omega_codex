import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs

open scoped Matrix
open MeasureTheory Module

namespace DefiniteUnitaryGroup

theorem minkowski_exists_ne_zero_lattice_point_mem_cube {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (h0 : P.det ≠ 0) {r : ℝ}
    (hr : 0 < r) (h : |P.det| < r ^ Fintype.card ι) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ j, |∑ i, (z i : ℝ) * P i j| < r := by
  classical
  have hli : LinearIndependent ℝ P.row := Matrix.linearIndependent_rows_of_det_ne_zero h0
  let b : Basis ι ℝ (ι → ℝ) := basisOfPiSpaceOfLinearIndependent hli
  have hb : ⇑b = P.row := coe_basisOfPiSpaceOfLinearIndependent hli
  have hf := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨⟨x, hx⟩, hn, hm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hf
    (s := Metric.ball 0 r) (fun x hx => by simpa using hx) (convex_ball _ _) (by
      rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_ball _ hr, hb, Module.finrank_fintype_fun_eq_card,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_pow, mul_comm]
      exact mul_lt_mul_of_pos_left h (by positivity))
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  refine ⟨z, ?_, fun j => ?_⟩
  · rintro rfl
    exact hn (by simp)
  · have := (pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hm) j
    simpa [hb, Matrix.row] using this

theorem short {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] (b : Basis ι ℚ V)
    (β : LinearMap.BilinForm ℚ V) (hβ : β.Nondegenerate) (D : ℕ) : ∃ r : ℝ, ∀ L : Submodule ℤ V,
    L.FG → (∀ y, ∃ M : ℕ, 0 < M ∧ M • y ∈ L) →
    (∀ y, (∀ x ∈ L, ∃ k : ℤ, β y x = k) → D • y ∈ L) → 0 < D →
    ∃ x ∈ L, x ≠ 0 ∧ ∀ j, |(b.repr x j : ℝ)| < r := by
  classical
  have hb : (β.toMatrix b).det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hβ
  set c : ℝ := D ^ Fintype.card ι / |((β.toMatrix b).det : ℝ)| + 2 with hc
  have c1 : 1 < c := by
    have : (0 : ℝ) ≤ D ^ Fintype.card ι / |((β.toMatrix b).det : ℝ)| := by positivity
    linarith
  refine ⟨c, fun L fg hs hd hD => ?_⟩
  have := Module.Finite.of_basis b
  have lat : Submodule.IsLattice ℚ L := ⟨fg, eq_top_iff.2 fun y _ => by
    obtain ⟨M, hM, h⟩ := hs y
    have := Submodule.smul_mem _ (M : ℚ)⁻¹ (Submodule.subset_span (R := ℚ) h)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)] at this⟩
  let v₀ := Module.Free.chooseBasis ℤ L
  let v := v₀.reindex ((v₀.extendOfIsLattice ℚ).indexEquiv b)
  let u := v.extendOfIsLattice ℚ
  have hu : ∀ i, u i = v i := v.extendOfIsLattice_apply ℚ
  have hco : ∀ x : L, ∀ i, u.repr x i = v.repr x i := fun x i => by
    have : (x : V) = ∑ k, ((v.repr x k : ℤ) : ℚ) • u k := by
      conv_lhs => rw [← v.sum_repr x]
      simp only [hu, Submodule.coe_sum, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
    rw [this, u.repr_sum_self]
  set G := β.toMatrix u with hG
  have hG0 : G.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero u).1 hβ
  have hZ : ∀ i, D • (∑ k, G⁻¹ i k • u k) ∈ L := fun i => hd _ fun x hx => by
    refine ⟨v.repr ⟨x, hx⟩ i, ?_⟩
    have e : ∀ j, β (∑ k, G⁻¹ i k • u k) (u j) = (1 : Matrix ι ι ℚ) i j := fun j => by
      rw [← Matrix.nonsing_inv_mul G hG0.isUnit]
      simp [Matrix.mul_apply, hG]
    rw [← hco]
    conv_lhs => rw [← u.sum_repr x]
    rw [map_sum]
    simp only [map_smul, e]
    simp [Matrix.one_apply]
  let Z : Matrix ι ι ℤ := fun i k => v.repr ⟨_, hZ i⟩ k
  have hZG : Z.map (Int.castRingHom ℚ) = (D : ℚ) • G⁻¹ := by
    ext i k
    change ((v.repr ⟨_, hZ i⟩ k : ℤ) : ℚ) = _
    rw [← hco, map_nsmul, Finsupp.smul_apply, u.repr_sum_self]; simp
  have h1 : (Z.det : ℚ) * G.det = D ^ Fintype.card ι := by
    have := (Int.castRingHom ℚ).map_det Z
    rw [RingHom.mapMatrix_apply, hZG, Matrix.det_smul, Matrix.det_nonsing_inv, eq_intCast] at this
    rw [this, Ring.inverse_eq_inv', mul_assoc, inv_mul_cancel₀ hG0, mul_one]
  have h2 : |G.det| ≤ D ^ Fintype.card ι := by
    have z0 : Z.det ≠ 0 := fun e => by
      rw [e, Int.cast_zero, zero_mul] at h1
      exact absurd h1 (by positivity)
    have : (1 : ℚ) ≤ |(Z.det : ℚ)| := by exact_mod_cast Int.one_le_abs z0
    have e := congrArg abs h1
    rw [abs_mul, abs_of_nonneg (a := (D : ℚ) ^ _) (by positivity)] at e
    nlinarith [abs_nonneg G.det]
  have h3 : G.det = (b.toMatrix u).det ^ 2 * (β.toMatrix b).det := by
    rw [hG, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b u]
    simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  have h4 : (b.toMatrix u).det ≠ 0 := fun e => hG0 (by simp [h3, e])
  have e : ((b.toMatrix u)ᵀ.map (Rat.castHom ℝ)).det = ((b.toMatrix u).det : ℚ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]; rfl
  obtain ⟨z, z0, hz⟩ := minkowski_exists_ne_zero_lattice_point_mem_cube ((b.toMatrix u)ᵀ.map (Rat.castHom ℝ)) (by rw [e]; exact_mod_cast h4)
    (r := c) (by linarith) (by
      rw [e]
      refine lt_of_lt_of_le ?_ (le_self_pow₀ c1.le Fintype.card_ne_zero)
      have a : (((b.toMatrix u).det : ℚ) : ℝ) ^ 2 ≤ c - 2 := by
        rw [hc, add_sub_cancel_right, le_div_iff₀ (by positivity)]
        rw [h3, abs_mul, abs_of_nonneg (sq_nonneg _)] at h2
        exact_mod_cast h2
      nlinarith [sq_abs (((b.toMatrix u).det : ℚ) : ℝ), sq_nonneg (|(((b.toMatrix u).det : ℚ) : ℝ)| - 1)])
  refine ⟨(v.equivFun.symm z : L), Subtype.prop _, fun h => z0 ?_, fun j => ?_⟩
  · exact v.equivFun.symm.injective (Subtype.ext (by simpa using h))
  · convert hz j using 2
    simp [Basis.toMatrix_apply, hu]

end DefiniteUnitaryGroup
