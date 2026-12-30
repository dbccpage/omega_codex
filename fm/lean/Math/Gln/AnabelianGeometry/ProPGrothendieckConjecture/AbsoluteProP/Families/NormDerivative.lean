import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Filter Topology
section
variable (F K : Type) [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K]
theorem if_der : ∃ D : K →L[F] F, HasStrictFDerivAt (Algebra.norm F : K → F) D 1 ∧ D 1 ≠ 0 := by
  classical
  let b := Module.finBasis F K
  have an : AnalyticAt F (Algebra.norm F : K → F) 1 := by
    rw [show (Algebra.norm F : K → F) = fun y => ∑ σ : Equiv.Perm (Fin (Module.finrank F K)), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, Algebra.leftMulMatrix b y (σ i) i from
      funext fun y => (Algebra.norm_eq_matrix_det b y).trans (Matrix.det_apply' _)]
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap F F (σ i) i).comp (Algebra.leftMulMatrix b).toLinearMap)).analyticAt 1)
  refine ⟨_, an.hasStrictFDerivAt, fun h => ?_⟩
  have h1 : HasDerivAt (fun t : F => t • (1 : K)) ((1 : F) • (1 : K)) 1 := (hasDerivAt_id (1 : F)).smul_const 1
  have h2 := (an.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 h1 (one_smul _ _).symm)
  rw [one_smul, h, show (Algebra.norm F : K → F) ∘ (fun t : F => t • (1 : K)) = fun t => t ^ Module.finrank F K from
    funext fun t => by rw [Function.comp, ← Algebra.algebraMap_eq_smul_one, Algebra.norm_algebraMap]] at h2
  have h3 := h2.unique (hasDerivAt_pow _ 1)
  simp only [one_pow, mul_one] at h3
  exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 h3.symm)
end
theorem if_holds : NormFibreNearPoint := by
  intro p _ K _ _ _ _ h3 x hx U hU hc
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  obtain ⟨D, hD, D1⟩ := if_der ℚ_[p] K
  have x0 : x ≠ 0 := fun e => hx ⟨0, by simp [e]⟩
  have x1 : x - 1 ≠ 0 := fun e => hx ⟨1, by simp [sub_eq_zero.1 e]⟩
  have a0 : HasStrictFDerivAt (Algebra.norm ℚ_[p] : K → _) D (x⁻¹ * x) := by rwa [inv_mul_cancel₀ x0]
  have a1 : HasStrictFDerivAt (Algebra.norm ℚ_[p] : K → _) D ((x - 1)⁻¹ * (x - 1)) := by rwa [inv_mul_cancel₀ x1]
  obtain ⟨L, hf, hL'⟩ : ∃ L : K →L[ℚ_[p]] ℚ_[p] × ℚ_[p], HasStrictFDerivAt (fun y => (Algebra.norm ℚ_[p] (x⁻¹ * y), Algebra.norm ℚ_[p] ((x - 1)⁻¹ * (y - 1)))) L x ∧
      ∀ h, L h = (D (x⁻¹ * h), D ((x - 1)⁻¹ * h)) := ⟨_, (a0.comp x ((hasStrictFDerivAt_id (𝕜 := ℚ_[p]) x).const_mul x⁻¹)).prodMk (a1.comp x (((hasStrictFDerivAt_id (𝕜 := ℚ_[p]) x).sub_const 1).const_mul (x - 1)⁻¹)), fun _ => rfl⟩
  have sj : L.range = ⊤ := by
    by_contra n
    obtain ⟨φ, φ0, k⟩ := L.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 n)
    have e : ∀ u v, φ (u, v) = φ (1, 0) * u + φ (0, 1) * v := fun u v => by
      rw [show (u, v) = u • ((1 : ℚ_[p]), (0 : ℚ_[p])) + v • (0, 1) by simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm u, mul_comm v]
    generalize φ (1, 0) = α, φ (0, 1) = β at e
    have c : α • x⁻¹ + β • (x - 1)⁻¹ = 0 := by
      by_contra c
      have : φ (L (α • x⁻¹ + β • (x - 1)⁻¹)⁻¹) = 0 := k ⟨_, rfl⟩
      rw [hL', e, ← smul_eq_mul, ← smul_eq_mul β, ← map_smul, ← map_smul, ← map_add, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, mul_inv_cancel₀ c] at this
      exact D1 this
    have c' : algebraMap _ K (α + β) * x = algebraMap _ K α := by
      rw [Algebra.smul_def, Algebra.smul_def] at c
      field_simp at c
      rw [map_add]
      linear_combination c
    have s : α + β = 0 := by
      by_contra s
      exact hx ⟨α / (α + β), by rw [map_div₀, ← c', mul_div_cancel_left₀ _ ((map_ne_zero _).2 s)]⟩
    rw [s, map_zero, zero_mul, eq_comm, map_eq_zero] at c'
    rw [c', zero_add] at s
    exact φ0 (LinearMap.ext fun ⟨u, v⟩ => by simp [e, c', s])
  have : Nontrivial L.ker := Module.nontrivial_of_finrank_pos (R := ℚ_[p]) (by
    have := L.toLinearMap.finrank_range_add_finrank_ker
    rw [sj, finrank_top, Module.finrank_prod, Module.finrank_self] at this
    omega)
  have m := hf.mem_implicitToOpenPartialHomeomorph_source sj
  have s0 := hf.implicitToOpenPartialHomeomorph_self sj
  have fs := hf.implicitToOpenPartialHomeomorph_fst sj
  generalize hf.implicitToOpenPartialHomeomorph _ _ sj = e at m s0 fs
  have w := (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds (s0 ▸ e.image_mem_nhds m hU)
  obtain ⟨z, n, y, u, o⟩ := ((hc.image fun y => (e y).2).dense_compl ℚ_[p]).inter_nhds_nonempty w
  have q := (fs y).symm.trans (congrArg Prod.fst o)
  simp only [map_mul, Prod.mk.injEq] at q
  exact n ⟨y, ⟨u, mul_left_cancel₀ (Algebra.norm_ne_zero_iff.2 (inv_ne_zero x0)) q.1, mul_left_cancel₀ (Algebra.norm_ne_zero_iff.2 (inv_ne_zero x1)) q.2⟩, congrArg Prod.snd o⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
