import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution

namespace ProPGrothendieck.FourPuncturedLine
open Matrix
variable {C : Type} [Field C]

theorem eq_smul_one_add_smul_of_commute_nonscalar {Y A : Matrix (Fin 2) (Fin 2) C} (hY : ¬ ∃ c : C, Y = c • 1) (h : Commute Y A) :
    ∃ α β : C, A = α • 1 + β • Y := by
  have e := fun i j => congrFun (congrFun h.eq i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  simp only [mul_apply, Fin.sum_univ_two] at e00 e01 e10
  have key : ∀ β : C, A 0 1 = β * Y 0 1 → A 1 0 = β * Y 1 0 → A 0 0 - A 1 1 = β * (Y 0 0 - Y 1 1) →
      ∃ α β : C, A = α • 1 + β • Y := by
    intro β h1 h2 h3
    refine ⟨A 0 0 - β * Y 0 0, β, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
    linear_combination -h3
  by_cases hb : Y 0 1 = 0
  · by_cases hc : Y 1 0 = 0
    · have hd : Y 0 0 - Y 1 1 ≠ 0 := by
        intro hd
        refine hY ⟨Y 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc]
        linear_combination -hd
      refine key ((A 0 0 - A 1 1) / (Y 0 0 - Y 1 1)) ?_ ?_ ?_ <;> field_simp
      · linear_combination e01
      · linear_combination -e10
    · refine key (A 1 0 / Y 1 0) ?_ ?_ ?_ <;> field_simp
      · linear_combination -e00
      · linear_combination e10
  · refine key (A 0 1 / Y 0 1) ?_ ?_ ?_ <;> field_simp
    · linear_combination e00
    · linear_combination -e01

theorem tw_comm {Y A B : Matrix (Fin 2) (Fin 2) C} (hY : ¬ ∃ c : C, Y = c • 1) (h : Commute Y A)
    (h' : Commute Y B) : Commute A B := by
  obtain ⟨α, β, rfl⟩ := eq_smul_one_add_smul_of_commute_nonscalar hY h
  exact ((Commute.one_left B).smul_left α).add_left (h'.smul_left β)

theorem tw_line {N : Matrix (Fin 2) (Fin 2) C} (hN : N ≠ 0) {v w : Fin 2 → C} (hv : v ≠ 0)
    (h : N.mulVec v = 0) (h' : N.mulVec w = 0) : ∃ c : C, w = c • v := by
  have d : v 0 * w 1 - v 1 * w 0 = 0 := by
    by_contra d
    apply hN
    ext i j
    have a := congrFun h i
    have b := congrFun h' i
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at a b
    fin_cases j
    · apply mul_left_cancel₀ d
      simp only [Fin.zero_eta, Matrix.zero_apply, mul_zero]
      linear_combination w 1 * a - v 1 * b
    · apply mul_left_cancel₀ d
      simp only [Fin.mk_one, Matrix.zero_apply, mul_zero]
      linear_combination v 0 * b - w 0 * a
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨w 1 / v 1, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;> field_simp
    linear_combination -d
  · refine ⟨w 0 / v 0, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;> field_simp
    linear_combination d

theorem tw_center {g : GL (Fin 2) C} {c : C} (h : g.1 = c • 1) : g ∈ Subgroup.center (GL (Fin 2) C) := by
  rw [Subgroup.mem_center_iff]
  intro k
  apply Units.ext
  simp [h]

theorem tw_sq {g N : Matrix (Fin 2) (Fin 2) C} {y : C} (h : g * N = y • (N * g)) (hy : y ^ 2 = 1) :
    Commute N (g ^ 2) := by
  show N * g ^ 2 = g ^ 2 * N
  rw [sq, mul_assoc g g, h, Matrix.mul_smul, ← mul_assoc g, h, Matrix.smul_mul, smul_smul, ← sq y, hy,
    one_smul, mul_assoc]

theorem commute_sq_GL_of_commute_sq_val {A B : GL (Fin 2) C} (h : Commute (A.1 ^ 2) (B.1 ^ 2)) : Commute (A ^ 2) (B ^ 2) := by
  apply Units.ext
  simpa using h.eq

theorem tw_holds : OpenSubgroupToKernel := by
  intro G C _ _ _ _ r D a ha b hb hab hirr U hU hUc
  have P1 : ∀ Y, (∀ g ∈ U, Commute Y (r g).1) → ∃ c : C, Y = c • 1 := by
    intro Y hY
    by_contra hs
    obtain ⟨u, huU, hu⟩ := SetLike.not_le_iff_exists.mp hUc
    set N : Matrix (Fin 2) (Fin 2) C := Y - (Y.trace / 2) • 1 with hN
    have ht : N.trace = 0 := by simp [hN]
    have hNs : ¬ ∃ c : C, N = c • 1 := by
      rintro ⟨c, hc⟩
      exact hs ⟨c + Y.trace / 2, by rw [add_smul, ← hc, hN, sub_add_cancel]⟩
    have hN0 : N ≠ 0 := fun h => hNs ⟨0, by simp [h]⟩
    have hNc : ∀ g ∈ U, Commute N (r g).1 := fun g hg =>
      (hY g hg).sub_left ((Commute.one_left _).smul_left _)
    clear_value N
    obtain ⟨α, β, hM⟩ := eq_smul_one_add_smul_of_commute_nonscalar hNs (hNc u huU)
    have hβ : β ≠ 0 := by
      rintro rfl
      exact hu (tw_center (c := α) (by simpa using hM))
    have H : ∀ g, ∃ y : C, (r g).1 * N = y • (N * (r g).1) := by
      intro g
      obtain ⟨α', β', hM'⟩ := eq_smul_one_add_smul_of_commute_nonscalar hNs (hNc _ (hU.conj_mem u huU g))
      have e : (r (g * u * g⁻¹)).1 * (r g).1 = (r g).1 * (r u).1 := by
        rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
      have t : (r (g * u * g⁻¹)).1.trace = (r u).1.trace := by
        rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_mul_comm, ← mul_assoc,
          Units.inv_mul, one_mul]
      rw [hM, hM'] at t e
      have hα : α' = α := by simpa [ht] using t
      subst hα
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        add_right_inj] at e
      exact ⟨β⁻¹ * β', by rw [mul_smul, e, inv_smul_smul₀ hβ]⟩
    by_cases hd : N.det = 0
    · obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      obtain ⟨g, -, hg⟩ := hirr v hv
      obtain ⟨y, hy⟩ := H g
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hN0 ((r g).isUnit.mul_right_eq_zero.mp (by simpa using hy))
      have : N.mulVec ((r g).1.mulVec v) = 0 := by
        have := congrArg (·.mulVec v) hy
        simp only [smul_mulVec, ← mulVec_mulVec, hNv, mulVec_zero] at this
        exact (smul_eq_zero.mp this.symm).resolve_left hy0
      obtain ⟨c, hc⟩ := tw_line hN0 hv hNv this
      exact hg c hc
    · have K : ∀ g, Commute N ((r g).1 ^ 2) := by
        intro g
        obtain ⟨y, hy⟩ := H g
        refine tw_sq hy ?_
        have e := congrArg det hy
        simp only [det_smul, det_mul, Fintype.card_fin] at e
        apply mul_right_cancel₀ (mul_ne_zero hd (r g).det_ne_zero)
        linear_combination -e
      exact hab (commute_sq_GL_of_commute_sq_val (tw_comm hNs (K a) (K b)))
  refine ⟨P1, fun r' Y hD hdet hY => ?_⟩
  have Z : ∀ g, ∃ c : C, c ^ 2 = 1 ∧ (r' g).1 * Y.1 = c • (Y.1 * (r g).1) := by
    intro g
    obtain ⟨c, hc⟩ := P1 ((Y * r g)⁻¹ * (r' g * Y)).1 (by
      intro u hu
      apply Commute.units_val
      have e1 := hY u hu
      have e2 := hY _ (hU.conj_mem u hu g)
      simp only [map_mul, map_inv] at e2
      have e3 : r' u = Y * r u * Y⁻¹ := by rw [← e1]; group
      rw [e3] at e2
      show _ * _ = _ * _
      calc _ = (Y * r g)⁻¹ * (r' g * (Y * r u * Y⁻¹) * (r' g)⁻¹ * Y) * (Y⁻¹ * r' g * Y) := by group
        _ = _ := by rw [e2]; group)
    have e : (r' g).1 * Y.1 = c • (Y.1 * (r g).1) := by
      rw [← Units.val_mul, ← Units.val_mul, ← mul_one (Y * r g).1, ← Matrix.mul_smul, ← hc,
        ← Units.val_mul, mul_inv_cancel_left]
    refine ⟨c, ?_, e⟩
    have e' := congrArg det e
    have d : (r' g).1.det = (r g).1.det := by simpa using congrArg Units.val (hdet g)
    simp only [det_smul, det_mul, Fintype.card_fin, d] at e'
    apply mul_right_cancel₀ (mul_ne_zero Y.det_ne_zero (r g).det_ne_zero)
    linear_combination -e'
  have hYs : ∃ c : C, Y.1 = c • 1 := by
    by_contra hs
    have K : ∀ g ∈ D, Commute Y.1 ((r g).1 ^ 2) := by
      intro g hg
      obtain ⟨c, hc, e⟩ := Z g
      rw [hD g hg] at e
      exact tw_sq e hc
    exact hab (commute_sq_GL_of_commute_sq_val (tw_comm hs (K a ha) (K b hb)))
  obtain ⟨k, hk⟩ := hYs
  intro g
  obtain ⟨c, -, e⟩ := Z g
  have hc := Subgroup.mem_center_iff.mp (tw_center hk) (r g)
  apply tw_center (c := c)
  rw [← Units.val_mul Y, ← hc, Units.val_mul, ← Matrix.smul_mul, Units.mul_left_inj] at e
  rw [Units.val_mul, e, Matrix.smul_mul, Units.mul_inv]

end ProPGrothendieck.FourPuncturedLine
