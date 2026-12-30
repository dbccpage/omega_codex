import Mathlib
open Matrix
open scoped Matrix
noncomputable section
namespace TotallyRealModularity.StableLatticeIwasawa
variable {l : ℕ} [Fact l.Prime]

abbrev PadicIntGL2Inclusion (l : ℕ) [Fact l.Prime] : GL (Fin 2) ℤ_[l] →* GL (Fin 2) ℚ_[l] :=
  GeneralLinearGroup.map PadicInt.Coe.ringHom

theorem ZQ_val_apply (Y : GL (Fin 2) ℤ_[l]) (i j : Fin 2) : (PadicIntGL2Inclusion l Y).val i j = (Y.val i j : ℚ_[l]) := rfl

theorem padicInt_coe_injective₂ : Function.Injective (fun x : ℤ_[l] => (x : ℚ_[l])) := Subtype.val_injective

theorem injective_ZQ : Function.Injective (PadicIntGL2Inclusion l) := fun a b h => Units.ext (by
  ext i j
  have h' : (PadicIntGL2Inclusion l a).val = (PadicIntGL2Inclusion l b).val := by rw [h]
  exact padicInt_coe_injective₂ (congrFun (congrFun h' i) j))

theorem ex_lift (Y : GL (Fin 2) ℚ_[l]) (h : ∀ i j, ‖Y.val i j‖ ≤ 1) (h' : ∀ i j, ‖(Y⁻¹).val i j‖ ≤ 1) :
    ∃ Z : GL (Fin 2) ℤ_[l], PadicIntGL2Inclusion l Z = Y := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[l] := of fun i j => ⟨_, h i j⟩
  let B : Matrix (Fin 2) (Fin 2) ℤ_[l] := of fun i j => ⟨_, h' i j⟩
  have hA : A.map PadicInt.Coe.ringHom = Y.val := rfl
  have hB : B.map PadicInt.Coe.ringHom = (Y⁻¹).val := rfl
  have inj : Function.Injective (fun m : Matrix (Fin 2) (Fin 2) ℤ_[l] => m.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective padicInt_coe_injective₂
  have e : A * B = 1 := inj (by
    show (A * B).map PadicInt.Coe.ringHom = (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]).map PadicInt.Coe.ringHom
    rw [Matrix.map_mul, hA, hB, ← Units.val_mul, mul_inv_cancel]
    simp)
  exact ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext rfl⟩

theorem lat_ex {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] (ρ : Γ →* GL (Fin 2) ℚ_[l])
    (hc : Continuous ρ) : ∃ (R : Γ →* GL (Fin 2) ℤ_[l]) (A : GL (Fin 2) ℚ_[l]),
      (∀ g, PadicIntGL2Inclusion l (R g) = A⁻¹ * ρ g * A) ∧ Continuous fun g => (R g).val := by
  let M : (Fin 2 → Γ × Fin 2) → Matrix (Fin 2) (Fin 2) ℚ_[l] := fun x => of fun i j => (ρ (x j).1).val i (x j).2
  have hc' : Continuous fun g : Γ => (ρ g).val := Units.continuous_val.comp hc
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => by
    have : Continuous fun y : Γ × Fin 2 => (ρ y.1).val i y.2 :=
      continuous_prod_of_discrete_right.2 fun b => (continuous_apply b).comp ((continuous_apply i).comp hc')
    exact this.comp (continuous_apply j)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨fun j => (1, j), trivial⟩ hM.matrix_det.norm.continuousOn
  have h0 : (M x).det ≠ 0 := fun e => by
    have := hx (Set.mem_univ fun j => (1, j))
    have e1 : M (fun j => (1, j)) = 1 := by ext i j; simp [M]
    simp only [Set.mem_ofPred_eq, e, e1, det_one, norm_one, norm_zero] at this
    exact absurd this (by norm_num)
  have key : ∀ g i c, ‖((M x)⁻¹ * (ρ g).val) i c‖ ≤ 1 := fun g i c => by
    have e := congrFun (det_smul_inv_mulVec_eq_cramer (M x) (fun a => (ρ g).val a c) h0.isUnit) i
    have e2 : M (Function.update x i (g, c)) = (M x).updateCol i fun a => (ρ g).val a c := by
      ext a b; by_cases h : b = i
      · subst h; simp [M]
      · simp [M, h]
    have := hx (Set.mem_univ (Function.update x i (g, c)))
    simp only [Set.mem_ofPred_eq, e2] at this
    rw [← cramer_apply, ← e, Pi.smul_apply, norm_smul] at this
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 h0)).1 this
  let X : GL (Fin 2) ℚ_[l] := GeneralLinearGroup.mkOfDetNeZero _ h0
  have key2 : ∀ g i j, ‖(X⁻¹ * ρ g * X).val i j‖ ≤ 1 := fun g i j => by
    have := key (g * (x j).1) i (x j).2
    rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, mul_apply] at this
    rw [Units.val_mul, Units.val_mul, mul_apply, coe_units_inv]
    exact this
  have ex : ∀ g, ∃ Y : GL (Fin 2) ℤ_[l], PadicIntGL2Inclusion l Y = X⁻¹ * ρ g * X := fun g =>
    ex_lift _ (key2 g) (fun i j => by
      have : (X⁻¹ * ρ g * X)⁻¹ = X⁻¹ * ρ g⁻¹ * X := by rw [map_inv]; group
      rw [this]; exact key2 _ i j)
  choose R hR using ex
  refine ⟨MonoidHom.mk' R fun a b => injective_ZQ ?_, X, fun g => ?_, ?_⟩
  · rw [map_mul, hR, hR, hR, map_mul]; group
  · exact hR g
  · refine continuous_matrix fun i j => ?_
    have c1 : Continuous fun g => (X⁻¹.val * (ρ g).val * X.val) i j :=
      (((continuous_const.matrix_mul hc').matrix_mul continuous_const).matrix_elem i j)
    have iso : Isometry (fun x : ℤ_[l] => (x : ℚ_[l])) := Isometry.of_dist_eq fun x y => rfl
    refine iso.isEmbedding.isInducing.continuous_iff.2 ?_
    refine c1.congr fun g => ?_
    have hv : (PadicIntGL2Inclusion l (R g)).val = (X⁻¹ * ρ g * X).val := by rw [hR]
    exact (congrFun (congrFun hv i) j).symm

theorem iwasawa_decomposition_gl2_padic (Z : GL (Fin 2) ℚ_[l]) : ∃ (Y : GL (Fin 2) ℤ_[l]) (b : GL (Fin 2) ℚ_[l]), b.val 1 0 = 0 ∧ Z = b * PadicIntGL2Inclusion l Y := by
  suffices h : ∃ Y : GL (Fin 2) ℤ_[l], (Z * (PadicIntGL2Inclusion l Y)⁻¹).val 1 0 = 0 from
    h.imp fun Y hY => ⟨_, hY, by group⟩
  set c := Z.val 1 0 with hc
  set d := Z.val 1 1 with hd
  have hn : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hh
    push Not at hh
    have := Z.det_ne_zero
    rw [Matrix.det_fin_two, ← hc, ← hd, hh.1, hh.2] at this
    simp at this
  by_cases hcd : ‖c‖ ≤ ‖d‖
  · have d0 : d ≠ 0 := fun e => by
      rcases hn with h | h
      · rw [e, norm_zero] at hcd
        exact h (norm_le_zero_iff.1 hcd)
      · exact h e
    have hs : ‖c / d‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hcd (norm_nonneg _)
    let s : ℤ_[l] := ⟨c / d, hs⟩
    let Y : GL (Fin 2) ℤ_[l] := ⟨!![1, 0; s, 1], !![1, 0; -s, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    refine ⟨Y, ?_⟩
    rw [← map_inv]
    show (Z.val * (PadicIntGL2Inclusion l Y⁻¹).val) 1 0 = 0
    have e0 : (PadicIntGL2Inclusion l Y⁻¹).val 0 0 = 1 := by
      show ((!![1, 0; -s, 1] : Matrix (Fin 2) (Fin 2) ℤ_[l]) 0 0 : ℚ_[l]) = 1
      simp
    have e1 : (PadicIntGL2Inclusion l Y⁻¹).val 1 0 = -(c / d) := by
      show ((!![1, 0; -s, 1] : Matrix (Fin 2) (Fin 2) ℤ_[l]) 1 0 : ℚ_[l]) = _
      simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one]
      exact PadicInt.coe_neg _
    rw [mul_apply, Fin.sum_univ_two, e0, e1, ← hc, ← hd]
    field_simp
    ring
  · have c0 : c ≠ 0 := fun e => by
      rw [e, norm_zero] at hcd
      exact hcd (norm_nonneg _)
    have hs : ‖d / c‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ (not_le.1 hcd).le (norm_nonneg _)
    let s : ℤ_[l] := ⟨d / c, hs⟩
    let Y : GL (Fin 2) ℤ_[l] := ⟨!![0, 1; 1, s], !![-s, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    refine ⟨Y, ?_⟩
    rw [← map_inv]
    show (Z.val * (PadicIntGL2Inclusion l Y⁻¹).val) 1 0 = 0
    have e0 : (PadicIntGL2Inclusion l Y⁻¹).val 0 0 = -(d / c) := by
      show ((!![-s, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[l]) 0 0 : ℚ_[l]) = _
      simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one]
      exact PadicInt.coe_neg _
    have e1 : (PadicIntGL2Inclusion l Y⁻¹).val 1 0 = 1 := by
      show ((!![-s, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[l]) 1 0 : ℚ_[l]) = 1
      simp
    rw [mul_apply, Fin.sum_univ_two, e0, e1, ← hc, ← hd]
    field_simp
    ring

theorem tri_inv' {K : Type} [Field K] {D : GL (Fin 2) K} (h : D.val 1 0 = 0) :
    (D⁻¹).val 1 0 = 0 ∧ (D⁻¹).val 1 1 = (D.val 1 1)⁻¹ := by
  have m : D.val * (D⁻¹).val = 1 := by simp
  have a := congrFun (congrFun m 1) 0
  have b := congrFun (congrFun m 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply] at a b
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at a b
  have d0 : D.val 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one b
  exact ⟨(mul_eq_zero.1 a).resolve_left d0, eq_inv_of_mul_eq_one_right b⟩

theorem tri_conj {K : Type} [Field K] {b T : GL (Fin 2) K} (hb : b.val 1 0 = 0) (hT : T.val 1 0 = 0) :
    (b⁻¹ * T * b).val 1 0 = 0 ∧ (b⁻¹ * T * b).val 1 1 = T.val 1 1 := by
  obtain ⟨i0, i1⟩ := tri_inv' hb
  have b0 : b.val 1 1 ≠ 0 := fun e => by
    have := b.det_ne_zero
    rw [Matrix.det_fin_two, hb, e] at this
    simp at this
  simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, i0, i1, hb, hT]
  field_simp
  simp

theorem ord_lat (A X : GL (Fin 2) ℚ_[l]) : ∃ Y : GL (Fin 2) ℤ_[l], ∀ L : GL (Fin 2) ℤ_[l],
    (X * (A * PadicIntGL2Inclusion l L * A⁻¹) * X⁻¹).val 1 0 = 0 → (Y * L * Y⁻¹).val 1 0 = 0 ∧
      (((Y * L * Y⁻¹).val 1 1 : ℤ_[l]) : ℚ_[l]) = (X * (A * PadicIntGL2Inclusion l L * A⁻¹) * X⁻¹).val 1 1 := by
  obtain ⟨Y, b, hb, e⟩ := iwasawa_decomposition_gl2_padic (X * A)
  refine ⟨Y, fun L h => ?_⟩
  have k : PadicIntGL2Inclusion l (Y * L * Y⁻¹) = b⁻¹ * (X * (A * PadicIntGL2Inclusion l L * A⁻¹) * X⁻¹) * b := by
    have e' : PadicIntGL2Inclusion l Y = b⁻¹ * (X * A) := by rw [e]; group
    rw [map_mul, map_mul, map_inv, e']
    group
  obtain ⟨t0, t1⟩ := tri_conj hb h
  rw [← k] at t0 t1
  refine ⟨padicInt_coe_injective₂ (show (((Y * L * Y⁻¹).val 1 0 : ℤ_[l]) : ℚ_[l]) = ((0 : ℤ_[l]) : ℚ_[l]) from ?_), t1⟩
  rw [PadicInt.coe_zero]
  exact t0
end TotallyRealModularity.StableLatticeIwasawa
