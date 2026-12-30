import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.InvertibleMatrixContinuity

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ent (A : Mx n 𝕜) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := (norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)

def FirstColumnMatrix₄ (j : ℕ) (p : 𝕜 × (Fin j → 𝕜)) : Mx n 𝕜 := fun a b =>
  if b.val = 0 then (if a.val = 0 then p.1 else if h : a.val - 1 < j then p.2 ⟨a.val - 1, h⟩ else 0) else if a = b then 1 else 0

theorem cj_eq_gm_firstColumnMatrix (j : ℕ) (p : 𝕜 × (Fin j → 𝕜)) : (cj j p.1 p.2 : GL (Fin n) 𝕜) = gm (FirstColumnMatrix₄ j p) := rfl

theorem Ac_cont (j : ℕ) : Continuous (FirstColumnMatrix₄ j : _ → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold FirstColumnMatrix₄
  split_ifs <;> fun_prop

theorem Ac_low (j : ℕ) (p : 𝕜 × (Fin j → 𝕜)) (a b : Fin n) (h : a < b) : FirstColumnMatrix₄ j p a b = 0 := by
  have h' := Fin.lt_def.1 h
  unfold FirstColumnMatrix₄; rw [if_neg (by omega), if_neg h.ne]

theorem Ac_all (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin j → 𝕜)) (hp : p.1 ≠ 0) :
    IsUnit (of (FirstColumnMatrix₄ j p : Mx n 𝕜)) ∧ ∏ i, max ‖(FirstColumnMatrix₄ j p : Mx n 𝕜) i i‖ ‖(FirstColumnMatrix₄ j p : Mx n 𝕜) i i‖⁻¹ = max ‖p.1‖ ‖p.1‖⁻¹ := by
  refine low _ p.1 hp ⟨0, by omega⟩ (Ac_low j p) (by simp [FirstColumnMatrix₄]) fun i hi => ?_
  have : i.val ≠ 0 := fun h => hi (Fin.ext h)
  simp [FirstColumnMatrix₄, this]

theorem Ac_lq (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin j → 𝕜)) (hp : p.1 ≠ 0) : IsLowerTriangularBlockSum (gm (FirstColumnMatrix₄ j p) : GL (Fin n) 𝕜) := by
  have hu := (Ac_all j hn p hp).1
  refine ⟨fun a b h => by rw [gm_val _ hu]; exact Ac_low j p a b h, ⟨n - 1, by omega⟩, fun a => ?_, fun b => ?_, fun a b _ h => ?_⟩
  · rw [gm_val _ hu]; unfold FirstColumnMatrix₄; rw [if_neg (by show n - 1 ≠ 0; omega)]
  · rw [gm_val _ hu]; unfold FirstColumnMatrix₄
    by_cases hb : b.val = 0
    · rw [if_pos hb, if_neg (by show n - 1 ≠ 0; omega), dif_neg (by show ¬ (n - 1 - 1 < j); omega), if_neg]
      intro h; rw [← h] at hb; simp at hb; omega
    · rw [if_neg hb]
  · exfalso; have := Fin.lt_def.1 h; have := a.isLt; simp at *; omega

theorem Ac_norm (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin j → 𝕜)) (hp : p.1 ≠ 0) :
    ‖p‖ ≤ ‖(fun a b => (gm (FirstColumnMatrix₄ j p) : GL (Fin n) 𝕜).val a b : Mx n 𝕜)‖ := by
  have hu := (Ac_all j hn p hp).1
  have e : (fun a b => (gm (FirstColumnMatrix₄ j p) : GL (Fin n) 𝕜).val a b : Mx n 𝕜) = FirstColumnMatrix₄ j p := by
    funext a b; exact gm_val _ hu a b
  rw [e, Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · have := ent (FirstColumnMatrix₄ j p : Mx n 𝕜) ⟨0, by omega⟩ ⟨0, by omega⟩
    simpa [FirstColumnMatrix₄] using this
  · have := ent (FirstColumnMatrix₄ j p : Mx n 𝕜) ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨0, by omega⟩
    simpa [FirstColumnMatrix₄] using this

theorem rot (a : Fin n) : (finRotate n a).val = if a.val + 1 = n then 0 else a.val + 1 := by
  obtain _ | m := n
  · exact a.elim0
  · rw [coe_finRotate]
    by_cases h : a = Fin.last m
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'; apply h; ext; simp only [Fin.val_last]; omega

def Au (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) : Mx n 𝕜 := fun a b =>
  if a.val = 0 then (if b.val = 0 then p.1 else if h : j + 2 ≤ b.val then p.2 ⟨b.val - (j + 2), by have := b.isLt; omega⟩ else 0) else if a = b then 1 else 0

theorem uj_eq_gm_firstRowMatrix (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) : (uj j p.1 p.2 : GL (Fin n) 𝕜) = gm (Au j p) := rfl

def RotatedFirstRowMatrix (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) : Mx n 𝕜 := fun a b => Au j p (finRotate n a) (finRotate n b)

theorem continuous_rotatedFirstRowMatrix (j : ℕ) : Continuous (RotatedFirstRowMatrix j : _ → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold RotatedFirstRowMatrix Au
  split_ifs <;> fun_prop

theorem Av_apply_eq_zero_of_lt (j : ℕ) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (a b : Fin n) (h : a < b) : RotatedFirstRowMatrix j p a b = 0 := by
  have h' := Fin.lt_def.1 h
  have hb := b.isLt
  have h0 : (finRotate n a).val ≠ 0 := by rw [rot, if_neg (by omega)]; omega
  unfold RotatedFirstRowMatrix Au; rw [if_neg h0, if_neg ((finRotate n).injective.ne h.ne)]

theorem isUnit_Av_and_prod_diag_eq (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hp : p.1 ≠ 0) :
    IsUnit (of (RotatedFirstRowMatrix j p : Mx n 𝕜)) ∧ ∏ i, max ‖(RotatedFirstRowMatrix j p : Mx n 𝕜) i i‖ ‖(RotatedFirstRowMatrix j p : Mx n 𝕜) i i‖⁻¹ = max ‖p.1‖ ‖p.1‖⁻¹ := by
  refine low _ p.1 hp ⟨n - 1, by omega⟩ (Av_apply_eq_zero_of_lt j p) ?_ fun i hi => ?_
  · have h0 : (finRotate n ⟨n - 1, by omega⟩).val = 0 := by rw [rot, if_pos (by show n - 1 + 1 = n; omega)]
    unfold RotatedFirstRowMatrix Au; rw [if_pos h0, if_pos h0]
  · have : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
    have h0 : (finRotate n i).val ≠ 0 := by rw [rot, if_neg (by omega)]; omega
    unfold RotatedFirstRowMatrix Au; rw [if_neg h0, if_pos rfl]

theorem lq_gm_Av (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hp : p.1 ≠ 0) : IsLowerTriangularBlockSum (gm (RotatedFirstRowMatrix j p) : GL (Fin n) 𝕜) := by
  have hu := (isUnit_Av_and_prod_diag_eq j hn p hp).1
  have hq : (finRotate n ⟨0, by omega⟩).val = 1 := by rw [rot, if_neg (by show 0 + 1 ≠ n; omega)]
  refine ⟨fun a b h => by rw [gm_val _ hu]; exact Av_apply_eq_zero_of_lt j p a b h, ⟨0, by omega⟩, fun a => ?_, fun b => ?_, fun a b h _ => ?_⟩
  · rw [gm_val _ hu]; unfold RotatedFirstRowMatrix Au
    by_cases ha : a.val + 1 = n
    · have h0 : (finRotate n a).val = 0 := by rw [rot, if_pos ha]
      rw [if_pos h0, if_neg (by omega), dif_neg (by omega), if_neg]
      intro h; rw [h] at ha; simp at ha; omega
    · have h0 : (finRotate n a).val ≠ 0 := by rw [rot, if_neg ha]; omega
      rw [if_neg h0]; simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [gm_val _ hu]; unfold RotatedFirstRowMatrix Au
    rw [if_neg (by omega)]; simp only [EmbeddingLike.apply_eq_iff_eq]
  · exfalso; have := Fin.lt_def.1 h; simp at this

theorem norm_le_norm_gm_Av (j : ℕ) (hn : j + 2 ≤ n) (p : 𝕜 × (Fin (n - 2 - j) → 𝕜)) (hp : p.1 ≠ 0) :
    ‖p‖ ≤ ‖(fun a b => (gm (RotatedFirstRowMatrix j p) : GL (Fin n) 𝕜).val a b : Mx n 𝕜)‖ := by
  have hu := (isUnit_Av_and_prod_diag_eq j hn p hp).1
  have e : (fun a b => (gm (RotatedFirstRowMatrix j p) : GL (Fin n) 𝕜).val a b : Mx n 𝕜) = RotatedFirstRowMatrix j p := by
    funext a b; exact gm_val _ hu a b
  have h0 : (finRotate n ⟨n - 1, by omega⟩).val = 0 := by rw [rot, if_pos (by show n - 1 + 1 = n; omega)]
  rw [e, Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · have := ent (RotatedFirstRowMatrix j p : Mx n 𝕜) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
    unfold RotatedFirstRowMatrix Au at this; rwa [if_pos h0, if_pos h0] at this
  · have hi := i.isLt
    have hc : (finRotate n ⟨i.val + j + 1, by omega⟩).val = i.val + j + 2 := by
      rw [rot, if_neg (by show i.val + j + 1 + 1 ≠ n; omega)]
    have := ent (RotatedFirstRowMatrix j p : Mx n 𝕜) ⟨n - 1, by omega⟩ ⟨i.val + j + 1, by omega⟩
    unfold RotatedFirstRowMatrix Au at this
    rw [if_pos h0, if_neg (by omega), dif_pos (by omega)] at this
    have e2 : (⟨(finRotate n ⟨i.val + j + 1, by omega⟩).val - (j + 2), by omega⟩ : Fin (n - 2 - j)) = i := Fin.ext (by simp only [hc]; omega)
    rwa [e2] at this

end GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth
