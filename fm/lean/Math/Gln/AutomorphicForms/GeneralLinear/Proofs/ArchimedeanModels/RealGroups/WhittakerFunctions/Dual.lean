import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransposeInverseDuality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.SmoothIwasawaBounds

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem continuous_transposeInv₃ : Continuous (transposeInverse₃ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun g : GL (Fin n) 𝕜 => (g⁻¹.val)ᵀ
    exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  · show Continuous fun g : GL (Fin n) 𝕜 => (g.val)ᵀ
    exact Units.continuous_val.matrix_transpose

theorem unitary_longWeylElement : IsUnitaryGL (wl n : GL (Fin n) 𝕜) := by
  unfold IsUnitaryGL
  ext a b
  rw [longElement_mul_apply]
  simp [wl, conjTranspose_apply, one_apply, Fin.revPerm_apply, eq_comm]

theorem UK_transposeInv {o : GL (Fin n) 𝕜} (h : IsUnitaryGL o) : IsUnitaryGL (transposeInverse₃ o) := by
  have h1 : o.inv = o.val.conjTranspose := by
    have := congrArg (o.inv * ·) h
    simpa [← Matrix.mul_assoc, o.inv_val] using this.symm
  unfold IsUnitaryGL
  show o.invᵀ * (o.invᵀ).conjTranspose = 1
  rw [h1]
  have h2 : o.val * o.val.conjTranspose = 1 := h
  simpa [conjTranspose, ← transpose_map] using congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M.map star) h2

def rv (t : Fin n → 𝕜ˣ) : Fin n → 𝕜ˣ := fun i => (t (Fin.rev i))⁻¹

theorem wl_mul_transposeInv_dg_mul_wl (t : Fin n → 𝕜ˣ) : wl n * transposeInverse₃ (dg t) * wl n = dg (rv t) := by
  apply Units.ext
  ext a b
  rw [conj_apply, tinv_apply_eq_inv_transpose]
  show (diagonal fun i => ((t i)⁻¹ : 𝕜ˣ).val) (Fin.rev b) (Fin.rev a) = (diagonal fun i => (rv t i).val) a b
  simp only [diagonal_apply, rv, Fin.rev_inj]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem hgt_rv_eq (t : Fin n → 𝕜ˣ) : hgt (rv t) = hgt t := by
  unfold hgt
  rw [← Equiv.prod_comp Fin.revPerm (fun j => max ‖(t j).val‖ ‖(t j).val‖⁻¹)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [rv, Fin.revPerm_apply, Units.val_inv_eq_inv_val, norm_inv, inv_inv]
  exact max_comm _ _

def fl (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨n - 2 - i.val, by omega⟩ else i

theorem flip_flip_fin (i : Fin n) : fl (fl i) = i := by
  unfold fl
  by_cases h : i.val + 1 < n
  · have h2 : n - 2 - i.val + 1 < n := by omega
    simp only [dif_pos h, dif_pos h2]
    ext; simp only; omega
  · simp [dif_neg h]

theorem rt_rv_eq_rt_fl (t : Fin n → 𝕜ˣ) (i : Fin n) (h : i.val + 1 < n) : rt (rv t) i = rt t (fl i) := by
  have h2 : n - 2 - i.val + 1 < n := by omega
  have e : fl i = ⟨n - 2 - i.val, by omega⟩ := by simp [fl, h]
  rw [e]
  unfold rt
  simp only [dif_pos h, dif_pos h2, rv]
  have e1 : Fin.rev i = ⟨n - 2 - i.val + 1, h2⟩ := by ext; simp [Fin.rev]; omega
  have e2 : Fin.rev (⟨i.val + 1, h⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ := by ext; simp [Fin.rev]; omega
  rw [e1, e2, inv_inv, mul_comm]

theorem prod_root_reverse (t : Fin n → 𝕜ˣ) (N : ℕ) :
    ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt (rv t) i).val‖) ^ N else 1) = ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1) := by
  rw [← Equiv.prod_comp (Function.Involutive.toPerm fl flip_flip_fin) (fun i : Fin n => if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ N else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ef : (Function.Involutive.toPerm fl flip_flip_fin) i = fl i := rfl
  rw [ef]
  by_cases h : i.val + 1 < n
  · have h2 : (fl i).val + 1 < n := by simp [fl, h]; omega
    rw [if_pos h, if_pos h2, rt_rv_eq_rt_fl t i h]
  · have h2 : ¬ (fl i).val + 1 < n := by simp [fl, h]
    rw [if_neg h, if_neg h2]

theorem entryBounded_transposeInv {C : ℝ} {g : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C (transposeInverse₃ g) := fun a b => ⟨(h b a).2, (h b a).1⟩

theorem wt_dual {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) : IsWhittakerTypeWithGauges (-c) fun g => W (wl n * transposeInverse₃ g) := by
  have hm : ReductionTheory.MatApi 𝕜 n := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 n
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  have ins : ∀ a b : GL (Fin n) 𝕜, wl n * (a * b) = (wl n * a * wl n) * (wl n * b) := fun a b => by
    calc wl n * (a * b) = wl n * a * 1 * b := by group
      _ = _ := by rw [← longWeylElement_mul_self (R := 𝕜) (n := n)]; group
  refine ⟨h1.comp (continuous_const.mul continuous_transposeInv₃), fun y g hy => ?_, r, B, M, fun g C hC hg N y t o hy ho => ?_⟩
  · simp only
    rw [invTranspose_mul₁₁, ins, h2 _ _ (uni_conj hm y hy), sup_conj, sup_inv hm y hy]
    congr 2; ring
  · have e : wl n * transposeInverse₃ (y * dg t * o * g) = (wl n * transposeInverse₃ y * wl n) * dg (rv t) * (wl n * transposeInverse₃ o) * transposeInverse₃ g := by
      rw [invTranspose_mul₁₁, invTranspose_mul₁₁, invTranspose_mul₁₁, ← wl_mul_transposeInv_dg_mul_wl, mul_assoc (transposeInverse₃ y * transposeInverse₃ (dg t)), mul_assoc (transposeInverse₃ y), ins, ins]
      group
    have := h3 (transposeInverse₃ g) C hC (entryBounded_transposeInv hg) N _ (rv t) _ (uni_conj hm y hy) (unitary_mul unitary_longWeylElement (UK_transposeInv ho))
    simp only at this ⊢
    rw [e, ← prod_root_reverse, ← hgt_rv_eq]
    exact this

def sg (i : Fin n) : 𝕜ˣ := (-1) ^ i.val

theorem norm_sign_val (i : Fin n) : ‖(sg i : 𝕜ˣ).val‖ = 1 := by simp [sg]

theorem sign_val_mul_self (i : Fin n) : (sg i : 𝕜ˣ).val * (sg i : 𝕜ˣ).val = 1 := by
  simp only [sg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow]; simp

theorem succ_relation (a b : Fin n) (h : a.val + 1 = b.val) : (sg a : 𝕜ˣ).val * (sg b : 𝕜ˣ).val = -1 := by
  have e : (sg b : 𝕜ˣ) = sg a * (-1) := by simp only [sg, ← h, pow_succ]
  rw [e, Units.val_mul, ← mul_assoc, sign_val_mul_self]; simp

theorem dg_mul_mul_dg_apply (s s' : Fin n → 𝕜ˣ) (y : GL (Fin n) 𝕜) (a b : Fin n) : (dg s * y * dg s').val a b = (s a).val * y.val a b * (s' b).val := by
  show ((diagonal fun i => (s i).val) * y.val * diagonal fun i => (s' i).val) a b = _
  rw [mul_diagonal, diagonal_mul]

theorem diagonalUnit_sign_mul_self : (dg sg : GL (Fin n) 𝕜) * dg sg = 1 := by
  apply Units.ext
  show (diagonal fun i => (sg i : 𝕜ˣ).val) * (diagonal fun i => (sg i : 𝕜ˣ).val) = 1
  rw [diagonal_mul_diagonal]
  simp only [sign_val_mul_self, diagonal_one]

theorem unipotent_conj_sign_diagonal {y : GL (Fin n) 𝕜} (hy : Uni y) : Uni (dg sg * y * dg sg) := by
  intro a b hba
  rw [dg_mul_mul_dg_apply, hy a b hba]
  split_ifs with h
  · subst h; rw [mul_one, sign_val_mul_self]
  · simp

theorem superdiagonal_sum_conj_sign_diagonal (y : GL (Fin n) 𝕜) : sup 0 (dg sg * y * dg sg) = -sup 0 y := by
  unfold sup
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [dg_mul_mul_dg_apply, mul_right_comm, succ_relation a b h.2]; ring
  · simp

theorem hgt_sg_mul (t : Fin n → 𝕜ˣ) : hgt (sg * t) = hgt t := by
  unfold hgt
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [norm_sign_val]

theorem norm_root_sign_mul (t : Fin n → 𝕜ˣ) (i : Fin n) : ‖(rt (sg * t) i).val‖ = ‖(rt t i).val‖ := by
  unfold rt
  split_ifs <;> simp [norm_sign_val]

theorem wt_sign {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) : IsWhittakerTypeWithGauges (-c) fun g => W (dg sg * g) := by
  have hm : ReductionTheory.MatApi 𝕜 n := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 n
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  have ins : ∀ a b : GL (Fin n) 𝕜, dg sg * (a * b) = (dg sg * a * dg sg) * (dg sg * b) := fun a b => by
    calc dg sg * (a * b) = dg sg * a * 1 * b := by group
      _ = _ := by rw [← diagonalUnit_sign_mul_self (𝕜 := 𝕜) (n := n)]; group
  refine ⟨h1.comp (continuous_const.mul continuous_id), fun y g hy => ?_, r, B, M, fun g C hC hg N y t o hy ho => ?_⟩
  · simp only
    rw [ins, h2 _ _ (unipotent_conj_sign_diagonal hy), superdiagonal_sum_conj_sign_diagonal]
    congr 2; ring
  · have e : dg sg * (y * dg t * o * g) = (dg sg * y * dg sg) * dg (sg * t) * o * g := by
      rw [hm.dg.1, mul_assoc (y * dg t), mul_assoc y, ins]
      group
    have := h3 g C hC hg N _ (sg * t) o (unipotent_conj_sign_diagonal hy) ho
    simp only [norm_root_sign_mul, hgt_sg_mul] at this
    simp only
    rw [e]
    exact this

end GeneralLinearForms.Proofs₂.TransposeInverseDuality
