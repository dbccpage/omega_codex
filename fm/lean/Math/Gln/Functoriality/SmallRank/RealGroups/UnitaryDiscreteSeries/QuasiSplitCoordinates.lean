import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.InductionStep
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
section
open MeasureTheory Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (π : ι ≃ Fin m)
def ps (i : ι) : ℕ := π i
def sg (i : ι) : ι := π.symm (π i).rev
theorem ps_lt (i) : ps π i < m := (π i).2
theorem ps_inj {i j} : ps π i = ps π j ↔ i = j := ⟨fun h => π.injective (Fin.ext h), fun h => h ▸ rfl⟩
theorem position_opposite_add_position (i) : ps π (sg π i) + ps π i + 1 = m := by
  have := (π i).2
  simp only [ps, sg, Equiv.apply_symm_apply, Fin.val_rev]; omega
theorem ps_ex {a} (h : a < m) : ∃ i, ps π i = a := ⟨π.symm ⟨a, h⟩, by simp [ps]⟩
theorem opposite_opposite_index (i) : sg π (sg π i) = i := by simp [sg]
theorem opposite_index_inj {i j} : sg π i = sg π j ↔ i = j := ⟨fun h => by rw [← opposite_opposite_index π i, h, opposite_opposite_index], fun h => h ▸ rfl⟩
def QuasiSplitFormMatrix : Matrix ι ι ℂ := of fun i j => if j = sg π i then 1 else 0
theorem JS_mul_apply {κ : Type} (M : Matrix ι κ ℂ) (i j) : (QuasiSplitFormMatrix π * M) i j = M (sg π i) j := by simp [QuasiSplitFormMatrix, mul_apply]
theorem eq_opposite_index_comm {i j} : j = sg π i ↔ i = sg π j := ⟨fun h => by rw [h, opposite_opposite_index], fun h => by rw [h, opposite_opposite_index]⟩
theorem mul_quasiSplitFormMatrix_apply {κ : Type} (M : Matrix κ ι ℂ) (i j) : (M * QuasiSplitFormMatrix π) i j = M i (sg π j) := by
  simp [QuasiSplitFormMatrix, mul_apply, eq_opposite_index_comm π (j := j)]
theorem one_apply_opposite_index (i j) : (1 : Matrix ι ι ℂ) (sg π i) (sg π j) = (1 : Matrix ι ι ℂ) i j := by simp [one_apply, opposite_index_inj]
theorem hJS : IsHermitianInvolution (QuasiSplitFormMatrix π) :=
  ⟨Matrix.ext fun i j => by simp [QuasiSplitFormMatrix, apply_ite, eq_opposite_index_comm π (j := i)], Matrix.ext fun i j => by
    rw [JS_mul_apply]; simp [QuasiSplitFormMatrix, opposite_opposite_index, one_apply, eq_comm]⟩
def wt (i : ι) : ℤ := -(ps π i : ℤ)
theorem rad_iff {M : Matrix ι ι ℂ} : Rad (wt π) M ↔ ∀ i j, ps π j ≤ ps π i → M i j = (1 : Matrix ι ι ℂ) i j := by
  simp [Rad, wt]
theorem st_one (i j : ι) : star ((1 : Matrix ι ι ℂ) j i) = (1 : Matrix ι ι ℂ) i j := by
  rw [← conjTranspose_apply, conjTranspose_one]
theorem form_conjTranspose_form_apply (M : Matrix ι ι ℂ) (i j) : (QuasiSplitFormMatrix π * Mᴴ * QuasiSplitFormMatrix π) i j = star (M (sg π j) (sg π i)) := by
  rw [mul_quasiSplitFormMatrix_apply, JS_mul_apply, conjTranspose_apply]
def QuasiSplitUnipotent (S : Matrix ι ι ℂ) : Subgroup (UC S) := (unipotentRadicalGL (wt π) ℂ).subgroupOf _
theorem mem_quasiSplitUnipotent {S : Matrix ι ι ℂ} {g : UC S} : g ∈ QuasiSplitUnipotent π S ↔ Rad (wt π) (mat g) := mem_unipotentRadicalGL
def UpperHalfDiagonalIdempotent : Matrix ι ι ℂ := diagonal fun i => if m < 2 * ps π i + 2 then 1 else 0
theorem EL_mul_apply (M : Matrix ι ι ℂ) (i j) : (UpperHalfDiagonalIdempotent π * M) i j = if m < 2 * ps π i + 2 then M i j else 0 := by
  simp [UpperHalfDiagonalIdempotent, diagonal_mul]
theorem rowProjection_mul_eq_iff {M M' : Matrix ι ι ℂ} : UpperHalfDiagonalIdempotent π * M = UpperHalfDiagonalIdempotent π * M' ↔ ∀ i j, m < 2 * ps π i + 2 → M i j = M' i j :=
  ⟨fun h i j l => by simpa [EL_mul_apply, l] using congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => by
    rw [EL_mul_apply, EL_mul_apply]; split_ifs with l; exacts [h i j l, rfl]⟩
def RowFixingSubgroup : Subgroup (UC (QuasiSplitFormMatrix π)) where
  carrier := {g | UpperHalfDiagonalIdempotent π * mat g = UpperHalfDiagonalIdempotent π * 1}
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by
    have ha : UpperHalfDiagonalIdempotent π * mat a = UpperHalfDiagonalIdempotent π * 1 := ha
    show UpperHalfDiagonalIdempotent π * (mat a * mat b) = _
    rw [← Matrix.mul_assoc, ha, Matrix.mul_one]; exact hb.trans (Matrix.mul_one _)
  inv_mem' := fun {a} ha => by
    have ha : UpperHalfDiagonalIdempotent π * mat a = UpperHalfDiagonalIdempotent π * 1 := ha
    show UpperHalfDiagonalIdempotent π * mat a⁻¹ = _
    rw [← mat_mul_inv a, ← Matrix.mul_assoc, ha, Matrix.mul_one]
theorem mem_rowFixingSubgroup {g} : g ∈ RowFixingSubgroup π ↔ UpperHalfDiagonalIdempotent π * mat g = UpperHalfDiagonalIdempotent π * 1 := .rfl
theorem rowFixingSubgroup_le_quasiSplitUnipotent : RowFixingSubgroup π ≤ QuasiSplitUnipotent π _ := fun g hg => (mem_quasiSplitUnipotent π).2 <| (rad_iff π).2 fun i j l => by
  by_cases h : m < 2 * ps π i + 2
  · exact (rowProjection_mul_eq_iff π).1 hg i j h
  · have := position_opposite_add_position π j
    have e := (rowProjection_mul_eq_iff π).1 ((RowFixingSubgroup π).inv_mem hg) (sg π j) (sg π i) (by omega)
    rw [mat_inv (hJS π), form_conjTranspose_form_apply, opposite_opposite_index, opposite_opposite_index, one_apply_opposite_index] at e
    rw [← star_star (mat g i j), e, st_one]
theorem cl_ent {S : Matrix ι ι ℂ} (R : ι → ι → Prop) :
    IsClosed {g : UC S | ∀ i j, R i j → mat g i j = (1 : Matrix ι ι ℂ) i j} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_unitary_mat.matrix_elem i j) continuous_const
theorem isClosed_quasiSplitUnipotent : IsClosed (QuasiSplitUnipotent π (QuasiSplitFormMatrix π) : Set (UC (QuasiSplitFormMatrix π))) := by
  convert cl_ent (S := QuasiSplitFormMatrix π) fun i j => ps π j ≤ ps π i using 1
  ext g; exact (mem_quasiSplitUnipotent π).trans (rad_iff π)
theorem isClosed_US : IsClosed (RowFixingSubgroup π : Set (UC (QuasiSplitFormMatrix π))) := by
  convert cl_ent (S := QuasiSplitFormMatrix π) fun i _ => m < 2 * ps π i + 2 using 1
  ext g; exact rowProjection_mul_eq_iff π
theorem EL_mul_mul_EL_of_Rad {M : Matrix ι ι ℂ} (h : Rad (wt π) M) : UpperHalfDiagonalIdempotent π * M * UpperHalfDiagonalIdempotent π = UpperHalfDiagonalIdempotent π * M := Matrix.ext fun i j => by
  rw [UpperHalfDiagonalIdempotent, mul_diagonal, ← UpperHalfDiagonalIdempotent, EL_mul_apply]
  split_ifs with a b <;> simp
  rw [(rad_iff π).1 h i j (by omega), one_apply_ne]; rintro rfl; exact b a
theorem mem_US_iff_conj_mem : ∀ n ∈ QuasiSplitUnipotent π _, ∀ x, x ∈ RowFixingSubgroup π ↔ n * x * n⁻¹ ∈ RowFixingSubgroup π := by
  have k : ∀ n ∈ QuasiSplitUnipotent π _, ∀ x ∈ RowFixingSubgroup π, n * x * n⁻¹ ∈ RowFixingSubgroup π := fun n hn x hx => by
    rw [mem_rowFixingSubgroup, mat_mul, mat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← EL_mul_mul_EL_of_Rad π ((mem_quasiSplitUnipotent π).1 hn),
      Matrix.mul_assoc _ _ (mat x), (mem_rowFixingSubgroup π).1 hx, Matrix.mul_one, EL_mul_mul_EL_of_Rad π ((mem_quasiSplitUnipotent π).1 hn), Matrix.mul_assoc,
      mat_mul_inv, Matrix.mul_one]
  exact fun n hn x => ⟨k n hn x, fun h => by simpa [mul_assoc] using k _ (inv_mem hn) _ h⟩
theorem contract : ∀ n ∈ QuasiSplitUnipotent π (QuasiSplitFormMatrix π), ∀ V ∈ 𝓝 (1 : UC (QuasiSplitFormMatrix π)), ∃ t : UC (QuasiSplitFormMatrix π),
    (∀ x i j, mat x i j = (1 : Matrix ι ι ℂ) i j ↔ mat (t * x * t⁻¹) i j = (1 : Matrix ι ι ℂ) i j) ∧ t * n * t⁻¹ ∈ V := by
  intro n hn V hV
  let d : ℝ → ι → ℂ := fun s i => (Real.exp (s * ((ps π i : ℝ) - ps π (sg π i))) : ℝ)
  have hd : ∀ s, diagonal (d s) * QuasiSplitFormMatrix π * (diagonal (d s))ᴴ = QuasiSplitFormMatrix π := fun s => Matrix.ext fun i j => by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, QuasiSplitFormMatrix, of_apply]
    split_ifs with h
    · simp only [h, d, Pi.star_apply, opposite_opposite_index, RCLike.star_def, Complex.conj_ofReal, mul_one]
      rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf; simp
    · simp
  let t := fun s => mkU (hJS π) _ (hd s)
  have e : ∀ s x i j, mat (t s * x * (t s)⁻¹) i j = (Real.exp (-(s * (2 * ((ps π j : ℝ) - ps π i)))) : ℝ) * mat x i j :=
    fun s x i j => by
      have : mat (t s)⁻¹ = diagonal fun i => d s (sg π i) := Matrix.ext fun i j => by
        rw [mat_inv (hJS π), form_conjTranspose_form_apply, mat_mkU]
        by_cases h : i = j <;> simp [diagonal_apply, h, opposite_index_inj, d, eq_comm, -Complex.ofReal_exp]
      have a : (ps π (sg π i) : ℝ) + ps π i + 1 = m := by exact_mod_cast position_opposite_add_position π i
      have b : (ps π (sg π j) : ℝ) + ps π j + 1 = m := by exact_mod_cast position_opposite_add_position π j
      rw [mat_mul, mat_mul, this, mat_mkU, mul_diagonal, diagonal_mul, mul_right_comm]
      simp only [d, opposite_opposite_index]
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 3
      linear_combination (-s) * a + s * b
  have : Tendsto (fun s => t s * n * (t s)⁻¹) atTop (𝓝 1) := by
    rw [(mat_emb (hJS π)).isInducing.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Function.comp, e, mat_one]
    rcases lt_trichotomy (ps π i) (ps π j) with h | h | h
    · rw [one_apply_ne (fun q => by simp [q] at h), ← zero_mul (mat n i j), ← Complex.ofReal_zero]
      have : (0 : ℝ) < 2 * ((ps π j : ℝ) - ps π i) := by
        have : (ps π i : ℝ) < ps π j := by exact_mod_cast h
        linarith
      exact ((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const this))).mul_const _
    · simp [h, (rad_iff π).1 ((mem_quasiSplitUnipotent π).1 hn) i j h.ge]
    · simp [(rad_iff π).1 ((mem_quasiSplitUnipotent π).1 hn) i j h.le, one_apply_ne (show i ≠ j from fun q => by simp [q] at h)]
  obtain ⟨s, hs⟩ := (this.eventually hV).exists
  refine ⟨t s, fun x i j => ?_, hs⟩
  rw [e]
  by_cases h : i = j
  · simp [h]
  · simp [one_apply_ne h]
theorem exists_normalizer_conj_mem_nhds_one : ∀ n ∈ QuasiSplitUnipotent π (QuasiSplitFormMatrix π), ∀ V ∈ 𝓝 (1 : UC (QuasiSplitFormMatrix π)), ∃ t, (∀ x, x ∈ RowFixingSubgroup π ↔ t * x * t⁻¹ ∈ RowFixingSubgroup π) ∧
    t * n * t⁻¹ ∈ V := fun n hn V hV =>
  let ⟨t, a, b⟩ := contract π n hn V hV
  ⟨t, fun x => by simp only [mem_rowFixingSubgroup, rowProjection_mul_eq_iff, ← a], b⟩
theorem N_unimod (ν : Measure (QuasiSplitUnipotent π (QuasiSplitFormMatrix π))) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  WhittakerFunctionals.right_of_contract (isClosed_quasiSplitUnipotent π) (fun n hn V hV => let ⟨t, a, b⟩ := contract π n hn V hV
    ⟨t, fun x => by simp only [mem_quasiSplitUnipotent, rad_iff, ← a], b⟩) ν
def sd (M : Matrix ι ι ℂ) (a : ℕ) : ℂ := ∑ i, ∑ j, if ps π i = a ∧ ps π j = a + 1 then M i j else 0
theorem sd_eq (M : Matrix ι ι ℂ) {a i j} (hi : ps π i = a) (hj : ps π j = a + 1) : sd π M a = M i j := by
  rw [sd, Finset.sum_eq_single i, Finset.sum_eq_single j, if_pos ⟨hi, hj⟩]
  · exact fun l _ h => if_neg fun q => h ((ps_inj π).1 (by omega))
  · simp
  · exact fun l _ h => Finset.sum_eq_zero fun _ _ => if_neg fun q => h ((ps_inj π).1 (by omega))
  · simp
theorem sd_mul {M M' : Matrix ι ι ℂ} (h : Rad (wt π) M) (h' : Rad (wt π) M') (a) :
    sd π (M * M') a = sd π M a + sd π M' a := by
  simp only [sd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with q
  · rw [mul_apply, Fintype.sum_eq_add i j (fun e => by rw [e] at q; omega), (rad_iff π).1 h i i le_rfl,
      (rad_iff π).1 h' j j le_rfl, one_apply_eq, one_apply_eq, one_mul, mul_one, add_comm]
    rintro l ⟨a, b⟩
    have a' := mt (ps_inj π).1 a
    have b' := mt (ps_inj π).1 b
    by_cases c : ps π l ≤ ps π i
    · rw [(rad_iff π).1 h i l c, one_apply_ne (Ne.symm a), zero_mul]
    · rw [(rad_iff π).1 h' l j (by omega), one_apply_ne b, mul_zero]
  · simp
def lin (c : ℕ → ℂ) (M : Matrix ι ι ℂ) : ℂ := ∑ a ∈ Finset.range m, if 2 * a + 2 ≤ m then c a * sd π M a else 0
def chi {S : Matrix ι ι ℂ} (c : ℕ → ℂ) (g : UC S) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (lin π c (mat g)).re)
theorem isUnitaryCharacter_chi (c : ℕ → ℂ) : IsCh (QuasiSplitUnipotent π (QuasiSplitFormMatrix π)) (chi π c) := by
  refine ⟨isClosed_quasiSplitUnipotent π, ?_, fun n => ?_, fun n hn n' hn' => ?_, fun ν _ => N_unimod π ν⟩
  · refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_))))
    split_ifs
    · refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
      split_ifs; exacts [continuous_unitary_mat.matrix_elem i j, continuous_const]
    · exact continuous_const
  · rw [chi, Complex.norm_exp]; simp
  · rw [chi, chi, chi, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Complex.add_re, lin, lin, lin,
      ← Finset.sum_add_distrib]
    congr 5; funext a
    rw [mat_mul, sd_mul π ((mem_quasiSplitUnipotent π).1 hn) ((mem_quasiSplitUnipotent π).1 hn')]
    split_ifs <;> ring
theorem sd_rel {n : UC (QuasiSplitFormMatrix π)} (hn : n ∈ QuasiSplitUnipotent π _) {a b} (h : a + b + 2 = m) : sd π (mat n) a = -star (sd π (mat n) b) := by
  obtain ⟨i, hi⟩ := ps_ex π (a := a) (by omega)
  obtain ⟨j, hj⟩ := ps_ex π (a := a + 1) (by omega)
  have e := sd_mul π ((mem_quasiSplitUnipotent π).1 (inv_mem hn)) ((mem_quasiSplitUnipotent π).1 hn) a
  have := position_opposite_add_position π i
  have := position_opposite_add_position π j
  rw [mat_inv_mul, sd_eq π 1 hi hj, sd_eq π (mat n⁻¹) hi hj, mat_inv (hJS π), form_conjTranspose_form_apply, one_apply_ne (fun q => by rw [q] at hi; omega),
    ← sd_eq π (mat n) (a := b) (i := sg π j) (j := sg π i) (by omega) (by omega)] at e
  linear_combination -e
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (π : ι ≃ Fin m)
section
variable {X : Type} {B : X → ℝ}
def PolynomiallyBoundedBy (B : X → ℝ) (f : X → Matrix ι ι ℂ) : Prop := ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, n1 (f x) ≤ C * (1 + B x) ^ d
theorem PolynomiallyBoundedBy.const (M : Matrix ι ι ℂ) : PolynomiallyBoundedBy B fun _ => M := ⟨n1 M, 0, n1_nonneg _, by simp⟩
theorem PolynomiallyBoundedBy.mul (hB : ∀ x, 0 ≤ B x) {f g : X → Matrix ι ι ℂ} (a : PolynomiallyBoundedBy B f) (b : PolynomiallyBoundedBy B g) : PolynomiallyBoundedBy B fun x => f x * g x := by
  obtain ⟨C, d, c, a⟩ := a; obtain ⟨C', d', c', b⟩ := b
  refine ⟨C * C', d + d', by positivity, fun x => (n1_mul _ _).trans ?_⟩
  have := hB x
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (a x) (b x) (n1_nonneg _) (by positivity)
theorem PolynomiallyBoundedBy.add (hB : ∀ x, 0 ≤ B x) {f g : X → Matrix ι ι ℂ} (a : PolynomiallyBoundedBy B f) (b : PolynomiallyBoundedBy B g) : PolynomiallyBoundedBy B fun x => f x + g x := by
  obtain ⟨C, d, c, a⟩ := a; obtain ⟨C', d', c', b⟩ := b
  refine ⟨C + C', d + d', by positivity, fun x => (n1_add _ _).trans ?_⟩
  have := hB x
  rw [add_mul]
  refine add_le_add ((a x).trans ?_) ((b x).trans ?_) <;> gcongr <;> first | linarith | omega
theorem PolynomiallyBoundedBy.ct {f : X → Matrix ι ι ℂ} (a : PolynomiallyBoundedBy B f) : PolynomiallyBoundedBy B fun x => (f x)ᴴ := by simpa only [PolynomiallyBoundedBy, n1_conjTranspose] using a
theorem PolynomiallyBoundedBy.adj (hB : ∀ x, 0 ≤ B x) {f : X → Matrix ι ι ℂ} (a : PolynomiallyBoundedBy B f) : PolynomiallyBoundedBy B fun x => adjugate (f x) := by
  obtain ⟨C, d, c, a⟩ := a
  refine ⟨(Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι).factorial * (1 + C) ^ Fintype.card ι), d * Fintype.card ι,
    by positivity, fun x => ?_⟩
  have := hB x
  have o : 1 ≤ (1 + B x) ^ d := one_le_pow₀ (by linarith)
  rw [mul_assoc]
  refine n1_le fun i j => ?_
  show ‖adjugate (f x) i j‖ ≤ _
  rw [adjugate_apply, mul_assoc, pow_mul, ← mul_pow, ← nsmul_eq_mul]
  refine det_le (abv := NormedField.toAbsoluteValue ℂ) fun k l => ?_
  show ‖(_ : ℂ)‖ ≤ _
  have := (le_n1 (f x) k l).trans (a x)
  rw [updateRow_apply]
  split_ifs
  · by_cases e : l = i <;> simp [Pi.single_apply, e] <;> nlinarith
  · nlinarith
end
theorem radical_quasiSplit_adjoint {M : Matrix ι ι ℂ} (h : Rad (wt π) M) : Rad (wt π) (QuasiSplitFormMatrix π * Mᴴ * QuasiSplitFormMatrix π) := (rad_iff π).2 fun i j l => by
  have := position_opposite_add_position π i
  have := position_opposite_add_position π j
  rw [form_conjTranspose_form_apply, (rad_iff π).1 h _ _ (by omega), one_apply_opposite_index, st_one]
theorem sec : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ M : Matrix ι ι ℂ, Rad (wt π) M → ∃ n ∈ QuasiSplitUnipotent π (QuasiSplitFormMatrix π),
    UpperHalfDiagonalIdempotent π * mat n = UpperHalfDiagonalIdempotent π * M ∧ nrm n ≤ C * (1 + n1 (UpperHalfDiagonalIdempotent π * M)) ^ d := by
  let S := QuasiSplitFormMatrix π
  let E := UpperHalfDiagonalIdempotent π
  let L := fun M : Matrix ι ι ℂ => (1 - E) + E * M
  let n0 := fun M => S * (adjugate (L M))ᴴ * S * L M
  let Δ := fun M => n0 M * S * (n0 M)ᴴ + -S
  let n := fun M => (1 + Δ M * S * ((-1 / 2 : ℂ) • 1)) * n0 M
  have hB : ∀ M : Matrix ι ι ℂ, 0 ≤ n1 (E * M) := fun _ => n1_nonneg _
  have pL : PolynomiallyBoundedBy (fun M => n1 (E * M)) L := (PolynomiallyBoundedBy.const _).add hB ⟨1, 1, zero_le_one, fun x => by simp⟩
  have p0 : PolynomiallyBoundedBy (fun M => n1 (E * M)) n0 := (((PolynomiallyBoundedBy.const _).mul hB (pL.adj hB).ct).mul hB (.const _)).mul hB pL
  obtain ⟨C, d, c, pn⟩ : PolynomiallyBoundedBy (fun M => n1 (E * M)) n := ((PolynomiallyBoundedBy.const _).add hB ((((((p0.mul hB (.const _)).mul hB p0.ct).add
    hB (.const _)).mul hB (.const _))).mul hB (.const _))).mul hB p0
  refine ⟨1 + C, d, by positivity, fun M hM => ?_⟩
  have SS : S * S = 1 := (hJS π).2
  have SH : Sᴴ = S := (hJS π).1
  have EH : Eᴴ = E := by ext i j; by_cases e : i = j <;> simp [E, UpperHalfDiagonalIdempotent, diagonal_apply, e, Ne.symm, apply_ite]
  have EE : E * E = E := by simp only [E, UpperHalfDiagonalIdempotent, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have Le : ∀ i j, L M i j = if m < 2 * ps π i + 2 then M i j else (1 : Matrix ι ι ℂ) i j := fun i j => by
    simp only [L, Matrix.add_apply, Matrix.sub_apply, E, EL_mul_apply]
    by_cases e : i = j
    · subst e; split_ifs with a <;> simp [UpperHalfDiagonalIdempotent, a]
    · split_ifs with a <;> simp [UpperHalfDiagonalIdempotent, e]
  have rL : Rad (wt π) (L M) := (rad_iff π).2 fun i j l => by
    rw [Le]; split_ifs; exacts [(rad_iff π).1 hM i j l, rfl]
  have EL' : E * L M = E * M := by simp [L, Matrix.mul_add, Matrix.mul_sub, EE, ← Matrix.mul_assoc]
  have a1 : adjugate (L M) * L M = 1 := by rw [adjugate_mul, rL.det, one_smul]
  have a2 : L M * adjugate (L M) = 1 := mul_eq_one_comm.1 a1
  have s1 : E * (S * (L M)ᴴ * S) = E * 1 := (rowProjection_mul_eq_iff π).2 fun i j l => by
    have := position_opposite_add_position π i
    have := position_opposite_add_position π j
    rw [form_conjTranspose_form_apply, Le, one_apply_opposite_index]
    split_ifs
    · rw [(rad_iff π).1 hM _ _ (by omega), one_apply_opposite_index, st_one]
    · exact st_one _ _
  have cS : ∀ X : Matrix ι ι ℂ, S * (S * X) = X := fun X => by rw [← Matrix.mul_assoc, SS, Matrix.one_mul]
  have s2 : E * (S * (adjugate (L M))ᴴ * S) = E := by
    conv_lhs => rw [← Matrix.mul_one E, ← s1]
    simp only [Matrix.mul_assoc, cS]
    rw [← Matrix.mul_assoc (L M)ᴴ, ← conjTranspose_mul, a1]; simp [SS]
  have e0 : E * n0 M = E * L M := by rw [← Matrix.mul_assoc, s2]
  have eD : E * Δ M = 0 := by
    have : E * L M * (S * (L M)ᴴ * S) = E * L M := by
      rw [← EL_mul_mul_EL_of_Rad π rL, Matrix.mul_assoc, s1, Matrix.mul_one]
    simp only [Δ, Matrix.mul_add, ← Matrix.mul_assoc, e0]
    simp only [n0, conjTranspose_mul, SH, conjTranspose_conjTranspose]
    calc _ = E * L M * (S * (L M)ᴴ * S) * adjugate (L M) * S + E * -S := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [this, Matrix.mul_assoc E, a2]; simp
  have DH : (Δ M)ᴴ = Δ M := by simp [Δ, SH, Matrix.mul_assoc]
  have d1 : ∀ i j, m < 2 * ps π i + 2 → Δ M i j = 0 := fun i j l => by
    simpa [E, EL_mul_apply, l] using congrFun (congrFun eD i) j
  have d2 : ∀ i j, m < 2 * ps π j + 2 → Δ M i j = 0 := fun i j l => by
    rw [← DH, conjTranspose_apply, d1 j i l, star_zero]
  have DSD : Δ M * S * Δ M = 0 := Matrix.ext fun i j => Finset.sum_eq_zero fun k _ => by
    have := position_opposite_add_position π k
    show (Δ M * S) i k * Δ M k j = 0
    rw [mul_quasiSplitFormMatrix_apply]
    by_cases l : m < 2 * ps π k + 2
    · rw [d1 k j l, mul_zero]
    · rw [d2 _ _ (by omega), zero_mul]
  have mem : n M * S * (n M)ᴴ = S := by
    have : n0 M * S * (n0 M)ᴴ = Δ M + S := by simp [Δ]
    have h2 : Δ M * (S * Δ M) = 0 := by rw [← Matrix.mul_assoc, DSD]
    have h3 : ∀ X : Matrix ι ι ℂ, Δ M * (S * (Δ M * X)) = 0 := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, DSD, Matrix.zero_mul]
    calc _ = (1 + Δ M * S * ((-1 / 2 : ℂ) • 1)) * (n0 M * S * (n0 M)ᴴ) * (1 + Δ M * S * ((-1 / 2 : ℂ) • 1))ᴴ := by
          simp only [n, conjTranspose_mul (_ + _), Matrix.mul_assoc]
      _ = S := by
        rw [this]
        generalize Δ M = D at *
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, SH, DH, cS, SS, h2, h3]; module
  refine ⟨mkU (hJS π) _ mem, (mem_quasiSplitUnipotent π).2 (Rad.mul ((rad_iff π).2 fun i j l => ?_)
    ((radical_quasiSplit_adjoint π (rL.inv a1)).mul rL)), ?_, ?_⟩
  · have := position_opposite_add_position π j
    have : Δ M i (sg π j) = 0 := by
      by_cases q : m < 2 * ps π i + 2
      exacts [d1 _ _ q, d2 _ _ (by omega)]
    simp [S, mul_quasiSplitFormMatrix_apply, this]
  · show E * (_ * _) = _
    rw [← Matrix.mul_assoc, Matrix.mul_add, ← Matrix.mul_assoc E (_ * _), ← Matrix.mul_assoc E (Δ M), eD]; simp [e0, EL', E]
  · have := pn M
    have : 1 ≤ (1 + n1 (E * M)) ^ d := one_le_pow₀ (by linarith [hB M])
    rw [nrm_eq, mat_mkU]; nlinarith
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {m : ℕ} (π : ι ≃ Fin m)
  (π' : ι' ≃ Fin (m + 1))
abbrev In (x : ι × ι') : Prop := 2 * ps π' x.2 < m ∨ (2 * ps π' x.2 = m ∧ 2 * ps π x.1 + 1 < m)
abbrev LowerHalfPairs := {x : ι × ι' // In π π' x}
def ph : LowerHalfPairs π π' ⊕ LowerHalfPairs π π' → ι × ι' := Sum.elim (fun x => x.1) fun x => (sg π x.1.1, sg π' x.1.2)
theorem ph_bijective : Function.Bijective (ph π π') := by
  constructor
  · have k : ∀ x y : LowerHalfPairs π π', x.1 ≠ (sg π y.1.1, sg π' y.1.2) := fun x y e => by
      have a := x.2
      have b := y.2
      have := position_opposite_add_position π y.1.1
      have := position_opposite_add_position π' y.1.2
      rw [e] at a; simp only [In] at a b; omega
    rintro (x | x) (y | y) e
    · exact congrArg _ (Subtype.ext e)
    · exact (k _ _ e).elim
    · exact (k _ _ e.symm).elim
    · simp only [ph, Sum.elim_inr, Prod.mk.injEq, opposite_index_inj] at e
      exact congrArg _ (Subtype.ext (Prod.ext e.1 e.2))
  · intro x
    by_cases h : In π π' x
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · have := position_opposite_add_position π x.1
      have := position_opposite_add_position π' x.2
      exact ⟨.inr ⟨(sg π x.1, sg π' x.2), by simp only [In] at h ⊢; omega⟩, by simp [ph, opposite_opposite_index]⟩
def sQ : LowerHalfPairs π π' ⊕ LowerHalfPairs π π' → ℂ := Sum.elim 1 fun _ => -Complex.I
def TensorPolarisationMatrix : Matrix (LowerHalfPairs π π' ⊕ LowerHalfPairs π π') (ι × ι') ℂ := of fun I y => if y = ph π π' I then sQ π π' I else 0
theorem QQ_mul_mul_conjTranspose_apply (G : Matrix (ι × ι') (ι × ι') ℂ) (I J) :
    (TensorPolarisationMatrix π π' * G * (TensorPolarisationMatrix π π')ᴴ) I J = sQ π π' I * G (ph π π' I) (ph π π' J) * star (sQ π π' J) := by
  simp [TensorPolarisationMatrix, mul_apply, apply_ite star]
theorem q1 : TensorPolarisationMatrix π π' * (TensorPolarisationMatrix π π')ᴴ = 1 := Matrix.ext fun I J => by
  have := QQ_mul_mul_conjTranspose_apply π π' 1 I J
  rw [Matrix.mul_one] at this
  rw [this]
  by_cases e : I = J
  · subst e; rcases I with I | I <;> simp [sQ]
  · rw [one_apply_ne e, one_apply_ne (mt (fun h => (ph_bijective π π').1 h) e)]; simp
theorem q2 : (TensorPolarisationMatrix π π')ᴴ * TensorPolarisationMatrix π π' = 1 := (mul_eq_one_comm_of_equiv (Equiv.ofBijective _ (ph_bijective π π'))).1 (q1 π π')
theorem qT : TensorPolarisationMatrix π π' * (QuasiSplitFormMatrix π ⊗ₖ QuasiSplitFormMatrix π') * (TensorPolarisationMatrix π π')ᴴ = SplitHermitianForm₃ _ := Matrix.ext fun I J => by
  rw [QQ_mul_mul_conjTranspose_apply]
  have : (QuasiSplitFormMatrix π ⊗ₖ QuasiSplitFormMatrix π') (ph π π' I) (ph π π' J) = (1 : Matrix _ _ ℂ) I.swap J := by
    have : ph π π' I.swap = (sg π (ph π π' I).1, sg π' (ph π π' I).2) := by rcases I with I | I <;> simp [ph, opposite_opposite_index]
    simp only [one_apply, ← (ph_bijective π π').1.eq_iff, this, kroneckerMap_apply, QuasiSplitFormMatrix, of_apply, Prod.ext_iff,
      eq_comm (a := sg _ _)]
    split_ifs <;> simp_all
  rw [this]
  rcases I with I | I <;> rcases J with J | J <;> simp [SplitHermitianForm₃, sQ, one_apply] <;> split_ifs <;> simp
def emb : UC (QuasiSplitFormMatrix π) × UC (QuasiSplitFormMatrix π') →* UC (SplitHermitianForm₃ (LowerHalfPairs π π')) :=
  MonoidHom.mk' (fun p => mkU hSJ (TensorPolarisationMatrix π π' * (mat p.1 ⊗ₖ mat p.2) * (TensorPolarisationMatrix π π')ᴴ) (by
    have c : ∀ X : Matrix (ι × ι') (LowerHalfPairs π π' ⊕ LowerHalfPairs π π') ℂ, (TensorPolarisationMatrix π π')ᴴ * (TensorPolarisationMatrix π π' * X) = X := fun X => by
      rw [← Matrix.mul_assoc, q2, Matrix.one_mul]
    have e : (mat p.1 ⊗ₖ mat p.2) * (QuasiSplitFormMatrix π ⊗ₖ QuasiSplitFormMatrix π') * (mat p.1 ⊗ₖ mat p.2)ᴴ = QuasiSplitFormMatrix π ⊗ₖ QuasiSplitFormMatrix π' := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, mat_mem, mat_mem]
    generalize mat p.1 ⊗ₖ mat p.2 = G at e
    rw [← qT]
    conv_rhs => rw [← e]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, c])) fun p q => mat_inj (by
    have c : ∀ X : Matrix (ι × ι') (LowerHalfPairs π π' ⊕ LowerHalfPairs π π') ℂ, (TensorPolarisationMatrix π π')ᴴ * (TensorPolarisationMatrix π π' * X) = X := fun X => by
      rw [← Matrix.mul_assoc, q2, Matrix.one_mul]
    simp only [mat_mul, mat_mkU, Prod.fst_mul, Prod.snd_mul, mul_kronecker_mul, Matrix.mul_assoc, c])
theorem emb_mat (p) : mat (emb π π' p) = TensorPolarisationMatrix π π' * (mat p.1 ⊗ₖ mat p.2) * (TensorPolarisationMatrix π π')ᴴ := rfl
theorem emb_ent (g h I J) : mat (emb π π' (g, h)) I J = sQ π π' I * (mat g (ph π π' I).1 (ph π π' J).1 *
    mat h (ph π π' I).2 (ph π π' J).2) * star (sQ π π' J) := QQ_mul_mul_conjTranspose_apply π π' _ I J
theorem emb_cont : Continuous (emb π π') := (mat_emb hSJ).isInducing.continuous_iff.2 (continuous_matrix fun I J => by
  have a := (continuous_unitary_mat (S := QuasiSplitFormMatrix π)).matrix_elem (ph π π' I).1 (ph π π' J).1
  have b := (continuous_unitary_mat (S := QuasiSplitFormMatrix π')).matrix_elem (ph π π' I).2 (ph π π' J).2
  exact (((continuous_const.mul ((a.comp continuous_fst).mul (b.comp continuous_snd))).mul continuous_const)).congr
    fun p => (emb_ent π π' p.1 p.2 I J).symm)
theorem emb_nrm (g) : nrm (emb π π' (g, 1)) ≤ (1 + (Fintype.card (LowerHalfPairs π π' ⊕ LowerHalfPairs π π') : ℝ) ^ 2) * nrm g := by
  have := n1_le (M := mat (emb π π' (g, 1))) (c := n1 (mat g)) fun I J => by
    have s : ∀ I, ‖sQ π π' I‖ = 1 := by rintro (I | I) <;> simp [sQ]
    rw [emb_ent, norm_mul, norm_mul, norm_star, s, s, one_mul, mul_one, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (le_n1 _ _ _)
    rw [mat_one, one_apply]; split_ifs <;> simp
  have := n1_nonneg (mat g)
  simp only [nrm_eq]; nlinarith [sq_nonneg (Fintype.card (LowerHalfPairs π π' ⊕ LowerHalfPairs π π') : ℝ)]
abbrev isStrictlyLowerPair (x : LowerHalfPairs π π') : Prop := 2 * ps π' x.1.2 < m
theorem emb_z (g) : LowerLeftColumnsVanish (isStrictlyLowerPair π π') (emb π π' (g, 1)) := fun j i h => by
  have := j.2
  have := position_opposite_add_position π' j.1.2
  have e : sg π' j.1.2 ≠ i.1.2 := fun e => by rw [e] at this; simp only [In, isStrictlyLowerPair] at *; omega
  simp [emb_ent, ph, one_apply_ne e]
theorem quasiSplitUnipotent_apply_of_lt {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (π : ι ≃ Fin m) {S : Matrix ι ι ℂ} {n : UC S}
    (h : n ∈ QuasiSplitUnipotent π S) {i j} (l : ps π j < ps π i) : mat n i j = 0 := by
  rw [(rad_iff π).1 ((mem_quasiSplitUnipotent π).1 h) i j l.le, one_apply_ne (fun e => by simp [e] at l)]
theorem quasiSplitUnipotent_apply_of_eq {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (π : ι ≃ Fin m) {S : Matrix ι ι ℂ} {n : UC S}
    (h : n ∈ QuasiSplitUnipotent π S) {i j} (l : ps π j = ps π i) : mat n i j = 1 := by
  rw [(rad_iff π).1 ((mem_quasiSplitUnipotent π).1 h) i j l.le, (ps_inj π).1 l, one_apply_eq]
theorem emb_N {n h} (hn : n ∈ QuasiSplitUnipotent π _) (hh : h ∈ QuasiSplitUnipotent π' _) :
    (mat (emb π π' (n, h))).toBlocks₂₁ = 0 ∧ (mat (emb π π' (n, h))).toBlocks₁₁.det = 1 := by
  refine ⟨Matrix.ext fun j i => ?_, Rad.det (wt := fun x => wt π x.1.1 + wt π' x.1.2) fun x y l => ?_⟩
  · have a := j.2
    have b := i.2
    have := position_opposite_add_position π j.1.1
    have := position_opposite_add_position π' j.1.2
    simp only [In] at a b
    simp only [toBlocks₂₁, of_apply, emb_ent, ph, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
    by_cases q : ps π' i.1.2 < ps π' (sg π' j.1.2)
    · simp [quasiSplitUnipotent_apply_of_lt π' hh q]
    · simp [quasiSplitUnipotent_apply_of_lt π hn (show ps π i.1.1 < ps π (sg π j.1.1) by omega)]
  · simp only [toBlocks₁₁, of_apply, emb_ent, ph, Sum.elim_inl, sQ, Pi.one_apply, star_one, one_mul, mul_one]
    simp only [wt] at l
    by_cases e : x = y
    · subst e; rw [quasiSplitUnipotent_apply_of_eq π hn rfl, quasiSplitUnipotent_apply_of_eq π' hh rfl]; simp
    · have : ¬(ps π x.1.1 = ps π y.1.1 ∧ ps π' x.1.2 = ps π' y.1.2) := fun q =>
        e (Subtype.ext (Prod.ext ((ps_inj π).1 q.1) ((ps_inj π').1 q.2)))
      rw [one_apply_ne e]
      by_cases q : ps π y.1.1 < ps π x.1.1
      · simp [quasiSplitUnipotent_apply_of_lt π hn q]
      · simp [quasiSplitUnipotent_apply_of_lt π' hh (show ps π' y.1.2 < ps π' x.1.2 by omega)]
def pi' (i : ι) : ι' := π'.symm (π i).rev.castSucc
theorem ps_pi (i) : ps π' (pi' π π' i) + ps π i + 1 = m := by
  have := (π i).2
  simp only [ps, pi', Equiv.apply_symm_apply, Fin.val_castSucc, Fin.val_rev]; omega
theorem pi_inj {i j} : pi' π π' i = pi' π π' j ↔ i = j := ⟨fun h => (ps_inj π).1 (by
  have := ps_pi π π' i; have := ps_pi π π' j; rw [h] at *; omega), fun h => h ▸ rfl⟩
variable (t t' : ℂ)
def ww (i : ι) : ℂ := if m < 2 * ps π i + 2 then t else if m = 2 * ps π i + 2 then t' else 0
def vv (x : LowerHalfPairs π π') : ℂ := if x.1.2 = pi' π π' x.1.1 then ww π t t' x.1.1 else 0
theorem sum_tensorVector_eq_sum_weight (F : ℂ → ι × ι' → ℂ) (h0 : ∀ y, F 0 y = 0) :
    ∑ x, F (vv π π' t t' x) x.1 = ∑ i, F (ww π t t' i) (i, pi' π π' i) := by
  rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _
    (fun y : ι × ι' => if y.2 = pi' π π' y.1 then F (ww π t t' y.1) y else 0) (fun y hy => ?_) fun x => ?_,
    Fintype.sum_prod_type]
  · simp
  · split_ifs with e
    · have := ps_pi π π' y.1
      have h : ¬In π π' y := fun h => hy ⟨⟨y, h⟩, rfl⟩
      rw [← e] at this; simp only [In] at h
      rw [ww, if_neg (by omega), if_neg (by omega), h0]
    · rfl
  · unfold vv; split_ifs <;> simp [h0]
theorem tensorVector_vecMul_emb (g h) (y : LowerHalfPairs π π') : (vv π π' t t' ᵥ* (mat (emb π π' (g, h))).toBlocks₁₁) y =
    ∑ i, ww π t t' i * (mat g i y.1.1 * mat h (pi' π π' i) y.1.2) := by
  rw [← sum_tensorVector_eq_sum_weight π π' t t' (fun c x => c * (mat g x.1 y.1.1 * mat h x.2 y.1.2)) (by simp)]
  simp [vecMul, dotProduct, toBlocks₁₁, emb_ent, sQ, ph]
theorem exists_coordinate_eq_mul_entry (i j) (l : m < 2 * ps π i + 2) : ∃ y, ∀ g, pz (isStrictlyLowerPair π π') (emb π π' (g, 1)) (vv π π' t t') y = t * mat g i j := by
  have := ps_pi π π' i
  refine ⟨⟨(j, pi' π π' i), .inl (by dsimp only; omega)⟩, fun g => ?_⟩
  rw [pz, if_pos (by dsimp only [isStrictlyLowerPair]; omega), tensorVector_vecMul_emb]
  simp [one_apply, pi_inj, ww, l]
variable {t}
theorem emb_fib (ht : t ≠ 0) (g g') (h : pz (isStrictlyLowerPair π π') (emb π π' (g, 1)) (vv π π' t t') =
    pz (isStrictlyLowerPair π π') (emb π π' (g', 1)) (vv π π' t t')) : g' * g⁻¹ ∈ RowFixingSubgroup π := by
  have : UpperHalfDiagonalIdempotent π * mat g' = UpperHalfDiagonalIdempotent π * mat g := (rowProjection_mul_eq_iff π).2 fun i j l => by
    obtain ⟨y, e⟩ := exists_coordinate_eq_mul_entry π π' t t' i j l
    exact mul_left_cancel₀ ht (by rw [← e, ← e, h])
  rw [mem_rowFixingSubgroup, mat_mul, ← Matrix.mul_assoc, this, Matrix.mul_assoc, mat_mul_inv]
theorem emb_grow : ∃ d : ℕ, ∀ t t' : ℂ, t ≠ 0 → ∃ C : ℝ, ∀ n ∈ QuasiSplitUnipotent π _, ∃ u ∈ RowFixingSubgroup π,
    nrm (u * n) ≤ C * (1 + ‖pz (isStrictlyLowerPair π π') (emb π π' (n, 1)) (vv π π' t t')‖) ^ d := by
  obtain ⟨C, d, c, h⟩ := sec π
  refine ⟨d, fun t t' ht => ⟨C * (1 + (Fintype.card ι : ℝ) ^ 2 * ‖t‖⁻¹) ^ d, fun n hn => ?_⟩⟩
  obtain ⟨n0, -, a, b⟩ := h _ ((mem_quasiSplitUnipotent π).1 hn)
  refine ⟨n0 * n⁻¹, by rw [mem_rowFixingSubgroup, mat_mul, ← Matrix.mul_assoc, a, Matrix.mul_assoc, mat_mul_inv], ?_⟩
  set P := ‖pz (isStrictlyLowerPair π π') (emb π π' (n, 1)) (vv π π' t t')‖
  have P0 : 0 ≤ P := norm_nonneg _
  have := n1_le (M := UpperHalfDiagonalIdempotent π * mat n) (c := ‖t‖⁻¹ * P) fun i j => by
    rw [EL_mul_apply]
    split_ifs with l
    · obtain ⟨y, e⟩ := exists_coordinate_eq_mul_entry π π' t t' i j l
      rw [le_inv_mul_iff₀ (norm_pos_iff.2 ht), ← norm_mul, ← e]; exact norm_le_pi_norm _ _
    · rw [norm_zero]; positivity
  rw [inv_mul_cancel_right, mul_assoc, ← mul_pow]
  refine b.trans ?_
  have := n1_nonneg (UpperHalfDiagonalIdempotent π * mat n)
  have : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * ‖t‖⁻¹ := by positivity
  gcongr; nlinarith
theorem emb_fix {n h} (hn : n ∈ QuasiSplitUnipotent π _) (hh : h ∈ QuasiSplitUnipotent π' _)
    (hM : ∀ i j, m < 2 * ps π i + 2 → mat n i j = mat h⁻¹ (pi' π π' j) (pi' π π' i)) :
    Fix (vv π π' t t') (emb π π' (n, h)) (Complex.exp (-Real.pi * ∑ l, ∑ i, ww π t t' i * star (ww π t t' l) *
      (mat n i (sg π l) * mat h (pi' π π' i) (sg π' (pi' π π' l))))) := by
  have fx : vv π π' t t' ᵥ* (mat (emb π π' (n, h))).toBlocks₁₁ = vv π π' t t' := funext fun ⟨⟨j, β⟩, y⟩ => by
    rw [tensorVector_vecMul_emb, vv]
    have pj := ps_pi π π' j
    simp only [In] at y ⊢
    rcases y with y | y
    · have e := congrFun (congrFun (mat_inv_mul h) (pi' π π' j)) β
      rw [mul_apply, ← Fintype.sum_of_injective (pi' π π') (fun _ _ => (pi_inj π π').1)
        (fun i => mat h⁻¹ (pi' π π' j) (pi' π π' i) * mat h (pi' π π' i) β) _ (fun α hα => by
          by_cases q : ps π' β < ps π' α
          · rw [quasiSplitUnipotent_apply_of_lt π' hh q, mul_zero]
          · obtain ⟨i, hi⟩ := ps_ex π (a := m - 1 - ps π' α) (by omega)
            have := ps_pi π π' i
            exact (hα ⟨i, (ps_inj π').1 (by omega)⟩).elim) fun _ => rfl] at e
      calc _ = t * (1 : Matrix ι' ι' ℂ) (pi' π π' j) β := by
            rw [← e, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := ps_pi π π' i
            by_cases q : ps π' β < ps π' (pi' π π' i)
            · simp [quasiSplitUnipotent_apply_of_lt π' hh q]
            · rw [hM i j (by omega), ww, if_pos (by omega)]
        _ = _ := by
            by_cases q : β = pi' π π' j
            · rw [if_pos q, ww, if_pos (by rw [q] at y; omega), q, one_apply_eq, mul_one]
            · rw [if_neg q, one_apply_ne (Ne.symm q), mul_zero]
    · rw [Finset.sum_eq_single j, quasiSplitUnipotent_apply_of_eq π hn rfl, one_mul]
      · split_ifs with q
        · rw [quasiSplitUnipotent_apply_of_eq π' hh (by rw [q]), mul_one]
        · have := mt (ps_inj π').1 q
          rw [quasiSplitUnipotent_apply_of_lt π' hh (by omega), mul_zero]
      · intro i _ e
        have := mt (ps_inj π).1 e
        have := ps_pi π π' i
        by_cases q : ps π j < ps π i
        · simp [quasiSplitUnipotent_apply_of_lt π hn q]
        · simp [quasiSplitUnipotent_apply_of_lt π' hh (show ps π' β < ps π' (pi' π π' i) by omega)]
      · simp
  refine ⟨(emb_N π π' hn hh).1, fx, ?_⟩
  rw [(emb_N π π' hn hh).2, star_one, one_mul, gam, ← vecMul_vecMul, ← dotProduct_mulVec, ← star_vecMul, fx,
    ← sum_tensorVector_eq_sum_weight π π' t t' (fun c y => ∑ i, ww π t t' i * star c * (mat n i (sg π y.1) * mat h (pi' π π' i) (sg π' y.2))) (by simp),
    dotProduct, Finset.mul_sum, Finset.mul_sum]
  congr 2; funext y
  rw [← sum_tensorVector_eq_sum_weight π π' t t' (fun c x => c * star (vv π π' t t' y) * (mat n x.1 (sg π y.1.1) * mat h x.2 (sg π' y.1.2)))
    (by simp), vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1; funext x
  simp only [toBlocks₁₂, of_apply, emb_ent, sQ, ph, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.star_apply, star_neg,
    RCLike.star_def, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring
end UnitaryWhittaker.DualPairNonvanishing
end
end
