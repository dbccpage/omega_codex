import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymplecticTransfer
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i c : ℕ}
abbrev PI (n i : ℕ) := {a : Fin n // a.val < i}
abbrev SecondBlockIndex₂ (n i : ℕ) := {a : Fin n // i ≤ a.val}
def eB (n i : ℕ) : PI n i ⊕ SecondBlockIndex₂ n i ≃ Fin n :=
  ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight fun a : Fin n => (not_lt (a := a.val) (b := i)).symm)).trans
    (Equiv.sumCompl fun a : Fin n => a.val < i)
abbrev Mx (x : LocalCorrespondence.LF) (n : ℕ) := Matrix (Fin n) (Fin n) x.K
def bA (i : ℕ) (M : Mx x n) : Matrix (PI n i) (PI n i) x.K := fun a b => M a.1 b.1
def bB (i : ℕ) (M : Mx x n) : Matrix (PI n i) (SecondBlockIndex₂ n i) x.K := fun a b => M a.1 b.1
def bC (i : ℕ) (M : Mx x n) : Matrix (SecondBlockIndex₂ n i) (PI n i) x.K := fun a b => M a.1 b.1
def bD (i : ℕ) (M : Mx x n) : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K := fun a b => M a.1 b.1
theorem secondBlockDet_eq_det_block (g : GL (Fin n) x.K) : secondBlockDet i g = (bD i g.val).det := rfl
theorem submatrix_eq_fromBlocks (M : Mx x n) : M.submatrix (eB n i) (eB n i) = fromBlocks (bA i M) (bB i M) (bC i M) (bD i M) := by
  refine Matrix.ext fun a b => ?_
  rcases a with a | a <;> rcases b with b | b <;> rfl
theorem mul_blocks (M N : Mx x n) :
    bA i (M * N) = bA i M * bA i N + bB i M * bC i N ∧ bB i (M * N) = bA i M * bB i N + bB i M * bD i N ∧
    bC i (M * N) = bC i M * bA i N + bD i M * bC i N ∧ bD i (M * N) = bC i M * bB i N + bD i M * bD i N := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Matrix.ext fun a b => ?_ <;>
    exact ((eB n i).sum_comp fun k => M a.1 k * N k b.1).symm.trans (Fintype.sum_sum_type _)
theorem one_blocks : bA i (1 : Mx x n) = 1 ∧ bB i (1 : Mx x n) = 0 ∧ bC i (1 : Mx x n) = 0 ∧ bD i (1 : Mx x n) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Matrix.ext fun a b => ?_
  · simp [bA, Matrix.one_apply, Subtype.ext_iff]
  · have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [bB, this]
  · have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [bC, this]
  · simp [bD, Matrix.one_apply, Subtype.ext_iff]
theorem ext_fourBlocks {M N : Mx x n} (h1 : bA i M = bA i N) (h2 : bB i M = bB i N) (h3 : bC i M = bC i N) (h4 : bD i M = bD i N) :
    M = N := by
  refine Matrix.ext fun a b => ?_
  rcases lt_or_ge a.val i with ha | ha <;> rcases lt_or_ge b.val i with hb | hb
  · exact congrFun (congrFun h1 ⟨a, ha⟩) ⟨b, hb⟩
  · exact congrFun (congrFun h2 ⟨a, ha⟩) ⟨b, hb⟩
  · exact congrFun (congrFun h3 ⟨a, ha⟩) ⟨b, hb⟩
  · exact congrFun (congrFun h4 ⟨a, ha⟩) ⟨b, hb⟩
def matrixOfFourBlocks (A : Matrix (PI n i) (PI n i) x.K) (B : Matrix (PI n i) (SecondBlockIndex₂ n i) x.K) (C : Matrix (SecondBlockIndex₂ n i) (PI n i) x.K)
    (D : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K) : Mx x n := (fromBlocks A B C D).submatrix (eB n i).symm (eB n i).symm
theorem blocks_matrixOfFourBlocks (A : Matrix (PI n i) (PI n i) x.K) (B : Matrix (PI n i) (SecondBlockIndex₂ n i) x.K)
    (C : Matrix (SecondBlockIndex₂ n i) (PI n i) x.K) (D : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K) :
    bA i (matrixOfFourBlocks A B C D) = A ∧ bB i (matrixOfFourBlocks A B C D) = B ∧ bC i (matrixOfFourBlocks A B C D) = C ∧ bD i (matrixOfFourBlocks A B C D) = D := by
  have h : fromBlocks (bA i (matrixOfFourBlocks A B C D)) (bB i (matrixOfFourBlocks A B C D)) (bC i (matrixOfFourBlocks A B C D)) (bD i (matrixOfFourBlocks A B C D)) =
      fromBlocks A B C D := by
    rw [← submatrix_eq_fromBlocks, matrixOfFourBlocks, Matrix.submatrix_submatrix]; simp
  exact Matrix.fromBlocks_inj.1 h
theorem det_matrixOfFourBlocks_zero (A : Matrix (PI n i) (PI n i) x.K) (B : Matrix (PI n i) (SecondBlockIndex₂ n i) x.K)
    (D : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K) : (matrixOfFourBlocks A B 0 D).det = A.det * D.det := by
  rw [matrixOfFourBlocks, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

abbrev ep (x : LocalCorrespondence.LF) (c : ℕ) : ℝ := (qv x.v)⁻¹ ^ c
theorem uniformizerPowNorm_pos (c : ℕ) : 0 < ep x c := pow_pos (inv_residueCard_pos₂ _) c
theorem ep_level_le_one (c : ℕ) : ep x c ≤ 1 := pow_le_one₀ (inv_residueCard_pos₂ _).le (inv_residueCard_lt_one₂ _).le
theorem norm_pi {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (qv x.v)⁻¹ := by
  rw [norm_of_val x.v h, _root_.zpow_neg_one]
theorem val_le {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (a : x.K) (c : ℕ) :
    Valued.v a ≤ Valued.v ((ϖ : x.K) ^ c) ↔ ‖a‖ ≤ ep x c := by
  rw [← Valued.toNormedField.norm_le_iff, norm_pow, norm_pi h]
theorem val_one (a : x.K) : Valued.v a ≤ 1 ↔ ‖a‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).symm
theorem im_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] {g : Matrix ι κ x.K} {h : Matrix κ μ x.K} (hg : IsIntegralMatrix₃ x.v g)
    (hh : IsIntegralMatrix₃ x.v h) : IsIntegralMatrix₃ x.v (g * h) := fun a b => by
  simpa using norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one hg hh a b

section det
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι x.K}
theorem det_le (h : IsIntegralMatrix₃ x.v M) : ‖M.det‖ ≤ 1 := by
  rw [det_apply']
  refine norm_sum_le_of_le_local _ _ zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
theorem det_cong (h : Cong x.v c M) : ‖M.det - 1‖ ≤ ep x c := by
  rw [det_apply', ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm ι)), add_sub_assoc]
  refine norm_add_le_of_le_local (norm_sum_le_of_le_local _ _ (uniformizerPowNorm_pos c).le fun σ hσ => ?_) ?_
  · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! hh; exact (Finset.mem_erase.1 hσ).1 (Equiv.ext hh)
    rw [norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← mul_assoc, mul_comm ‖_‖, mul_assoc]
    have h1 : ‖M (σ a) a‖ ≤ ep x c := by simpa [Matrix.sub_apply, ha] using h (σ a) a
    refine (mul_le_mul h1 (mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => h.integralMatrix_of_congruent _ _)) ?_ (uniformizerPowNorm_pos c).le).trans_eq (mul_one _)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    · positivity
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id]
    refine (Finset.prod_induction (fun a => M a a) (fun t : x.K => ‖t‖ ≤ 1 ∧ ‖t - 1‖ ≤ ep x c)
      (fun s t hs ht => ⟨?_, ?_⟩) ⟨by simp, by simpa using (uniformizerPowNorm_pos c).le⟩
      fun a _ => ⟨h.integralMatrix_of_congruent a a, by simpa using h a a⟩).2
    · rw [norm_mul]; exact mul_le_one₀ hs.1 (norm_nonneg _) ht.1
    · rw [show s * t - 1 = (s - 1) * t + (t - 1) by ring]
      refine norm_add_le_of_le_local ?_ ht.2
      rw [norm_mul]
      exact (mul_le_mul hs.2 ht.1 (norm_nonneg _) (uniformizerPowNorm_pos c).le).trans_eq (mul_one _)
theorem inv_int (h : IsIntegralMatrix₃ x.v M) (hd : ‖M.det‖ = 1) : IsIntegralMatrix₃ x.v M⁻¹ ∧ IsUnit M.det := by
  have h0 : M.det ≠ 0 := fun e => by simp [e] at hd
  let u : GL ι x.K := GeneralLinearGroup.mkOfDetNeZero M h0
  have hu : u ∈ IntegralGLSubgroup x.v ι := mem_integralGL_iff_norm_det.2 ⟨h, hd⟩
  refine ⟨?_, isUnit_iff_ne_zero.2 h0⟩
  have := (mem_integralGLSubgroup.1 hu).2
  rwa [Matrix.coe_units_inv] at this
end det

def ParahoricCongruenceSet (x : LocalCorrespondence.LF) (n i c : ℕ) : Set (GL (Fin n) x.K) :=
  {g | g ∈ IntegralGLSubgroup x.v (Fin n) ∧ ∀ a b, ‖bC i g.val a b‖ ≤ ep x c}
variable {g h : GL (Fin n) x.K}
theorem blk_int {M : Mx x n} (hM : IsIntegralMatrix₃ x.v M) :
    IsIntegralMatrix₃ x.v (bA i M) ∧ IsIntegralMatrix₃ x.v (bB i M) ∧ IsIntegralMatrix₃ x.v (bC i M) ∧ IsIntegralMatrix₃ x.v (bD i M) :=
  ⟨fun _ _ => hM _ _, fun _ _ => hM _ _, fun _ _ => hM _ _, fun _ _ => hM _ _⟩
theorem diag_unit (hc : 1 ≤ c) (hg : g ∈ ParahoricCongruenceSet x n i c) :
    ‖(bA i g.val).det‖ = 1 ∧ ‖(bD i g.val).det‖ = 1 := by
  set h := matrixOfFourBlocks (bA i g.val) (bB i g.val) 0 (bD i g.val) with hh
  obtain ⟨e1, e2, e3, e4⟩ := blocks_matrixOfFourBlocks (x := x) (bA i g.val) (bB i g.val) 0 (bD i g.val)
  have small : ∀ a b, ‖(h - g.val) a b‖ ≤ ep x c := by
    intro a b
    rw [Matrix.sub_apply]
    rcases lt_or_ge a.val i with ha | ha <;> rcases lt_or_ge b.val i with hb | hb
    · rw [show h a b = g.val a b from congrFun (congrFun e1 ⟨a, ha⟩) ⟨b, hb⟩, sub_self, norm_zero]; exact (uniformizerPowNorm_pos c).le
    · rw [show h a b = g.val a b from congrFun (congrFun e2 ⟨a, ha⟩) ⟨b, hb⟩, sub_self, norm_zero]; exact (uniformizerPowNorm_pos c).le
    · rw [show h a b = 0 from congrFun (congrFun e3 ⟨a, ha⟩) ⟨b, hb⟩, zero_sub, norm_neg]; exact hg.2 ⟨a, ha⟩ ⟨b, hb⟩
    · rw [show h a b = g.val a b from congrFun (congrFun e4 ⟨a, ha⟩) ⟨b, hb⟩, sub_self, norm_zero]; exact (uniformizerPowNorm_pos c).le
  have hk : Cong x.v c (1 + (g⁻¹).val * (h - g.val)) := fun a b => by
    rw [add_sub_cancel_left]
    simpa using norm_mul_entry_le_nonarchimedean zero_le_one (uniformizerPowNorm_pos c).le (mem_integralGLSubgroup.1 hg.1).2 small a b
  obtain ⟨k, hk, e⟩ := hk.exists_gl hc
  have he : (g * k).val = h := by
    rw [Units.val_mul, e, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, g.mul_inv, Matrix.one_mul,
      add_sub_cancel]
  have hd := (mem_integralGL_iff_norm_det.1 (mul_mem hg.1 (principalCongruenceSubgroupGL_le₄ c hk))).2
  rw [he, hh, det_matrixOfFourBlocks_zero, norm_mul] at hd
  have hA := det_le (blk_int (i := i) (mem_integralGLSubgroup.1 hg.1).1).1
  have hD := det_le (blk_int (i := i) (mem_integralGLSubgroup.1 hg.1).1).2.2.2
  constructor <;> nlinarith [norm_nonneg (bA i g.val).det, norm_nonneg (bD i g.val).det]
theorem congruenceSet_mul_mem (hg : g ∈ ParahoricCongruenceSet x n i c) (hh : h ∈ ParahoricCongruenceSet x n i c) : g * h ∈ ParahoricCongruenceSet x n i c := by
  refine ⟨mul_mem hg.1 hh.1, fun a b => ?_⟩
  rw [Units.val_mul, (mul_blocks g.val h.val).2.2.1, Matrix.add_apply]
  refine norm_add_le_of_le_local ?_ ?_
  · simpa using norm_mul_entry_le_nonarchimedean (uniformizerPowNorm_pos c).le zero_le_one hg.2 (blk_int (mem_integralGLSubgroup.1 hh.1).1).1 a b
  · simpa using norm_mul_entry_le_nonarchimedean zero_le_one (uniformizerPowNorm_pos c).le (blk_int (mem_integralGLSubgroup.1 hg.1).1).2.2.2 hh.2 a b
theorem congruenceSet_inv_mem (hc : 1 ≤ c) (hg : g ∈ ParahoricCongruenceSet x n i c) : g⁻¹ ∈ ParahoricCongruenceSet x n i c := by
  refine ⟨inv_mem hg.1, ?_⟩
  obtain ⟨hA, hu⟩ := inv_int (blk_int (i := i) (mem_integralGLSubgroup.1 hg.1).1).1 (diag_unit hc hg).1
  have e := (mul_blocks (i := i) (g⁻¹).val g.val).2.2.1
  rw [g.inv_mul, one_blocks.2.2.1] at e
  have e' : bC i (g⁻¹).val = -(bD i (g⁻¹).val * bC i g.val) * (bA i g.val)⁻¹ := by
    rw [← eq_neg_of_add_eq_zero_left e.symm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  intro a b
  rw [e']
  refine (norm_mul_entry_le_nonarchimedean (uniformizerPowNorm_pos c).le zero_le_one (fun a b => ?_) hA a b).trans_eq (mul_one _)
  rw [Matrix.neg_apply, norm_neg]
  simpa using norm_mul_entry_le_nonarchimedean zero_le_one (uniformizerPowNorm_pos c).le (blk_int (mem_integralGLSubgroup.1 (inv_mem hg.1)).1).2.2.2 hg.2 a b
theorem maximalCompact_eq_integralGL₆ : RamanujanSelberg.KO x.v n = IntegralGLSubgroup x.v (Fin n) := by
  ext g
  rw [RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff, mem_integralGLSubgroup]
  simp only [mem_int_iff, IsIntegralMatrix₃]
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
theorem one_mem_SS : (1 : GL (Fin n) x.K) ∈ ParahoricCongruenceSet x n i c :=
  ⟨one_mem _, fun a b => by rw [Units.val_one, one_blocks.2.2.1]; simpa using (uniformizerPowNorm_pos c).le⟩
theorem mem_parahoricCongruence_iff_congruenceSet {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) : g ∈ ParahoricCongruenceSubgroup i c ϖ ↔ g ∈ ParahoricCongruenceSet x n i c := by
  have key : ∀ g : GL (Fin n) x.K, (g ∈ RamanujanSelberg.KO x.v n ∧ ∀ a b : Fin n, i ≤ a.val → b.val < i →
      Valued.v (g.val a b) ≤ Valued.v ((ϖ : x.K) ^ c)) ↔ g ∈ ParahoricCongruenceSet x n i c := fun g => by
    simp only [maximalCompact_eq_integralGL₆, val_le hw]
    exact and_congr Iff.rfl ⟨fun h a b => h a.1 b.1 a.2 b.2, fun h a b ha hb => h ⟨a, ha⟩ ⟨b, hb⟩⟩
  refine ⟨fun hg => ?_, fun hg => Subgroup.subset_closure ((key g).2 hg)⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact (key g).1 hg
  | one => exact one_mem_SS
  | mul a b _ _ ha hb => exact congruenceSet_mul_mem ha hb
  | inv a _ ha => exact congruenceSet_inv_mem hc ha
theorem psi_mul {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hg : g ∈ ParahoricCongruenceSet x n i c)
    (hh : h ∈ ParahoricCongruenceSet x n i c) : χ (secondBlockDet i (g * h)) = χ (secondBlockDet i g) * χ (secondBlockDet i h) := by
  simp only [secondBlockDet_eq_det_block, Units.val_mul]
  obtain ⟨iA, iB, iC, iD⟩ := blk_int (i := i) (mem_integralGLSubgroup.1 hh.1).1
  have hi := im_mul (blk_int (i := i) (mem_integralGLSubgroup.1 hg.1).1).2.2.2 iD
  have hd : ‖(bD i g.val * bD i h.val).det‖ = 1 := by
    rw [det_mul, norm_mul, (diag_unit hc hg).2, (diag_unit hc hh).2, one_mul]
  obtain ⟨hI, hu⟩ := inv_int hi hd
  set k := 1 + (bD i g.val * bD i h.val)⁻¹ * (bC i g.val * bB i h.val) with hk
  have hkc : Cong x.v c k := fun a b => by
    rw [hk, add_sub_cancel_left]
    refine (norm_mul_entry_le_nonarchimedean zero_le_one (uniformizerPowNorm_pos c).le hI (fun a b => ?_) a b).trans_eq (one_mul _)
    simpa using norm_mul_entry_le_nonarchimedean (uniformizerPowNorm_pos c).le zero_le_one hg.2 iB a b
  have e : bD i (g.val * h.val) = bD i g.val * bD i h.val * k := by
    rw [(mul_blocks _ _).2.2.2, hk, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc _ _ (bC i g.val * _),
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, add_comm]
  rw [e, det_mul, det_mul, map_mul, map_mul, hχ.2.2 k.det ((val_le hχ.1 _ _).2 (det_cong hkc)), mul_one]
theorem psi_ne {χ : x.K →*₀ ℂ} (hc : 1 ≤ c) (hg : g ∈ ParahoricCongruenceSet x n i c) : χ (secondBlockDet i g) ≠ 0 := by
  refine (map_ne_zero χ).2 fun e => ?_
  have := (diag_unit hc hg).2
  rw [← secondBlockDet_eq_det_block, e, norm_zero] at this
  exact zero_ne_one this

end ArtinGaloisProofs.f41
