import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.CongruenceConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransvectionSumFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

section pure
variable {R : Type} [CommRing R]

theorem firstTransvection_apply (t : R) (a b : Fin m) : (x01 m t).val a b = if a = b then 1 else if a.val = 0 ∧ b.val = 1 then t else 0 := by
  rw [elementaryUnipotent_val, Matrix.add_apply, Nn_apply, one_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl, if_neg (by omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem det_firstTransvection (t : R) : (x01 m t).val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun a b (h : b < a) => by
    rw [firstTransvection_apply, if_neg h.ne', if_neg (by have : b.val < a.val := h; omega)])]
  exact Finset.prod_eq_one fun a _ => by rw [firstTransvection_apply, if_pos rfl]

theorem superdiagonalSum_firstTransvection (hm : 2 ≤ m) (t : R) : sup 0 (x01 m t) = t := by
  unfold sup
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m), Finset.sum_eq_single (⟨1, by omega⟩ : Fin m)]
  · rw [if_pos (by simp), firstTransvection_apply, if_neg (by simp [Fin.ext_iff]), if_pos (by simp)]
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Fin.ext h.2.symm)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · rw [firstTransvection_apply, if_neg (by intro e; rw [e] at h; omega), if_neg]
      intro h'; exact ha (Fin.ext h'.1)
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem blockEmbed_firstTransvection (hM : MatApi R (m + 1)) (hm : 2 ≤ m) (t : R) : up m.le_succ (x01 m t) = x01 (m + 1) t := by
  apply Units.ext
  ext i j
  rw [(hM.up m m.le_succ _).2.2.2.2 i j, firstTransvection_apply]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, firstTransvection_apply]
    simp only [Fin.ext_iff]
  · rw [dif_neg e]
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg (by omega)]

theorem partialScalar_inv_mul_firstTransvection_mul {K : Type} [Field K] (hm : 2 ≤ m) (w : Kˣ) (t : K) : (blockScalarDiagonal 1 w : GL (Fin m) K)⁻¹ * x01 m t * blockScalarDiagonal 1 w = x01 m (t / w) := by
  apply Units.ext
  ext a b
  rw [conj_val (i0 := ⟨0, by omega⟩) (i1 := ⟨1, by omega⟩) rfl rfl, firstTransvection_apply]
  have e1 : (blockScalarDiagonal 1 w : GL (Fin m) K)⁻¹.val a ⟨0, by omega⟩ = if a.val = 0 then (w⁻¹ : Kˣ).val else 0 := by
    show (diagonal fun a : Fin m => if a.val < 1 then ((w⁻¹ : Kˣ) : K) else 1) a _ = _
    rw [diagonal_apply]
    by_cases h : a.val = 0
    · rw [if_pos (Fin.ext h), if_pos (by omega), if_pos h]
    · rw [if_neg (fun e => h (by rw [e])), if_neg h]
  have e2 : (blockScalarDiagonal 1 w : GL (Fin m) K).val ⟨1, by omega⟩ b = if b.val = 1 then 1 else 0 := by
    show (diagonal fun a : Fin m => if a.val < 1 then (w : K) else 1) _ b = _
    rw [diagonal_apply]
    by_cases h : b.val = 1
    · rw [if_pos (Fin.ext h.symm), if_neg (by simp), if_pos h]
    · rw [if_neg (fun e => h (by rw [← e])), if_neg h]
  rw [e1, e2, one_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl]
    by_cases h0 : a.val = 0
    · rw [if_neg (by omega : ¬ a.val = 1)]; simp
    · rw [if_neg h0]; simp
  · rw [if_neg h, if_neg h, zero_add]
    by_cases h0 : a.val = 0 <;> by_cases h1 : b.val = 1 <;> simp [h0, h1, div_eq_mul_inv, mul_comm]

end pure

theorem firstTransvection_mem_localSubgroup_of_norm_le (v : Pl k) (δ : (v.adicCompletion k)ˣ) (s : v.adicCompletion k) (hs : ‖s‖ ≤ ‖δ.val‖) : InJ v δ 1 (x01 m s) := by
  have d0 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  refine ⟨norm_one, fun a b => ?_⟩
  rw [firstTransvection_apply]
  split_ifs with h1 h2 h3 h4 h5 <;> first | (exfalso; omega) | skip
  all_goals first
    | (simp; done)
    | (have e : (b.val : ℤ) - a.val = 1 := by omega
       rw [e, zpow_one]; exact hs)
    | (rw [norm_zero]; positivity)

theorem localCharacter_firstTransvection (hm : 2 ≤ m) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ) (s : v.adicCompletion k) : chi v δ ϖ 1 (x01 m s) = psi (ev v s) := by
  unfold chi
  rw [superdiagonalSum_firstTransvection hm, div_one, Finset.sum_eq_zero, add_zero]
  intro a _
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [firstTransvection_apply, if_neg (by intro e; rw [e] at h; omega), if_neg (by omega)]; simp
  · rfl

end GeneralLinearForms.Proofs₂.TransvectionSumFactor
