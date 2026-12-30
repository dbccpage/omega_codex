import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.UnipotentEntries

open Matrix MeasureTheory
open scoped Classical SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

lemma addChar_add₃ (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  unfold ek
  rw [← Complex.exp_add, map_add]
  congr 1
  push_cast
  ring

lemma sup_eq (y : GL (Fin (m + 1)) 𝕜) : sup 0 y = ∑ i : Fin m, y.val i.castSucc i.succ := by
  unfold sup
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ b : Fin (m + 1), if 0 ≤ (Fin.last m).val ∧ (Fin.last m).val + 1 = b.val then y.val (Fin.last m) b else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => if_neg ?_
    have := b.isLt
    simp only [Fin.val_last]; omega
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro b _ hb
    refine if_neg fun h => hb (Fin.ext ?_)
    simp only [Fin.val_castSucc] at h
    simp only [Fin.val_succ]; omega
  · simp

lemma chr [MeasurableSpace 𝕜] (y : GL (Fin (m + 1)) 𝕜) (u : StrictIndexPair (m + 1) → 𝕜) (hc : cN y = u) (c : Fin (m + 1) → 𝕜) :
    ∑ i, TriangularEntriesEquiv (u, c) (dgT i) = c 0 + sup 0 y := by
  rw [Fin.sum_univ_succ, sup_eq]
  congr 1
  · exact triangularEntriesEquiv_apply_zero_row u c 0 _
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : TriangularEntriesEquiv (u, c) (dgT i.succ) = _ := EE_apply_succ u c i i.succ le_rfl
    rw [this, ← hc]; rfl

lemma vecMul_unipotent_apply (y : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (c : Fin (m + 1) → 𝕜) (b : Fin (m + 1)) :
    (c ᵥ* y.val) b = 1 * c b + ∑ a, if a < b then c a * y.val a b else 0 := by
  have : (c ᵥ* y.val) b = ∑ a, ((if a = b then c b else 0) + if a < b then c a * y.val a b else 0) := by
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · rw [if_neg h.ne, if_pos h, zero_add]
    · subst h; rw [hy a a le_rfl]; simp
    · rw [hy a b h.le, if_neg h.ne', if_neg h.ne', if_neg (not_lt.mpr h.le)]; simp
  rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b), one_mul]

lemma vecMul_unipotent_apply_zero (y : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (c : Fin (m + 1) → 𝕜) : (c ᵥ* y.val) 0 = c 0 := by
  rw [vecMul_unipotent_apply y hy]; simp

lemma shear [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (y : GL (Fin (m + 1)) 𝕜) (hy : Uni y) :
    MeasurePreserving (fun c : Fin (m + 1) → 𝕜 => c ᵥ* y.val) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have := ArchimedeanShearInvariance.main 𝕜 μ hμ (Fin (m + 1)) Fin.val (fun _ => 1) (fun b c => ∑ a, if a < b then c a * y.val a b else 0)
    (fun _ => Or.inl rfl)
    (fun b => Finset.measurable_sum _ fun a _ => by
      split_ifs
      · exact (measurable_pi_apply a).mul_const _
      · exact measurable_const)
    (fun b c c' h => Finset.sum_congr rfl fun a _ => by
      split_ifs with hab
      · rw [h a hab]
      · rfl)
  have e : (fun c : Fin (m + 1) → 𝕜 => c ᵥ* y.val) = fun c b => (fun _ => (1 : 𝕜)) b * c b + ∑ a, if a < b then c a * y.val a b else 0 := by
    funext c b; exact vecMul_unipotent_apply y hy c b
  rw [e]; exact this

lemma cons_cont (x : GL (Fin (m + 1)) 𝕜) (r : Fin m → Fin (m + 1) → 𝕜) :
    Continuous fun c : Fin (m + 1) → 𝕜 => (Fin.cons (c ᵥ* x.val) r : Mx (m + 1) 𝕜) := by
  refine continuous_pi fun a => ?_
  induction a using Fin.cases with
  | zero => simpa using (continuous_id.matrix_vecMul continuous_const)
  | succ i => simpa using continuous_const

end GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
