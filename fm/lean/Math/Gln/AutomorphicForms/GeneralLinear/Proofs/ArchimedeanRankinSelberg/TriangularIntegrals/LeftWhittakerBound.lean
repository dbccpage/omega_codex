import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftTorusBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AlmostEverywhereNonzero
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.LongElementConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.IntegrandInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.PolynomialIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma up_ent (h : r ≤ n) (a : GL (Fin r) 𝕜) (i j : Fin n) :
    (up h a).val i j = if e : i.val < r ∧ j.val < r then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 :=
  ((GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable.hM 𝕜 n).up r h a).2.2.2.2 i j

def TT (n : ℕ) (t : Fin r → 𝕜ˣ) : Fin n → 𝕜ˣ := fun i => if h : i.val < r then t ⟨i, h⟩ else 1
def uu (t : Fin r → 𝕜ˣ) (k : ℕ) : ℝ := if h : k < r then ‖(t ⟨k, h⟩).val‖ else 1

lemma upperLeftEmbedding_diagonalUnit (h : r ≤ n) (t : Fin r → 𝕜ˣ) : up h (dg t) = dg (TT n t) := by
  apply Units.ext
  ext i j
  rw [up_ent]
  show _ = (diagonal fun i => ((TT n t i : 𝕜ˣ) : 𝕜)) i j
  have e0 : ∀ a b : Fin r, (dg t).val a b = (diagonal fun i => ((t i : 𝕜ˣ) : 𝕜)) a b := fun _ _ => rfl
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq]
    by_cases hi : i.val < r
    · rw [dif_pos ⟨hi, hi⟩, e0, diagonal_apply_eq]; simp [TT, hi]
    · rw [dif_neg (fun e => hi e.1), if_pos rfl]; simp [TT, hi]
  · rw [diagonal_apply_ne _ hij]
    by_cases e : i.val < r ∧ j.val < r
    · rw [dif_pos e, e0, diagonal_apply_ne]
      intro q; exact hij (Fin.ext (by simpa using congrArg Fin.val q))
    · rw [dif_neg e, if_neg hij]

lemma entryBound_upperLeftEmbedding (h : r ≤ n) (o : GL (Fin r) 𝕜) (ho : HasEntriesBoundedBy 1 o) : HasEntriesBoundedBy 1 (up h o) := by
  have key : ∀ (x : GL (Fin r) 𝕜), (∀ a b, ‖x.val a b‖ ≤ 1) → ∀ i j, ‖(up h x).val i j‖ ≤ 1 := by
    intro x hx i j
    rw [up_ent]
    split_ifs
    · exact hx _ _
    · simp
    · simp
  intro a b
  refine ⟨key o (fun a b => (ho a b).1) a b, ?_⟩
  have : (up h o).inv = (up h o⁻¹).val := by rw [map_inv]; rfl
  rw [this]
  exact key o⁻¹ (fun a b => (ho a b).2) a b

lemma zero_lt_uu (t : Fin r → 𝕜ˣ) (k : ℕ) : 0 < uu t k := by
  unfold uu; split_ifs
  · exact norm_pos_iff.mpr (Units.ne_zero _)
  · exact one_pos

lemma tt_nrm (t : Fin r → 𝕜ˣ) (i : Fin n) : ‖(TT n t i).val‖ = uu t i.val := by
  unfold TT uu; split_ifs <;> simp

lemma norm_rt_TT_eq_uu_div (t : Fin r → 𝕜ˣ) (i : Fin n) (h : i.val + 1 < n) : ‖(rt (TT n t) i).val‖ = uu t i.val / uu t (i.val + 1) := by
  unfold rt
  rw [dif_pos h, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, tt_nrm, tt_nrm, div_eq_mul_inv]

lemma uni_one : Uni (1 : GL (Fin n) 𝕜) := by intro a b _; simp [Matrix.one_apply]
lemma unitary_one : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]

lemma norm_whittaker_upperLeft_diagonal_le (hr : r < n) (W : GL (Fin n) 𝕜 → ℂ) (c : ℕ) (B : ℕ → ℝ) (M : ℕ → ℕ)
    (hG : ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound c (fun N => B N * C ^ M N) fun x => W (x * g)) (Nt : ℕ) (t : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : HasEntriesBoundedBy 1 o) :
    ‖W (up hr.le (dg t) * up hr.le o)‖ ≤ B (r * (2 * c + Nt)) * ∏ i, (‖(t i).val‖ ^ c)⁻¹ * ((1 + ‖(t i).val‖) ^ Nt)⁻¹ := by
  have h0 := hG (up hr.le o) 1 le_rfl (entryBound_upperLeftEmbedding hr.le o ho) (r * (2 * c + Nt)) 1 (TT n t) 1 uni_one unitary_one
  simp only [one_mul, mul_one, one_pow] at h0
  rw [← upperLeftEmbedding_diagonalUnit hr.le] at h0
  have h1 := torus n r c Nt hr (uu t) (zero_lt_uu t) (fun k hk => by unfold uu; rw [dif_neg (by omega)]) ‖W (up hr.le (dg t) * up hr.le o)‖ (B (r * (2 * c + Nt))) (norm_nonneg _) ?_
  · refine h1.trans (le_of_eq ?_)
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have : uu t i.val = ‖(t i).val‖ := by unfold uu; rw [dif_pos i.isLt]
    rw [this]
  · refine le_trans (le_of_eq ?_) (h0.trans (le_of_eq ?_))
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [norm_rt_TT_eq_uu_div t i hi]
      · rfl
    · congr 2
      unfold hgt
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [tt_nrm]

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
