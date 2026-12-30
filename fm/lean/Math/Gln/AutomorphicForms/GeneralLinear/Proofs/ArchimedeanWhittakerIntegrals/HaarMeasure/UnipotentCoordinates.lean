import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.InvertibleMatrixContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def UpperUnitriangularMatrix₂ (x : UnipotentEntryIndex n → 𝕜) : Mx n 𝕜 := fun a b => if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0

theorem isUnit_Nm (x : UnipotentEntryIndex n → 𝕜) : IsUnit (of (UpperUnitriangularMatrix₂ x)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
  · simp [UpperUnitriangularMatrix₂]
  · intro a b hab
    have h1 : b < a := hab
    simp [UpperUnitriangularMatrix₂, ne_of_gt h1, not_lt.2 h1.le]

theorem nN_val (x : UnipotentEntryIndex n → 𝕜) (a b : Fin n) : (nN x : GL (Fin n) 𝕜).val a b = UpperUnitriangularMatrix₂ x a b := GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.gm_val _ (isUnit_Nm x) a b

theorem continuous_unipotentMatrix₃ : Continuous (UpperUnitriangularMatrix₂ : (UnipotentEntryIndex n → 𝕜) → Mx n 𝕜) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold UpperUnitriangularMatrix₂
  by_cases h : a = b
  · simp only [if_pos h]; exact continuous_const
  · by_cases h' : a < b
    · simp only [if_neg h, dif_pos h']; exact continuous_apply _
    · simp only [if_neg h, dif_neg h']; exact continuous_const

theorem nN_cont : Continuous (nN : (UnipotentEntryIndex n → 𝕜) → GL (Fin n) 𝕜) := by
  have := GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.gm_cont (UpperUnitriangularMatrix₂ : (UnipotentEntryIndex n → 𝕜) → Mx n 𝕜) continuous_unipotentMatrix₃ Set.univ (fun p _ => isUnit_Nm p)
  exact continuousOn_univ.1 this

theorem nN_uni (x : UnipotentEntryIndex n → 𝕜) : Uni (nN x : GL (Fin n) 𝕜) := by
  intro a b hab
  rw [nN_val]; unfold UpperUnitriangularMatrix₂
  by_cases h : a = b
  · simp [h]
  · rw [if_neg h, if_neg h, dif_neg (not_lt.2 hab)]

theorem cN_nN_cancel (x : UnipotentEntryIndex n → 𝕜) : cN (nN x : GL (Fin n) 𝕜) = x := by
  funext p
  unfold cN; rw [nN_val]; unfold UpperUnitriangularMatrix₂
  rw [if_neg (ne_of_lt p.2), dif_pos p.2]

theorem unipotentOfCoords_coords (y : GL (Fin n) 𝕜) (hy : Uni y) : nN (cN y) = y := by
  apply Units.ext; ext a b
  rw [nN_val]; unfold UpperUnitriangularMatrix₂ cN
  by_cases h : a = b
  · rw [if_pos h, hy a b (le_of_eq h.symm), if_pos h]
  · by_cases h' : a < b
    · rw [if_neg h, dif_pos h']
    · rw [if_neg h, dif_neg h', hy a b (not_lt.1 h'), if_neg h]

def rk (p : UnipotentEntryIndex n) : ℕ := p.1.2.val - p.1.1.val

theorem mulL (u : UnipotentEntryIndex n → 𝕜) (M : GL (Fin n) 𝕜) (hM : Uni M) (p : UnipotentEntryIndex n) :
    (nN u * M).val p.1.1 p.1.2 = 1 * u p + (M.val p.1.1 p.1.2 + ∑ k, if h : p.1.1 < k ∧ k < p.1.2 then u ⟨(p.1.1, k), h.1⟩ * M.val k p.1.2 else 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  simp only at hab ⊢
  rw [Units.val_mul, Matrix.mul_apply]
  have e : ∀ k, (nN u : GL (Fin n) 𝕜).val a k * M.val k b =
      (if k = b then u ⟨(a, b), hab⟩ else 0) + ((if k = a then M.val a b else 0) + if h : a < k ∧ k < b then u ⟨(a, k), h.1⟩ * M.val k b else 0) := by
    intro k
    rw [nN_val]; unfold UpperUnitriangularMatrix₂
    rcases lt_trichotomy k a with h1 | h1 | h1
    · rw [if_neg (ne_of_gt h1), dif_neg (not_lt.2 h1.le), if_neg (ne_of_lt (h1.trans hab)), if_neg (ne_of_lt h1), dif_neg (fun h => absurd h.1 (not_lt.2 h1.le))]; simp
    · subst h1
      rw [if_pos rfl, if_neg (ne_of_lt hab), if_pos rfl, dif_neg (fun h => lt_irrefl _ h.1)]; simp
    · rw [if_neg (ne_of_lt h1), dif_pos h1, if_neg (ne_of_gt h1)]
      rcases lt_trichotomy k b with h2 | h2 | h2
      · rw [if_neg (ne_of_lt h2), dif_pos ⟨h1, h2⟩]; simp
      · subst h2
        rw [if_pos rfl, dif_neg (fun h => lt_irrefl _ h.2), hM k k le_rfl, if_pos rfl]; simp
      · rw [if_neg (ne_of_gt h2), dif_neg (fun h => absurd h.2 (not_lt.2 h2.le)), hM k b h2.le, if_neg (ne_of_gt h2)]; simp
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem mulR (u : UnipotentEntryIndex n → 𝕜) (M : GL (Fin n) 𝕜) (hM : Uni M) (p : UnipotentEntryIndex n) :
    (M * nN u).val p.1.1 p.1.2 = 1 * u p + (M.val p.1.1 p.1.2 + ∑ k, if h : p.1.1 < k ∧ k < p.1.2 then M.val p.1.1 k * u ⟨(k, p.1.2), h.2⟩ else 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  simp only at hab ⊢
  rw [Units.val_mul, Matrix.mul_apply]
  have e : ∀ k, M.val a k * (nN u : GL (Fin n) 𝕜).val k b =
      (if k = a then u ⟨(a, b), hab⟩ else 0) + ((if k = b then M.val a b else 0) + if h : a < k ∧ k < b then M.val a k * u ⟨(k, b), h.2⟩ else 0) := by
    intro k
    rw [nN_val]; unfold UpperUnitriangularMatrix₂
    rcases lt_trichotomy k b with h1 | h1 | h1
    · rw [if_neg (ne_of_lt h1), dif_pos h1, if_neg (ne_of_lt h1)]
      rcases lt_trichotomy k a with h2 | h2 | h2
      · rw [if_neg (ne_of_lt h2), dif_neg (fun h => absurd h.1 (not_lt.2 h2.le)), hM a k h2.le, if_neg (ne_of_gt h2)]; simp
      · subst h2
        rw [if_pos rfl, dif_neg (fun h => lt_irrefl _ h.1), hM k k le_rfl, if_pos rfl]; simp
      · rw [if_neg (ne_of_gt h2), dif_pos ⟨h2, h1⟩]; simp
    · subst h1
      rw [if_pos rfl, if_neg (ne_of_gt hab), if_pos rfl, dif_neg (fun h => lt_irrefl _ h.2)]; simp
    · rw [if_neg (ne_of_gt h1), dif_neg (not_lt.2 h1.le), if_neg (ne_of_gt (hab.trans h1)), if_neg (ne_of_gt h1), dif_neg (fun h => absurd h.2 (not_lt.2 h1.le))]; simp
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure
