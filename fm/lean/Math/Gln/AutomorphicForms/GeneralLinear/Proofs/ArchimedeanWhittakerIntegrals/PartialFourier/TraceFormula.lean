import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DeterminantScaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

abbrev L (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def low (w : L n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a b => if h : b < a then w ⟨(b, a), h⟩ else 0
def J' (p : L n) : 𝕜 := if p.1.1.val + 1 = p.1.2.val then 1 else 0
def S (z : (L n → 𝕜) × (Tri n → 𝕜)) : Mx n 𝕜 := of.symm (low z.1 + tri z.2)
def T (c : Mx n 𝕜) : (L n → 𝕜) × (Tri n → 𝕜) := (fun p => c p.1.2 p.1.1, fun q => c q.1.1 q.1.2)

theorem S_ap (z : (L n → 𝕜) × (Tri n → 𝕜)) (a b : Fin n) :
    S z a b = (if h : b < a then z.1 ⟨(b, a), h⟩ else 0) + if h : a ≤ b then z.2 ⟨(a, b), h⟩ else 0 := rfl

theorem S_T (c : Mx n 𝕜) : S (T c) = c := by
  funext a b
  rw [S_ap]; simp only [T]
  by_cases h : b < a
  · rw [dif_pos h, dif_neg (not_le.2 h), add_zero]
  · rw [dif_neg h, dif_pos (not_lt.1 h), zero_add]

theorem T_S (z : (L n → 𝕜) × (Tri n → 𝕜)) : T (S z) = z := by
  refine Prod.ext ?_ ?_
  · funext p
    simp only [T]; rw [S_ap]
    rw [dif_pos p.2, dif_neg (not_le.2 p.2), add_zero]
  · funext q
    simp only [T]; rw [S_ap]
    rw [dif_neg (not_lt.2 q.2), dif_pos q.2, zero_add]

theorem sum_strictPairs_eq_sum_sum_dite {M : Type} [AddCommMonoid M] (f : L n → M) : ∑ p, f p = ∑ a, ∑ b, if h : a < b then f ⟨(a, b), h⟩ else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun a b => if h : a < b then f ⟨(a, b), h⟩ else 0)]
  have h1 := Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) (p := fun q => q.1 < q.2) (F := inferInstance) (by simp)
    (fun q => if h : q.1 < q.2 then f ⟨q, h⟩ else 0)
  rw [Finset.sum_filter] at h1
  have h2 : ∀ x : L n, (if h : x.1.1 < x.1.2 then f ⟨x.1, h⟩ else 0) = f x := fun x => dif_pos x.2
  simp only [h2] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1 < q.2 <;> simp [h]

theorem low_J : low (J' : L n → 𝕜) = of fun a b : Fin n => if b.val + 1 = a.val then 1 else 0 := by
  ext a b
  simp only [low, J', of_apply]
  by_cases h : b < a
  · rw [dif_pos h]
  · rw [dif_neg h, if_neg]
    intro h'; exact h (Fin.lt_def.2 (by omega))

theorem unipotent_val_apply {u : L n → 𝕜} (hn : Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (a b : Fin n) :
    (nN u : GL (Fin n) 𝕜).val a b = if a = b then 1 else if h : a < b then u ⟨(a, b), h⟩ else 0 := by
  by_cases h : a < b
  · rw [if_neg h.ne, dif_pos h]
    exact congrFun hn.2 ⟨(a, b), h⟩
  · rw [hn.1 a b (not_lt.1 h), dif_neg h]

theorem sup_n {u : L n → 𝕜} (hn : Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) : sup 0 (nN u : GL (Fin n) 𝕜) = ∑ p, u p * J' p := by
  rw [sum_strictPairs_eq_sum_sum_dite, sup]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [unipotent_val_apply hn]
  by_cases h : a < b
  · simp only [dif_pos h, if_neg h.ne, J', zero_le, true_and, mul_ite, mul_one, mul_zero]
  · have h' : ¬ (0 ≤ a.val ∧ a.val + 1 = b.val) := fun h' => h (Fin.lt_def.2 (by omega))
    rw [if_neg h', dif_neg h]

theorem tr_n {u : L n → 𝕜} (hn : Uni (nN u : GL (Fin n) 𝕜) ∧ cN (nN u) = u) (w : L n → 𝕜) (b : Tri n → 𝕜) :
    ((low w + tri b) * (nN u : GL (Fin n) 𝕜).val).trace = ∑ i, b (dgT i) + ∑ p, w p * u p := by
  rw [add_mul, trace_add, add_comm]
  congr 1
  · simp only [trace, diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [unipotent_val_apply hn, if_pos rfl, mul_one, tri, of_apply, dif_pos le_rfl]; rfl
    · intro k _ hk
      rw [unipotent_val_apply hn, tri, of_apply]
      by_cases h : a ≤ k
      · rw [if_neg hk, dif_neg (not_lt.2 h), mul_zero]
      · rw [dif_neg h, zero_mul]
    · simp
  · rw [sum_strictPairs_eq_sum_sum_dite, Finset.sum_comm]
    simp only [trace, diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [unipotent_val_apply hn, low, of_apply]
    by_cases h : k < a
    · rw [dif_pos h, dif_pos h, if_neg h.ne, dif_pos h]
    · rw [dif_neg h, zero_mul, dif_neg h]

end GeneralLinearForms.Proofs₂.PartialFourierTriangularInversion
