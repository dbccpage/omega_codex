import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeUnderDuality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.DualWhittakerFunction

theorem longElement_conj_invTranspose_diagonal {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) :
    (wl n : GL (Fin n) R) * transposeInverse₃ (dg t) * wl n = dg (fun j => (t (Fin.rev j))⁻¹) := by
  ext a b
  rw [GeneralLinearForms.Proofs₂.LongWeylElement.conj_apply, GeneralLinearForms.Proofs₂.LongWeylElement.tinv_apply_eq_inv_transpose]
  show (diagonal fun i => ((t i)⁻¹ : Rˣ).val) (Fin.rev b) (Fin.rev a) = (diagonal fun i => ((t (Fin.rev i))⁻¹ : Rˣ).val) a b
  simp only [diagonal_apply, Fin.rev_inj]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem root_rev_inv_eq_root {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) (i : Fin n) (hi : i.val + 1 < n) :
    rt (fun j => (t (Fin.rev j))⁻¹) i = rt t ⟨n - 2 - i.val, by omega⟩ := by
  have h2 : (n - 2 - i.val) + 1 < n := by omega
  simp only [rt, dif_pos hi, dif_pos h2, inv_inv]
  have e1 : Fin.rev (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 2 - i.val, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have e2 : (⟨n - 2 - i.val + 1, h2⟩ : Fin n) = Fin.rev i := by
    ext; simp only [Fin.val_rev]; omega
  rw [e1, e2, mul_comm]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem wl_mul_tinv_mem_Om (hW : InverseTransposeLongWeylRules) {C : ℝ} {o : G k n} (ho : o ∈ (BoundedEntriesSet₂ C : Set (G k n))) : wl n * transposeInverse₃ o ∈ (BoundedEntriesSet₂ C : Set (G k n)) := by
  have hinv : (wl n * transposeInverse₃ o : G k n)⁻¹ = transposeInverse₃ o⁻¹ * wl n := by
    have e : transposeInverse₃ o * transposeInverse₃ o⁻¹ = 1 := by rw [← invTranspose_mul_eq hW, mul_inv_cancel, invTranspose_one_gl hW]
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (ww hW), inv_eq_of_mul_eq_one_right e]
  intro a b
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, GeneralLinearForms.Proofs₂.LongWeylElement.longElement_mul_apply, GeneralLinearForms.Proofs₂.LongWeylElement.tinv_apply_eq_inv_transpose]; exact (ho b (Fin.rev a)).2
  · show (((wl n * transposeInverse₃ o : G k n)⁻¹ : G k n) : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ _
    rw [hinv, Units.val_mul, GeneralLinearForms.Proofs₂.LongWeylElement.mul_longElement_apply, GeneralLinearForms.Proofs₂.LongWeylElement.tinv_apply_eq_inv_transpose, inv_inv]; exact (ho (Fin.rev b) a).1

theorem dec (hW : InverseTransposeLongWeylRules) (y o : G k n) (t : Fin n → (Ad k)ˣ) :
    wl n * transposeInverse₃ (y * dg t * o) = (wl n * transposeInverse₃ y * wl n) * dg (fun j => (t (Fin.rev j))⁻¹) * (wl n * transposeInverse₃ o) := by
  rw [mul_assoc y, weyl_inverse_transpose_mul hW y, weyl_inverse_transpose_mul hW (dg t) o, longElement_conj_invTranspose_diagonal]
  simp only [mul_assoc]

theorem prod_rev (t : Fin n → (Ad k)ˣ) (F : (Ad k)ˣ → ℝ) :
    ∏ i : Fin n with i.val + 1 < n, F (rt (fun j => (t (Fin.rev j))⁻¹) i) = ∏ i : Fin n with i.val + 1 < n, F (rt t i) := by
  refine Finset.prod_nbij' (fun i => ⟨n - 2 - i.val, by have := i.isLt; omega⟩) (fun i => ⟨n - 2 - i.val, by have := i.isLt; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; ext; simp only; omega
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; ext; simp only; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [root_rev_inv_eq_root t a ha]

theorem main : St_base → InverseTransposeLongWeylRules → GaugeBoundPassesToDual := by
  intro _ hW k _ _ n T W hG
  obtain ⟨hc, r, hB⟩ := hG
  refine ⟨?_, r, fun C N => ?_⟩
  · have ct : Continuous (transposeInverse₃ : G k n → G k n) := GeneralLinearForms.Proofs₂.AdelicGLUnimodular.continuous_invTranspose₅
    exact hc.comp (continuous_const.mul ct)
  obtain ⟨M, B, hMB⟩ := hB C N
  refine ⟨M, B, fun y t o hy ho ht hT => ?_⟩
  have hu : Uni (wl n * transposeInverse₃ y * wl n) := ((hW (Ad k) n).2.2.2.1 y hy).1
  have h1 : ∃ j, (fun j => (t (Fin.rev j))⁻¹) j = 1 := by
    obtain ⟨j, hj⟩ := ht
    exact ⟨Fin.rev j, by simp [Fin.rev_rev, hj]⟩
  have h2 : ∀ j, ∀ v ∈ T, pv v ((fun j => (t (Fin.rev j))⁻¹) j).val = 1 := by
    intro j v hv
    have e := congrArg (pv v) (Units.inv_mul (t (Fin.rev j)))
    rw [map_mul, map_one, hT (Fin.rev j) v hv, mul_one] at e
    exact e
  have key := hMB _ _ _ hu (wl_mul_tinv_mem_Om hW ho) h1 h2
  rw [← dec hW] at key
  rw [← prod_rev t (fun x => gz N M x.val * Real.exp (-r * ln x))]
  exact key

end GeneralLinearForms.Proofs₂.GaugeUnderDuality
