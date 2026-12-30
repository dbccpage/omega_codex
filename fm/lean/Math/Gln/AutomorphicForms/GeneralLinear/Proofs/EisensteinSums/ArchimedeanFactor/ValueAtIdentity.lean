import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.CompactBall
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.HolomorphicIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (sec_lat comm_L)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_one₃)
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add uni_uni uni_val)
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni su continuous_superdiagonalEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

section
variable {R : Type} [CommRing R] {n l : ℕ}
theorem sup_uni_eq (Z : Blk n l → R) : sup 0 (uni Z : GL (Fin n) R) = if h : 0 < l ∧ l < n then Z ⟨(⟨l - 1, by omega⟩, ⟨l, h.2⟩), by simp; omega⟩ else 0 := by
  unfold SymmetricFunctions.sup
  have e : ∀ a b : Fin n, (if 0 ≤ a.val ∧ a.val + 1 = b.val then (uni Z : GL (Fin n) R).val a b else 0) = if h : a.val + 1 = l ∧ b.val = l then Z ⟨(a, b), ⟨by show a.val < l; omega, by show l ≤ b.val; omega⟩⟩ else 0 := by
    intro a b
    rw [uni_val, Matrix.add_apply, Matrix.one_apply]
    simp only [blk, of_apply]
    by_cases h1 : a.val + 1 = b.val
    · have h0 : a ≠ b := fun e => by rw [e] at h1; omega
      by_cases h2 : a.val + 1 = l ∧ b.val = l
      · have : a.val < l ∧ l ≤ b.val := by omega
        rw [if_pos ⟨Nat.zero_le _, h1⟩, if_neg h0, dif_pos this, dif_pos h2, zero_add]
      · have : ¬ (a.val < l ∧ l ≤ b.val) := by omega
        rw [if_pos ⟨Nat.zero_le _, h1⟩, if_neg h0, dif_neg this, dif_neg h2, zero_add]
    · have : ¬ (a.val + 1 = l ∧ b.val = l) := by omega
      rw [if_neg (fun e => h1 e.2), dif_neg this]
  simp only [e]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨l - 1, by omega⟩ : Fin n), Finset.sum_eq_single (⟨l, h.2⟩ : Fin n)]
    · rw [dif_pos]; simp; omega
    · intro b _ hb
      rw [dif_neg]; intro e; exact hb (Fin.ext e.2)
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [dif_neg]; intro e; exact ha (Fin.ext (by simp; omega))
    · simp
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [dif_neg]; intro e; exact h ⟨by omega, by have := b.2; omega⟩
end

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem at_one [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hψ : AdditiveCharacterProperties₂ k) (hm : St_mat) (hF : BigCellSectionWellDefined) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (hE : EisensteinWhittakerCoefficientData c S M b W W') (X : Blk (i + l) l → Ad k) (hX : X ∈ AdelicBlockBox S M) :
    UnfoldedWhittakerIntegrand c S M b W W' 0 (jE 1) X = W 1 * W' 1 * (b (pinf ∘ X) * conj (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni (pinf ∘ X) : GL (Fin (i + l)) (EE k)))))) := by
  have hS := hE.toSecD
  have B := hb k
  set L : Blk (i + l) l → Ad k := fun p => X p - infiniteInclusion (pinf (X p)) with hL
  set Xi : Blk (i + l) l → Ad k := fun p => infiniteInclusion (pinf (X p)) with hXi
  have L0 : ∀ p, pinf (L p) = 0 := fun p => by show pinf (X p - infiniteInclusion (pinf (X p))) = 0; rw [map_sub, (B.infiniteEmbeddingComponents _).1, sub_self]
  have Lv : ∀ v p, pv v (L p) = pv v (X p) := fun v p => by show pv v (X p - infiniteInclusion (pinf (X p))) = _; rw [map_sub, (B.infiniteEmbeddingComponents _).2 v, sub_zero]
  have LV : L ∈ AdelicBlockBox S M := fun p v => by rw [Lv]; exact hX p v
  have e1 : X = Xi + L := by funext p; simp only [Pi.add_apply, hXi, hL]; ring
  have j1 : (jE (1 : GL (Fin (i + l)) (EE k)) : G k (i + l)) = 1 := map_one _
  have s1 : sec S M b W W' 0 (wb i l * uni X * jE 1) = W 1 * W' 1 * b (pinf ∘ X) := by
    have : wb i l * uni X * jE 1 = (⟨0, 1, 1, Xi, 1⟩ : BigCellDecomposition₂ k i l).el * uni L := by
      unfold BigCellDecomposition₂.el; simp only
      rw [j1, e1, uni_add, unipotentBlock_zero, blockDiag_one₃]; simp only [one_mul, mul_one, mul_assoc]
    rw [this, sec_lat hb hc hF S M b W W' 0 hS L L0 LV, hF k i l S M b W W' 0 hS _ ⟨fun v _ p => (B.infiniteEmbeddingComponents _).2 v, map_one _, fun v _ => map_one _, fun v => by show gv v 1 ∈ _; rw [map_one]; exact one_mem _⟩]
    unfold BigCellDecomposition₂.vl rho
    simp only
    have l1 : ∀ n : ℕ, lnd (1 : G k n) = 0 := fun n => by have := logNormDet_mul₄ hl (1 : G k n) 1; rw [mul_one] at this; linarith
    have c1 : ∀ v ∈ S, ∀ p, ‖pv v (Xi p)‖ ≤ ‖pv v M.val‖ := fun v _ p => by rw [show pv v (Xi p) = 0 from (B.infiniteEmbeddingComponents _).2 v]; simp
    have c2 : (fun p => pinf (Xi p)) = pinf ∘ X := by funext p; exact (B.infiniteEmbeddingComponents _).1
    rw [if_pos c1, c2, l1, l1]; simp
  have s2 : psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))) = psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni (pinf ∘ X) : GL (Fin (i + l)) (EE k)))) := by
    have a1 : sup 0 (uni X : G k (i + l)) = sup 0 (uni Xi : G k (i + l)) + sup 0 (uni L : G k (i + l)) := by rw [e1, uni_add, (hm _ _).sup 0 _ _ (uni_uni _) (uni_uni _)]
    have a2 : sup 0 (uni Xi : G k (i + l)) = infiniteInclusion (sup 0 (uni (pinf ∘ X) : GL (Fin (i + l)) (EE k))) := by
      rw [sup_uni_eq, sup_uni_eq]; split_ifs
      · rfl
      · exact (map_zero infiniteInclusion).symm
    have a3 : psi (algebraMap k _ c * sup 0 (uni L : G k (i + l))) = 1 := by
      rw [sup_uni_eq]; split_ifs
      · exact hE.psM _ (L0 _) (fun v => LV _ v)
      · rw [mul_zero]; exact hψ.zero
    rw [a1, mul_add, hψ.add, a3, mul_one, a2]
  unfold UnfoldedWhittakerIntegrand
  rw [s1, s2]; ring

end GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
