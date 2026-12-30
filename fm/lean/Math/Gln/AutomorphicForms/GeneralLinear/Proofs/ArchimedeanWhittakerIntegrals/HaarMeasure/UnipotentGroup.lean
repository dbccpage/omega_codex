import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem rk1 (p : UnipotentEntryIndex n) (k : Fin n) (h : p.1.1 < k ∧ k < p.1.2) : rk (⟨(p.1.1, k), h.1⟩ : UnipotentEntryIndex n) < rk p := by
  have h1 : p.1.1.val < k.val := h.1
  have h2 : k.val < p.1.2.val := h.2
  unfold rk; simp only; omega
theorem rk2 (p : UnipotentEntryIndex n) (k : Fin n) (h : p.1.1 < k ∧ k < p.1.2) : rk (⟨(k, p.1.2), h.2⟩ : UnipotentEntryIndex n) < rk p := by
  have h1 : p.1.1.val < k.val := h.1
  have h2 : k.val < p.1.2.val := h.2
  unfold rk; simp only; omega

theorem unipotent_inv_entry_recursion (u : UnipotentEntryIndex n → 𝕜) (p : UnipotentEntryIndex n) :
    (nN u : GL (Fin n) 𝕜)⁻¹.val p.1.1 p.1.2 = -1 * u p + -∑ k, if h : p.1.1 < k ∧ k < p.1.2 then u ⟨(p.1.1, k), h.1⟩ * (nN u : GL (Fin n) 𝕜)⁻¹.val k p.1.2 else 0 := by
  have h := mulL u (nN u)⁻¹ (uni_inv _ (nN_uni u)) p
  rw [mul_inv_cancel, Units.val_one, Matrix.one_apply, if_neg (ne_of_lt p.2)] at h
  linear_combination -h

theorem unipotent_inv_entry_congr_of_rk_lt (d : ℕ) : ∀ u u' : UnipotentEntryIndex n → 𝕜, (∀ q, rk q < d → u q = u' q) → ∀ p : UnipotentEntryIndex n, rk p < d →
    (nN u : GL (Fin n) 𝕜)⁻¹.val p.1.1 p.1.2 = (nN u' : GL (Fin n) 𝕜)⁻¹.val p.1.1 p.1.2 := by
  induction d with
  | zero => intro u u' _ p hp; exact absurd hp (Nat.not_lt_zero _)
  | succ d ih =>
    intro u u' hu p hp
    rw [unipotent_inv_entry_recursion u p, unipotent_inv_entry_recursion u' p, hu p hp]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · have r1 := rk1 p k h
      have r2 := rk2 p k h
      rw [hu _ (by omega)]
      have := ih u u' (fun q hq => hu q (by omega)) ⟨(k, p.1.2), h.2⟩ (by omega)
      simp only at this
      rw [this]
    · rfl

theorem continuous_entry_of_continuous (T : (UnipotentEntryIndex n → 𝕜) → GL (Fin n) 𝕜) (hT : Continuous T) (a b : Fin n) : Continuous fun u => (T u).val a b :=
  (Units.continuous_val.comp hT).matrix_elem a b

theorem main : TriangularShearPreservesHaar → UnipotentCoordinatesHaarInvariant := by
  intro hshr 𝕜 _ _ _ μ hμ n
  refine ⟨fun u => ⟨nN_uni u, cN_nN_cancel u⟩, unipotentOfCoords_coords, nN_cont, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · have key := hshr 𝕜 μ hμ (UnipotentEntryIndex n) rk (fun _ => -1) (fun p u => (nN u : GL (Fin n) 𝕜)⁻¹.val p.1.1 p.1.2 + u p) (fun _ => Or.inr rfl)
      (fun p => ((continuous_entry_of_continuous _ (continuous_inv.comp nN_cont) _ _).add (continuous_apply p)).measurable) (fun p u u' h => by
        rw [unipotent_inv_entry_recursion u p, unipotent_inv_entry_recursion u' p]
        have : ∀ k, (if h : p.1.1 < k ∧ k < p.1.2 then u ⟨(p.1.1, k), h.1⟩ * (nN u : GL (Fin n) 𝕜)⁻¹.val k p.1.2 else 0) =
            if h : p.1.1 < k ∧ k < p.1.2 then u' ⟨(p.1.1, k), h.1⟩ * (nN u' : GL (Fin n) 𝕜)⁻¹.val k p.1.2 else 0 := fun k => by
          split_ifs with hk
          · rw [h _ (rk1 p k hk)]
            have := unipotent_inv_entry_congr_of_rk_lt (rk p) u u' h ⟨(k, p.1.2), hk.2⟩ (rk2 p k hk)
            simp only at this
            rw [this]
          · rfl
        simp_rw [this]; ring)
    have e : (fun u : UnipotentEntryIndex n → 𝕜 => cN (nN u : GL (Fin n) 𝕜)⁻¹) = fun u p => -1 * u p + ((nN u : GL (Fin n) 𝕜)⁻¹.val p.1.1 p.1.2 + u p) := by
      funext u p; unfold cN; ring
    rw [e]; exact key
  · have key := hshr 𝕜 μ hμ (UnipotentEntryIndex n) rk (fun _ => 1) (fun p u => (nN u * y).val p.1.1 p.1.2 - u p) (fun _ => Or.inl rfl)
      (fun p => ((continuous_entry_of_continuous _ (nN_cont.mul continuous_const) _ _).sub (continuous_apply p)).measurable) (fun p u u' h => by
        rw [mulL u y hy p, mulL u' y hy p]
        have : ∀ k, (if h : p.1.1 < k ∧ k < p.1.2 then u ⟨(p.1.1, k), h.1⟩ * y.val k p.1.2 else 0) =
            if h : p.1.1 < k ∧ k < p.1.2 then u' ⟨(p.1.1, k), h.1⟩ * y.val k p.1.2 else 0 := fun k => by
          split_ifs with hk
          · rw [h _ (rk1 p k hk)]
          · rfl
        simp_rw [this]; ring)
    have e : (fun u : UnipotentEntryIndex n → 𝕜 => cN (nN u * y)) = fun u p => 1 * u p + ((nN u * y).val p.1.1 p.1.2 - u p) := by
      funext u p; unfold cN; ring
    rw [e]; exact key
  · have key := hshr 𝕜 μ hμ (UnipotentEntryIndex n) rk (fun _ => 1) (fun p u => (y * nN u).val p.1.1 p.1.2 - u p) (fun _ => Or.inl rfl)
      (fun p => ((continuous_entry_of_continuous _ (continuous_const.mul nN_cont) _ _).sub (continuous_apply p)).measurable) (fun p u u' h => by
        rw [mulR u y hy p, mulR u' y hy p]
        have : ∀ k, (if h : p.1.1 < k ∧ k < p.1.2 then y.val p.1.1 k * u ⟨(k, p.1.2), h.2⟩ else 0) =
            if h : p.1.1 < k ∧ k < p.1.2 then y.val p.1.1 k * u' ⟨(k, p.1.2), h.2⟩ else 0 := fun k => by
          split_ifs with hk
          · rw [h _ (rk2 p k hk)]
          · rfl
        simp_rw [this]; ring)
    have e : (fun u : UnipotentEntryIndex n → 𝕜 => cN (y * nN u)) = fun u p => 1 * u p + ((y * nN u).val p.1.1 p.1.2 - u p) := by
      funext u p; unfold cN; ring
    rw [e]; exact key

end GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure
