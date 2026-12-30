import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.ProductInequalities
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.BlockDecomposition.SingleBlock
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.SignConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.Products
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.PolynomialIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem one_ent (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp

theorem bnS (r : ℕ) : HasEntriesBoundedBy 1 (sg n ^ r : GL (Fin n) 𝕜) := by
  rw [GeneralLinearForms.Proofs₂.CyclicShiftConjugation.cyclicShift_pow_eq_permMatrix]
  intro a b
  exact ⟨one_ent _ _, one_ent _ _⟩

theorem bnU (hr : r ≤ n) (o : GL (Fin r) 𝕜) (ho : HasEntriesBoundedBy 1 o) : HasEntriesBoundedBy 1 (up hr o) := by
  have key : ∀ (x : GL (Fin r) 𝕜), (∀ a b, ‖x.val a b‖ ≤ 1) → ∀ a b, ‖(up hr x).val a b‖ ≤ 1 := fun x hx a b => by
    rw [GeneralLinearForms.Proofs₂.BlockEquivariance.upperLeftEmbedding_val_apply₂]
    split_ifs <;> simp [hx]
  intro a b
  refine ⟨key o (fun a b => (ho a b).1) a b, ?_⟩
  have e : (up hr o).inv = (up hr o⁻¹).val := by rw [map_inv]; rfl
  rw [e]
  exact key o⁻¹ (fun a b => (ho a b).2) a b

theorem fact (hr : r ≤ n) (t : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (Y : Fin r → Fin (n - r - 1) → 𝕜) (g : GL (Fin n) 𝕜) :
    sg n ^ r * hY (dg t * o) Y * g = (sg n ^ r * hY (dg t) Y * (sg n ^ r)⁻¹) * (sg n ^ r * (up hr o * g)) := by
  rw [GeneralLinearForms.Proofs₂.BlockEquivariance.hA hr (dg t * o), GeneralLinearForms.Proofs₂.BlockEquivariance.hA hr (dg t), map_mul]
  group

theorem norm_eq_norm_ratio_mul_norm_succ (τ : Fin n → 𝕜ˣ) (i j : Fin n) (h : i.val + 1 = j.val) : ‖(τ i).val‖ = ‖(rt τ i).val‖ * ‖(τ j).val‖ := by
  have hj : i.val + 1 < n := h ▸ j.2
  have e : (⟨i.val + 1, hj⟩ : Fin n) = j := Fin.ext h
  unfold rt
  rw [dif_pos hj, e, ← norm_mul, ← Units.val_mul, inv_mul_cancel_right]

theorem one_le_height₇ (t : Fin r → 𝕜ˣ) : 1 ≤ hgt t := by
  unfold hgt
  refine one_le_prod_of_forall_one_le _ fun j => ?_
  rcases le_total 1 ‖(t j).val‖ with h | h
  · exact h.trans (le_max_left _ _)
  · exact (one_le_inv₀ (norm_pos_iff.mpr (t j).ne_zero)).mpr h |>.trans (le_max_right _ _)

theorem p2h (t : Fin r → 𝕜ˣ) : ∏ i, (1 + ‖(t i).val‖) ≤ 2 ^ r * hgt t := by
  unfold hgt
  have : (2 : ℝ) ^ r = ∏ _i : Fin r, (2 : ℝ) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h1 : ‖(t i).val‖ ≤ max ‖(t i).val‖ ‖(t i).val‖⁻¹ := le_max_left _ _
  have h2 : 1 ≤ max ‖(t i).val‖ ‖(t i).val‖⁻¹ := by
    rcases le_total 1 ‖(t i).val‖ with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ (norm_pos_iff.mpr (t i).ne_zero)).mpr h |>.trans (le_max_right _ _)
  linarith

end GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay
