import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.InverseEntryBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (unit_near det_near nrm_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem small (hb : St_bas) (hq : NumberFieldPlaces.St_q1) (t : v.adicCompletion k) (t0 : t ≠ 0) : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ < 1 ∧ ‖t'‖ ≤ ‖t‖ := by
  by_cases h : ‖t‖ < 1
  · exact ⟨t, t0, h, le_rfl⟩
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  have h2 := (((hb k).nrm v _).2.1 1).1 h1
  rw [_root_.zpow_neg, zpow_one] at h2
  have h3 : ‖((π : k) : v.adicCompletion k)‖ < 1 := by
    rw [h2]; exact inv_lt_one_of_one_lt₀ (by linarith [(hq k).1 v])
  exact ⟨_, h0, h3, h3.le.trans (not_lt.1 h)⟩

theorem shift (hb : AdeleComponentProperties k) (t' : v.adicCompletion k) (t0 : t' ≠ 0) (ht : ‖t'‖ < 1) (x w : Mx n (v.adicCompletion k)) (c δ : ℝ) (c1 : 1 ≤ c)
    (hx : ∀ a b, ‖x a b‖ ≤ c) (hu : IsUnit (of x)) (δ0 : 0 ≤ δ) (hw : ∀ a b, ‖w a b‖ ≤ δ) (hδ : ‖(of x).det‖⁻¹ * c ^ n * δ ≤ ‖t'‖) :
    ∃ hu' : IsUnit (of (x + w)), (∃ κ ∈ PrincipalCongruenceSubgroup₉ v n t', hu'.unit = hu.unit * κ) ∧ ‖(of (x + w)).det‖ = ‖(of x).det‖ := by
  have hm : ∀ a b, ‖(fun a b => (1 + hu.unit⁻¹.val * of w) a b : Mx n (v.adicCompletion k)) a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ ‖t'‖ := fun a b => by
    show ‖(1 + hu.unit⁻¹.val * of w) a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ _
    rw [Matrix.add_apply, add_sub_cancel_left]
    refine (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_mul_entry_le₃ hb v _ _ (by positivity) δ0 (fun a b => inv_le hu.unit c1 hx a b) hw a b).trans hδ
  have hk := unit_near hb v t' t0 ht _ hm
  have mem : hk.unit ∈ PrincipalCongruenceSubgroup₉ v n t' := (ball_kl hb v _ ht hk.unit).1 ((norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 hm)
  have e : of (x + w) = (hu.unit * hk.unit).val := by
    have e1 : hk.unit.val = 1 + hu.unit⁻¹.val * of w := rfl
    have e2 : hu.unit.val = of x := rfl
    rw [Units.val_mul, e1, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, e2]; rfl
  have hu' : IsUnit (of (x + w)) := by rw [e]; exact Units.isUnit _
  refine ⟨hu', ⟨hk.unit, mem, Units.ext e⟩, ?_⟩
  have e3 : (hu.unit * hk.unit).val.det = (of x).det * (of (fun a b => (1 + hu.unit⁻¹.val * of w) a b : Mx n (v.adicCompletion k))).det := by
    rw [Units.val_mul, Matrix.det_mul]; rfl
  rw [e, e3, norm_mul, nrm_one _ ((det_near hb v t' t0 ht.le _ hm).trans_lt ht), mul_one]

theorem unit_of (x : Mx n (v.adicCompletion k)) {ρ : ℝ} (hρ : 0 < ρ) (h : ‖(of x).det‖ = ρ) : IsUnit (of x) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 => by rw [h0, norm_zero] at h; exact hρ.ne h)

theorem cut_eq (hb : AdeleComponentProperties k) (e : ℤ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (x) : restrictToDetValuation e Ψ x = if ‖(of x).det‖ = q v ^ (-e) then Ψ x else 0 := by
  unfold restrictToDetValuation
  exact if_congr ((hb.nrm v _).2.1 e) rfl rfl

theorem ginv (hb : AdeleComponentProperties k) (t t' : v.adicCompletion k) (t0 : t' ≠ 0) (ht : ‖t'‖ < 1) (htt : ‖t'‖ ≤ ‖t‖) (e : ℤ) (hq : 0 < q v) (Ψ : Mx n (v.adicCompletion k) → ℂ)
    (c δ : ℝ) (c1 : 1 ≤ c) (δ0 : 0 ≤ δ) (hδ : (q v ^ (-e))⁻¹ * c ^ n * δ ≤ ‖t'‖) (h1 : ∀ x w, ‖w‖ ≤ δ → Ψ (x + w) = Ψ x) (h2 : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ c)
    {H : Type} [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (hΦ : HasLevelAlong v j t Φ) (g : H) (x w : Mx n (v.adicCompletion k)) (hw : ‖w‖ ≤ δ) :
    ex0 (fun y => Φ (g * j y)) (x + w) * restrictToDetValuation e Ψ (x + w) = ex0 (fun y => Φ (g * j y)) x * restrictToDetValuation e Ψ x := by
  have c0 : 0 ≤ c := by linarith
  have hρ : 0 < q v ^ (-e) := zpow_pos hq _
  rw [cut_eq hb, cut_eq hb, h1 x w hw]
  by_cases h0 : Ψ x = 0
  · simp [h0]
  have hx := (norm_matrix_le_iff_entries _ _ c0).1 (h2 x h0)
  have hxw := (norm_matrix_le_iff_entries _ _ c0).1 (h2 (x + w) (by rw [h1 x w hw]; exact h0))
  have hw' := (norm_matrix_le_iff_entries _ _ δ0).1 hw
  by_cases hd : ‖(of x).det‖ = q v ^ (-e)
  · obtain ⟨hu', ⟨κ, hκ, e1⟩, e2⟩ := shift hb t' t0 ht x w c δ c1 hx (unit_of x hρ hd) δ0 hw' (by rw [hd]; exact hδ)
    rw [e2]
    congr 1
    unfold ex0
    rw [dif_pos hu', dif_pos (unit_of x hρ hd), e1]
    show Φ (g * j (_ * κ)) = Φ (g * j _)
    rw [map_mul, ← mul_assoc]
    exact hΦ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans htt⟩ _
  · rw [if_neg hd, if_neg, mul_zero, mul_zero]
    intro hd'
    obtain ⟨_, _, e2⟩ := shift hb t' t0 ht (x + w) (-w) c δ c1 hxw (unit_of _ hρ hd') δ0 (fun a b => by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hw' a b) (by rw [hd']; exact hδ)
    rw [add_neg_cancel_right] at e2
    exact hd (e2.trans hd')

end GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
