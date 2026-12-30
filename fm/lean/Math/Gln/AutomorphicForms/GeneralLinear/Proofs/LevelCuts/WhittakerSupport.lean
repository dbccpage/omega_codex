import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.LocalTorusSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelWhittakerSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem chainQ (v : Fin (m + 1) → ℝ) (E : ℝ) (hE : 0 ≤ E) (h0 : v 0 = 1) (hs : ∀ (a : Fin (m + 1)) (h : a.val + 1 < m + 1), v a ≤ E * v ⟨a.val + 1, h⟩) :
    ∀ j (hj : j < m + 1), 1 ≤ E ^ j * v ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero => intro hj; rw [pow_zero, one_mul]; exact h0.ge
  | succ j ih =>
    intro hj
    calc 1 ≤ E ^ j * v ⟨j, by omega⟩ := ih (by omega)
      _ ≤ E ^ j * (E * v ⟨j + 1, hj⟩) := mul_le_mul_of_nonneg_left (hs ⟨j, by omega⟩ hj) (pow_nonneg hE j)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem gauss (m : ℕ) : (∑ j : Fin m, (m - j.val)) * 2 = m * (m + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => m - j) m]
  have : ∑ j ∈ Finset.range m, (m - j) = ∑ j ∈ Finset.range (m + 1), j := by
    rw [Finset.sum_range_succ', add_zero, ← Finset.sum_range_reflect (fun j => j + 1) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    omega
  rw [this, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

theorem component_det_eq_det_component (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl
theorem infiniteComponent_det (g : G k n) : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem locDet (B : St_base) (u : Pl k) (μ d : ℝ) (h0 : 0 < μ) (hd : μ * d < 1) (g y κ : GL (Fin m) (u.adicCompletion k)) (t : Fin m → (u.adicCompletion k)ˣ) (hy : Uni y) (hκ : κ ∈ KO u m)
    (hh : g = y * dg t * κ) (hr : ∀ i : Fin (m + 1), i.val + 1 < m + 1 → ‖(rt (tp t) i).val‖ * μ ≤ d) :
    Real.log ‖g.val.det‖ ≤ -(m * (m + 1)) * Real.log μ := by
  have Mt := B.mat (u.adicCompletion k) m
  have hE : 0 < (μ ^ 2)⁻¹ := inv_pos.2 (pow_pos h0 2)
  have vp : ∀ a, 0 < ‖(tp t a).val‖ := fun a => norm_pos_iff.2 (tp t a).ne_zero
  have c := chainQ (fun a => ‖(tp t a).val‖) (μ ^ 2)⁻¹ hE.le (by show ‖(tp t 0).val‖ = 1; rw [tp0 t rfl, Units.val_one, norm_one]) (fun a h => by
    have r1 := hr a h
    have r2 : ‖(rt (tp t) a).val‖ = ‖(tp t a).val‖ / ‖(tp t ⟨a.val + 1, h⟩).val‖ := by
      unfold rt; rw [dif_pos h, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]; rfl
    have r3 : ‖(rt (tp t) a).val‖ ≤ (μ ^ 2)⁻¹ := by
      have r4 : 0 ≤ ‖(rt (tp t) a).val‖ := norm_nonneg _
      rw [le_inv_comm₀ (norm_pos_iff.2 (rt (tp t) a).ne_zero) (pow_pos h0 2), le_inv_comm₀ (pow_pos h0 2) (norm_pos_iff.2 (rt (tp t) a).ne_zero)]
      rw [← one_div, le_div_iff₀ (pow_pos h0 2)]
      nlinarith
    show ‖(tp t a).val‖ ≤ (μ ^ 2)⁻¹ * ‖(tp t ⟨a.val + 1, h⟩).val‖
    rw [r2, div_le_iff₀ (vp _)] at r3
    exact r3)
  have tj : ∀ j : Fin m, ‖(t j).val‖ ≤ (μ ^ 2)⁻¹ ^ (m - j.val) := fun j => by
    have c1 := c (m - j.val) (by omega)
    have e : tp t ⟨m - j.val, by omega⟩ = (t j)⁻¹ := by
      rw [tp1 t (by show m - j.val ≠ 0; omega)]
      congr 2
      apply Fin.ext
      show m - (m - j.val) = j.val
      omega
    rw [e, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 (t j).ne_zero), one_mul] at c1
    exact c1
  have e1 : ‖g.val.det‖ = ∏ j, ‖(t j).val‖ := by
    have : GeneralLinearGroup.det g = (∏ j, t j) * GeneralLinearGroup.det κ := by
      rw [hh, map_mul, map_mul, (Mt.z0 y).2.2.2.2.2.2 hy, one_mul, Mt.dg.2.1]
    rw [← Matrix.GeneralLinearGroup.val_det_apply, this, Units.val_mul, norm_mul, Matrix.GeneralLinearGroup.val_det_apply, CayleyDeterminantNorm.norm_det_eq_one_of_mem_maximalCompact₅ hκ, mul_one,
      Units.coe_prod, norm_prod]
  have e2 : ‖g.val.det‖ ≤ (μ ^ (m * (m + 1)))⁻¹ := by
    rw [e1, ← gauss m, mul_comm _ 2, pow_mul, ← inv_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => tj j
  have e3 : 0 < ‖g.val.det‖ := by rw [e1]; exact Finset.prod_pos fun j _ => norm_pos_iff.2 (t j).ne_zero
  calc _ ≤ Real.log (μ ^ (m * (m + 1)))⁻¹ := Real.log_le_log e3 e2
    _ = _ := by rw [Real.log_inv, Real.log_pow]; push_cast; ring

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → LevelCuts.St_sup := by
  intro _ B _ hiw hlv k _ _ m S M P h hD hT hL hh ne
  obtain ⟨D₀, hD₀⟩ := B.dif k
  obtain ⟨δ, ϖ, hlvs⟩ := hlv k
  have hf := CongruenceNeighbourhoods.main B
  have lt : ∀ v ∈ S, ‖pv v M.val‖ < 1 := fun v hv => by
    have h1 := hD.2.2 D₀ hD₀ v hv
    have h2 : ‖pv v (D₀⁻¹).val‖ ≤ 1 := hD₀.2.1 v
    have h3 : ‖pv v D₀.val‖ * ‖pv v (D₀⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    have h4 : 0 ≤ ‖pv v M.val‖ := norm_nonneg _
    have h5 : 0 ≤ ‖pv v D₀.val‖ := norm_nonneg _
    nlinarith
  have loc : ∀ u ∈ S, Real.log ‖pv u (GeneralLinearGroup.det h).val‖ ≤ -(m * (m + 1)) * Real.log ‖pv u M.val‖ := by
    intro u hu
    obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := hiw k u m (ϖ u) (hlvs u).2 (gv u h)
    rw [component_det_eq_det_component]
    exact locDet B u _ ‖pv u D₀.val‖ (norm_pos_iff.2 (M.isUnit.map (pv u)).ne_zero) (hD.2.2 D₀ hD₀ u hu) _ y x _ hy hx e
      fun i hi => localQ B hf hu (lt u hu) D₀ hD₀ hT hL h y _ x hy hx e ne i hi
  unfold lnd
  rw [(B.ln k).fin _ S (by rw [infiniteComponent_det, hh.1]; simp) (fun v hv => by rw [component_det_eq_det_component, hh.2 v (by simpa using hv)]; simp),
    (B.ln k).fin M S hD.2.1.1 (fun v hv => hD.2.1.2.2 v (by simpa using hv)), Finset.mul_sum]
  exact Finset.sum_le_sum loc

end GeneralLinearForms.Proofs₂.LevelWhittakerSupport
