import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.LocalIwasawaRule

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem comp_inf (hm : MatApi (Ad k) n) (g : G k n) : pinf ∘ lastRow₄ g = lastRow₄ (glInfiniteComponent g) := ((hm.map _ pinf).2.2.2 g).1.symm

theorem comp_v (hm : MatApi (Ad k) n) (w : Pl k) (g : G k n) (i : Fin n) : pv w (lastRow₄ g i) = lastRow₄ (gv w g) i :=
  (congrFun ((hm.map _ (pv w)).2.2.2 g).1 i).symm

theorem pinf_comp_lrow_jFin_mul (hm : MatApi (Ad k) n) (hc : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (g : G k n) :
    pinf ∘ lastRow₄ (finitePlaceEmbedding v x * g) = pinf ∘ lastRow₄ g := by
  rw [comp_inf hm, comp_inf hm, map_mul, (hc.jF v x).1, one_mul]

theorem cut_iff (M : (Ad k)ˣ) (x : Fin n → Ad k) : cut M x ↔ ∀ w i, ‖pv w ((M⁻¹).val * (x i - lastRow₄ 1 i))‖ ≤ 1 :=
  ⟨fun h w i => h i w, fun h i w => h w i⟩

theorem loc (hb : AdeleComponentProperties k) (hn : 0 < n) (v : Pl k) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1) (x : Fin n → Ad k) :
    (∀ i, ‖pv v ((M⁻¹).val * (x i - lastRow₄ 1 i))‖ ≤ 1) ↔ ∀ i, ‖pv v (x i)‖ ≤ 1 := by
  have hM' : ‖pv v (M⁻¹).val‖ = 1 := by
    have h1 : pv v M.val * pv v (M⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h2 := congrArg norm h1
    rwa [norm_mul, hM, one_mul, norm_one] at h2
  have he : ∀ i : Fin n, ‖pv v (lastRow₄ (1 : G k n) i)‖ ≤ 1 := by
    intro i
    rw [lastRow_eq_val_pred hn]
    show ‖pv v ((1 : Matrix (Fin n) (Fin n) (Ad k)) _ i)‖ ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine forall_congr' fun i => ?_
  rw [map_mul, norm_mul, hM', one_mul, map_sub]
  constructor
  · intro h
    have := ((hb.nrm v (pv v (x i) - pv v (lastRow₄ 1 i))).2.2 (pv v (lastRow₄ 1 i))).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le h (he i))
  · intro h
    have := ((hb.nrm v (pv v (x i))).2.2 (-pv v (lastRow₄ 1 i))).2
    rw [← sub_eq_add_neg, norm_neg] at this
    exact this.trans (max_le h (he i))

theorem zp (Q : ℝ) (hQ : 1 < Q) (l : ℤ) : (Q⁻¹) ^ l ≤ 1 ↔ 0 ≤ l := by
  rw [_root_.inv_zpow', zpow_le_one_iff_right₀ hQ]; omega

theorem cut_j (hb : AdeleComponentProperties k) (hm : MatApi (Ad k) n) (hc : AdelicGLComponentProperties k n) (hn : 0 < n) (v : Pl k) (hq : 1 < q v)
    (ϖ : (v.adicCompletion k)ˣ) (hU : Unif v ϖ) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1) (l : Fin n → ℤ) (g : G k n)
    (hK : gv v g ∈ KO v n) :
    cut M (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) ↔ 0 ≤ lastEntry l ∧ cut M (lastRow₄ g) := by
  have hw : ∀ w, w ≠ v → ∀ i, pv w (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) i) = pv w (lastRow₄ g i) := by
    intro w h i
    rw [comp_v hm, comp_v hm, map_mul, (hc.jF v _).2.2 w h, one_mul]
  have hv : ∀ i, pv v (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) i) = (ϖ ^ lastEntry l : (v.adicCompletion k)ˣ).val * lastRow₄ (gv v g) i := by
    intro i
    rw [comp_v hm, map_mul, (hc.jF v _).2.1, lastRow_diagonal_mul hn, last_eq_apply_pred hn]
  have hk := (hc.ko v _).1 hK
  have hg : ∀ i, ‖pv v (lastRow₄ g i)‖ ≤ 1 := by
    intro i; rw [comp_v hm, lastRow_eq_val_pred hn]; exact (hk _ i).1
  have hnorm : ‖(ϖ ^ lastEntry l : (v.adicCompletion k)ˣ).val‖ = ((q v)⁻¹) ^ lastEntry l := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif hb v ϖ hU]
  have hloc : (∀ i, ‖pv v (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) i)‖ ≤ 1) ↔ 0 ≤ lastEntry l := by
    rw [← zp (q v) hq, ← hnorm]
    constructor
    · intro h
      have e : (ϖ ^ lastEntry l : (v.adicCompletion k)ˣ).val =
          ∑ i, (ϖ ^ lastEntry l : (v.adicCompletion k)ˣ).val * lastRow₄ (gv v g) i * (gv v g).inv i ⟨n - 1, by omega⟩ := by
        have h1 : ((gv v g).val * (gv v g).inv) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
          rw [(gv v g).val_inv, Matrix.one_apply_eq]
        rw [Matrix.mul_apply] at h1
        simp only [mul_assoc]
        rw [← Finset.mul_sum, lastRow_eq_val_pred hn, h1, mul_one]
      rw [e]
      refine sum_le hb v _ _ 1 zero_le_one fun i _ => ?_
      rw [norm_mul, ← hv]
      exact mul_le_one₀ (h i) (norm_nonneg _) (hk i _).2
    · intro h i
      rw [hv, norm_mul, lastRow_eq_val_pred hn]
      exact mul_le_one₀ h (norm_nonneg _) (hk _ i).1
  rw [cut_iff, cut_iff]
  constructor
  · intro h
    refine ⟨hloc.1 ((loc hb hn v M hM _).1 (h v)), fun w i => ?_⟩
    by_cases e : w = v
    · subst e; exact (loc hb hn w M hM _).2 hg i
    · have := h w i
      rw [map_mul, map_sub, hw w e] at this
      rwa [map_mul, map_sub]
  · rintro ⟨h0, h⟩ w i
    by_cases e : w = v
    · subst e; exact (loc hb hn w M hM _).2 (hloc.2 h0) i
    · have := h w i
      rw [map_mul, map_sub] at this
      rwa [map_mul, map_sub, hw w e]

theorem wt_j [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hm : MatApi (Ad k) n) (hc : AdelicGLComponentProperties k n) (hn : 0 < n) (v : Pl k) (hq : 1 < q v)
    (ϖ : (v.adicCompletion k)ˣ) (hU : Unif v ϖ) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1) (F : (Fin n → EE k) → ℝ)
    (l : Fin n → ℤ) (g : G k n) (hK : gv v g ∈ KO v n) :
    wt M F (lastRow₄ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) = if 0 ≤ lastEntry l then wt M F (lastRow₄ g) else 0 := by
  unfold wt
  rw [pinf_comp_lrow_jFin_mul hm hc]
  by_cases h0 : 0 ≤ lastEntry l
  · rw [if_pos h0]
    exact if_congr ((cut_j hb hm hc hn v hq ϖ hU M hM l g hK).trans (and_iff_right h0)) rfl rfl
  · rw [if_neg h0, if_neg]
    intro h; exact h0 ((cut_j hb hm hc hn v hq ϖ hU M hM l g hK).1 h).1

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
