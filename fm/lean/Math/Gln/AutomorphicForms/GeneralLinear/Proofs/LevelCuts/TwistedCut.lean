import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.DeterminantCharacterValues
import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.LevelAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedLevelCut
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.TestMeasureTypes GeneralLinearForms.Proofs₂.LevelCutLocalIntegral GeneralLinearForms.Proofs₂.ConverseTestMeasure

theorem det_partialScalarDiagonal {R : Type} [CommRing R] (t : Rˣ) {i : ℕ} (hi : i ≤ m) : (blockScalarDiagonal i t : GL (Fin m) R).val.det = t.val ^ i := by
  show (diagonal fun a : Fin m => if a.val < i then t.val else 1).det = _
  rw [det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hi]

theorem det_inv_mul_mul {R : Type} [CommRing R] (o d : GL (Fin m) R) : (o⁻¹ * d * o).val.det = d.val.det := by
  have : GeneralLinearGroup.det (o⁻¹ * d * o) = GeneralLinearGroup.det d := by
    rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  exact congrArg Units.val this

theorem twistedCut_aux_property (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {N : (Ad k)ˣ} (hN : IsModulus₂ S N) {y : G k m} (hy : Near S 0 N y) : IsIntegralAdele₂ (sup 0 y) ∧ pinf (sup 0 y) = 0 := by
  have key : ∀ a b : Fin m, a ≠ b → IsIntegralAdele₂ (y.val a b) ∧ pinf (y.val a b) = 0 := by
    intro a b hab
    refine ⟨fun v => ?_, ?_⟩
    · have := (hy.2.2 v).2 a b
      rw [Matrix.sub_apply, one_apply_ne hab, sub_zero] at this
      exact this.trans (hN.2.1 v)
    · show (glInfiniteComponent y).val a b = 0
      rw [GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near hy]
      exact one_apply_ne hab
  have add : ∀ z w : Ad k, (IsIntegralAdele₂ z ∧ pinf z = 0) → (IsIntegralAdele₂ w ∧ pinf w = 0) → (IsIntegralAdele₂ (z + w) ∧ pinf (z + w) = 0) := fun z w hz hw =>
    ⟨fun v => by rw [map_add]; exact (um hb v _ _).trans (max_le (hz.1 v) (hw.1 v)), by rw [map_add, hz.2, hw.2, add_zero]⟩
  have zero : IsIntegralAdele₂ (0 : Ad k) ∧ pinf (0 : Ad k) = 0 := ⟨fun v => by simp, map_zero _⟩
  unfold sup
  refine Finset.sum_induction _ (fun z : Ad k => IsIntegralAdele₂ z ∧ pinf z = 0) add zero fun a _ => Finset.sum_induction _ (fun z : Ad k => IsIntegralAdele₂ z ∧ pinf z = 0) add zero fun b _ => ?_
  split_ifs with h
  · exact key a b fun e => by subst e; omega
  · exact zero

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → LevelCuts.CongruenceGroupCharacterData := by
  intro B hf k _ _ m S N a χ hDp hq hpar
  have hb := B.bas k
  have cm := B.cmp k m
  obtain ⟨D, hD⟩ := B.dif k
  have lt : ∀ v ∈ S, ‖pv v N.val‖ < 1 := by
    intro v hv
    have e : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    calc ‖pv v N.val‖ = ‖pv v N.val‖ * ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ := by rw [mul_assoc, e, mul_one]
      _ ≤ ‖pv v N.val‖ * ‖pv v D.val‖ * 1 := mul_le_mul_of_nonneg_left (hD.2.1 v) (by positivity)
      _ < 1 := by rw [mul_one]; exact hq.2.2 D hD v hv
  have le2 : ∀ v, ‖pv v (N ^ 2).val‖ ≤ ‖pv v N.val‖ := pow_le hDp.md.2.1 two_ne_zero
  have md2 := isModulus_pow_of_isModulus hDp.md 2
  obtain ⟨X, hX, hcpt, hj⟩ := grp (m := m) B hf lt
  refine ⟨X, hX, ?_⟩
  refine { on := ?_, cpt := hcpt, mul := ?_, abs := ?_, md := ⟨md2, le2⟩, lev := ?_, uni := ?_, ps1 := ?_, par := ?_ }
  · exact fun x hx => ⟨GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near ((hX x).1 hx), ((hX x).1 hx).2.1⟩
  · intro x _ y _
    simp only [map_mul]
  · intro x _
    show ‖conj (χ (GeneralLinearGroup.det x))‖ = 1
    rw [RCLike.norm_conj]
    exact hDp.ch.abs _
  · intro y hy
    have h1 : Near S 0 N y := near_le le2 hy
    refine ⟨(hX y).2 h1, ?_⟩
    show conj (χ (GeneralLinearGroup.det y)) = 1
    rw [hDp.val _ (det_val hb hDp.md lt h1), additiveCharacter_eq_one_of_integral B.psi (fun v => ?_) (by rw [map_mul, infiniteComponent_finitePart hb, zero_mul]), map_one]
    rw [map_mul, component_finitePart₂ hb, norm_mul]
    have h2 := (det_val hb md2 (fun v hv => (le2 v).trans_lt (lt v hv)) hy v).2
    have h3 := hDp.nm.2 v
    rw [Units.val_mul, map_mul, norm_mul] at h3
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · intro y hy hU
    show conj (χ (GeneralLinearGroup.det y)) = psi (sup 0 y)
    have h := twistedCut_aux_property hb hDp.md ((hX y).1 hy)
    rw [uni_det hU, map_one, map_one, additiveCharacter_eq_one_of_integral B.psi h.1 h.2]
  · exact fun z h0 hle _ => additiveCharacter_eq_one_of_integral B.psi (fun v => (hle v).trans (md2.2.1 v)) h0
  · intro u hu i hi him
    obtain ⟨t, c, hc, h1, h2, h3⟩ := par (m := m) B hDp lt u hu i (fun D hD => hpar D hD u hu i hi him)
    refine ⟨t, c, hc, h1, h2, fun o ho => ?_⟩
    have hm := hj u hu o ho (blockScalarDiagonal i t) (kc_dia_of_norm_sub_one_le u i t (norm_nonneg _) h1)
    refine ⟨hm, h3 _ ((hX _).1 hm) (fun v hv => (cm.jF u _).2.2 v hv) ?_⟩
    rw [(cm.jF u _).2.1, det_inv_mul_mul, det_partialScalarDiagonal t him]

end GeneralLinearForms.Proofs₂.TwistedLevelCut
