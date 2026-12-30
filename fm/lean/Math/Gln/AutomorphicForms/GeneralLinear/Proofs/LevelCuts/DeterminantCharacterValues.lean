import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelCuts.AdditiveCharacterIntegers
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.ProductDatum
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.ProductDichotomy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedLevelCut
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.TestMeasureTypes

theorem grp (B : St_base) (hf : St_f1) {S : Finset (Pl k)} {N : (Ad k)ˣ} (lt : ∀ v ∈ S, ‖pv v N.val‖ < 1) :
    ∃ X : Subgroup (G k m), (∀ x, x ∈ X ↔ Near S 0 N x) ∧ IsCompact (X : Set (G k m)) ∧
      ∀ u ∈ S, ∀ o ∈ KO u m, ∀ x, IsCongruentOneWithin u ‖pv u N.val‖ x → finitePlaceEmbedding u (o⁻¹ * x * o) ∈ X := by
  have c := B.cmp k m
  have ex : ∀ u : Pl k, ∃ J : Subgroup (GL (Fin m) (u.adicCompletion k)), IsCompact (J : Set (GL (Fin m) (u.adicCompletion k))) ∧
      (u ∈ S → (∀ x, x ∈ J ↔ IsCongruentOneWithin u ‖pv u N.val‖ x) ∧ J ≤ KO u m ∧ ∀ o ∈ KO u m, ∀ x ∈ J, o * x * o⁻¹ ∈ J) := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨J, h1, h2, h3, h4, _⟩ := (hf k u m).2.2 ‖pv u N.val‖ (norm_pos_iff.2 (N.isUnit.map (pv u)).ne_zero) (lt u hu)
      exact ⟨J, (hf k u m).2.1.of_isClosed_subset (J.isClosed_of_isOpen h2) h3, fun _ => ⟨h1, h3, h4⟩⟩
    · exact ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, fun h => absurd h hu⟩
  choose J hJc hJ using ex
  refine ⟨XX S J, fun x => ⟨fun h => ?_, fun h => ?_⟩, isCompact_XX B hJc, fun u hu o ho x hx => ?_⟩
  · refine ⟨by simp [h.1.1], h.1.2, fun v => ?_⟩
    by_cases hv : v ∈ S
    · exact ⟨(hJ v hv).2.1 (h.2 v hv), ((hJ v hv).1 _).1 (h.2 v hv)⟩
    · rw [h.1.2 v (by simpa using hv)]
      exact ⟨one_mem _, fun a b => by simp⟩
  · exact ⟨⟨GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near h, h.2.1⟩, fun u hu => ((hJ u hu).1 _).2 (h.2.2 u).2⟩
  · refine ⟨⟨(c.jF u _).1, fun v hv => (c.jF u _).2.2 v fun e => hv (by subst e; simpa using hu)⟩, fun w hw => ?_⟩
    by_cases e : w = u
    · subst e
      rw [(c.jF w _).2.1]
      have := (hJ w hw).2.2 o⁻¹ (inv_mem ho) x (((hJ w hw).1 x).2 hx)
      rwa [inv_inv] at this
    · rw [(c.jF u _).2.2 w e]; exact one_mem _

theorem par (B : St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hDp : MatrixZetaIntegrals.TwistingDatum S N a χ) (lt : ∀ v ∈ S, ‖pv v N.val‖ < 1)
    (u : Pl k) (hu : u ∈ S) (i : ℕ) (hi : ∀ D, IsDif D → ‖pv u N.val‖ * ‖pv u D.val‖ < ‖(i : u.adicCompletion k)‖) :
    ∃ (t : (u.adicCompletion k)ˣ) (c : ℂ), c ≠ 1 ∧ ‖t.val - 1‖ ≤ ‖pv u N.val‖ ∧ ‖t.val - 1‖ < 1 ∧
      ∀ g : G k m, Near S 0 N g → (∀ v ≠ u, gv v g = 1) → (gv u g).val.det = t.val ^ i → conj (χ (GeneralLinearGroup.det g)) = c := by
  have hb := B.bas k
  obtain ⟨D, hD⟩ := B.dif k
  have hi := hi D hD
  have nN : pv u N.val ≠ 0 := (N.isUnit.map (pv u)).ne_zero
  have nD : pv u D.val ≠ 0 := (D.isUnit.map (pv u)).ne_zero
  have ea : ‖pv u a.val‖ * ‖pv u N.val‖ ^ 2 = 1 := by
    have := hDp.nm.2 u
    rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] at this
  have pD : 0 < ‖pv u D.val‖ := norm_pos_iff.2 nD
  have hy : ¬ ‖(pv u D.val)⁻¹ * (pv u a.val * i * pv u N.val)‖ ≤ 1 := by
    intro h
    rw [norm_mul, norm_mul, norm_mul, norm_inv] at h
    have e : ‖(i : u.adicCompletion k)‖ = ‖pv u D.val‖ * (‖pv u D.val‖⁻¹ * (‖pv u a.val‖ * ‖(i : u.adicCompletion k)‖ * ‖pv u N.val‖)) * ‖pv u N.val‖ := by
      rw [mul_inv_cancel_left₀ pD.ne']
      calc _ = (‖pv u a.val‖ * ‖pv u N.val‖ ^ 2) * ‖(i : u.adicCompletion k)‖ := by rw [ea, one_mul]
        _ = _ := by ring
    have : ‖(i : u.adicCompletion k)‖ ≤ ‖pv u D.val‖ * 1 * ‖pv u N.val‖ := by
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pD.le) (norm_nonneg _)
    linarith
  rw [← hD.2.2 u] at hy
  push Not at hy
  obtain ⟨x0, hx0, hne⟩ := hy
  rw [mul_ev hb, show pv u D.val * ((pv u D.val)⁻¹ * (pv u a.val * i * pv u N.val) * x0) = pv u a.val * i * (pv u N.val * x0) by
    rw [mul_assoc, mul_inv_cancel_left₀ nD]; ring] at hne
  have hx : ‖pv u N.val * x0‖ ≤ ‖pv u N.val‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx0
  have hx1 : ‖pv u N.val * x0‖ < 1 := lt_of_le_of_lt hx (lt u hu)
  have nt : 1 + pv u N.val * x0 ≠ 0 := fun e => by
    have : pv u N.val * x0 = -1 := by linear_combination e
    rw [this, norm_neg, norm_one] at hx1
    exact lt_irrefl _ hx1
  have et : (Units.mk0 _ nt).val - 1 = pv u N.val * x0 := by simp
  refine ⟨Units.mk0 _ nt, conj (psi (ev u (pv u a.val * i * (pv u N.val * x0)))), fun h => hne ?_, by rw [et]; exact hx, by rw [et]; exact hx1, fun g hg h1 h2 => ?_⟩
  · have := congrArg conj h
    simpa using this
  · congr 1
    rw [hDp.val _ (det_val hb hDp.md lt hg)]
    obtain ⟨r, hr, er⟩ := binom hb u hx1.le i
    have e : MatrixZetaIntegrals.fn a.val * ((GeneralLinearGroup.det g).val - 1) = ev u (pv u a.val * i * (pv u N.val * x0) + pv u a.val * (pv u N.val * x0) ^ 2 * r) := by
      refine hb.ext _ _ ?_ fun w => ?_
      · rw [map_mul, infiniteComponent_finitePart hb, zero_mul, (hb.ev u _).1]
      · by_cases e : w = u
        · subst e
          rw [map_mul, component_finitePart₂ hb, map_sub, map_one, component_det, h2, (hb.ev w _).2.1]
          show _ * ((1 + pv w N.val * x0) ^ i - 1) = _
          rw [er]; ring
        · rw [map_mul, map_sub, map_one, component_det, h1 w e, (hb.ev u _).2.2 w e]; simp
    rw [e, ev_add hb, (B.psi k).1, psi_ev hb B.psi u (x := pv u a.val * (pv u N.val * x0) ^ 2 * r), mul_one]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, mul_pow, ← mul_assoc, ea, one_mul]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx0) (norm_nonneg _) hr

end GeneralLinearForms.Proofs₂.TwistedLevelCut
