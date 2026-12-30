import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalSections.FactorSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem replace_component_self (hb : AdeleComponentProperties k) (hc : ∀ n, AdelicGLComponentProperties k n) (D : BigCellDecomposition₂ k i 1) (u : Blk (i + 1) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k))
    (x : Blk (i + 1) 1 → v.adicCompletion k) : gv v (repl v D u a d x).a = a ∧ gv v (repl v D u a d x).d = d ∧ pv v ∘ (repl v D u a d x).x = x := by
  refine ⟨?_, ?_, funext fun p => ?_⟩
  · show gv v (off v D.a * finitePlaceEmbedding v a) = a
    rw [map_mul, off_v (hc _), ((hc _).jF v _).2.1, one_mul]
  · show gv v (off v D.d * finitePlaceEmbedding v d) = d
    rw [map_mul, off_v (hc _), ((hc _).jF v _).2.1, one_mul]
  · show pv v (adeleAwayFromPlace v (D.x p) + ev v (x p)) = _
    rw [map_add, component_offPlace_self hb, (hb.ev v _).2.1, zero_add]

theorem core (hb : AdeleComponentProperties k) (hc : ∀ n, AdelicGLComponentProperties k n) (hl : AllIdeleLogNormProperties) (hU : BigCellFactorsUnique) (hF : BigCellSectionWellDefined) {S : Finset (Pl k)} (hv : v ∈ S) (M : (Ad k)ˣ) (b : (Blk (i + 1) 1 → EE k) → ℝ)
    {W : G k i → ℂ} (hS : SecD S M b W constOneGLOne) {w : GL (Fin i) (v.adicCompletion k) → ℂ} {κ : G k i → ℂ} (hW : ∀ h, W h = w (gv v h) * κ h) (hκ : ∀ x h, κ (h * finitePlaceEmbedding v x) = κ h) (z : ℂ) :
    ∃ s' : G k (i + 1) → ℂ, (∀ x h, s' (h * finitePlaceEmbedding v x) = s' h) ∧ ∀ h, sec S M b W constOneGLOne z h = sv v i w z (pv v M.val) (gv v h) * s' h := by
  by_cases hw : ∀ a, w a = 0
  · refine ⟨fun _ => 0, fun _ _ => rfl, fun h => ?_⟩
    rw [mul_zero]; unfold sec
    split_ifs with hh
    · unfold BigCellDecomposition₂.vl; rw [hW, hw]; simp
    · rfl
  push Not at hw
  obtain ⟨a₀, ha₀⟩ := hw
  have K0 : ∀ D : BigCellDecomposition₂ k i 1, D.IsAdaptedToPlaces S → sec S M b W constOneGLOne z D.el = sv v i w z (pv v M.val) (gv v D.el) * FactorAwayFromPlace v S M b κ z D := fun D hD => by
    rw [hF k i 1 S M b W constOneGLOne z hS D hD, vl_eq_localSectionFactor_mul_Ef hb hc hl hv M b hW, component_decomposition_element D (hD.2.2.1 v hv), sv_cel_eq_localSectionFactor hU]
  have K1 : ∀ D : BigCellDecomposition₂ k i 1, D.IsAdaptedToPlaces S → ∀ u a d x, sec S M b W constOneGLOne z (D.el * finitePlaceEmbedding v ((gv v D.el)⁻¹ * cell₃ u a d x)) = localSectionFactor w z (pv v M.val) a d x * FactorAwayFromPlace v S M b κ z D := fun D hD u a d x => by
    obtain ⟨e1, e2, e3⟩ := replace_component_self hb hc D u a d x
    rw [← swap hb hc D (hD.2.2.1 v hv), hF k i 1 S M b W constOneGLOne z hS _ (replace_admissible hb hv hD u a d x), vl_eq_localSectionFactor_mul_Ef hb hc hl hv M b hW, e1, e2, e3, Ef_repl_eq_Ef hb hc S M b hκ]
  have gm : ∀ (h : G k (i + 1)) x, gv v (h * finitePlaceEmbedding v x) = gv v h * x := fun h x => by rw [map_mul, ((hc _).jF v x).2.1]
  have h0 : localSectionFactor w z (pv v M.val) a₀ 1 (0 : Blk (i + 1) 1 → v.adicCompletion k) ≠ 0 := by
    unfold localSectionFactor
    rw [if_pos fun p => by simp]
    exact mul_ne_zero (Complex.exp_ne_zero _) ha₀
  refine ⟨fun h => sec S M b W constOneGLOne z (h * finitePlaceEmbedding v ((gv v h)⁻¹ * cell₃ 0 a₀ 1 0)) / localSectionFactor w z (pv v M.val) a₀ 1 0, fun x h => ?_, fun h => ?_⟩
  · show sec S M b W constOneGLOne z (h * finitePlaceEmbedding v x * finitePlaceEmbedding v ((gv v (h * finitePlaceEmbedding v x))⁻¹ * cell₃ 0 a₀ 1 0)) / _ = _
    rw [gm, mul_assoc h, ← map_mul, _root_.mul_inv_rev, mul_assoc x⁻¹, mul_inv_cancel_left]
  · by_cases hh : ∃ D : BigCellDecomposition₂ k i 1, D.IsAdaptedToPlaces S ∧ D.el = h
    · obtain ⟨D, hD, rfl⟩ := hh
      show _ = _ * (_ / _)
      rw [K0 D hD, K1 D hD, mul_div_cancel_left₀ _ h0]
    · have e0 : sec S M b W constOneGLOne z h = 0 := by unfold sec; rw [dif_neg hh]
      rw [e0]
      by_cases hs : ∃ (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)), ∃ u x', gv v h = uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x' ∧ ∀ p, ‖x' p‖ ≤ ‖pv v M.val‖
      · obtain ⟨a, d, u, x, e, -⟩ := hs
        have : sec S M b W constOneGLOne z (h * finitePlaceEmbedding v ((gv v h)⁻¹ * cell₃ 0 a₀ 1 0)) = 0 := by
          unfold sec; rw [dif_neg]
          rintro ⟨D, hD, e1⟩
          refine hh ⟨_, replace_admissible hb hv hD u a d x, ?_⟩
          rw [swap hb hc D (hD.2.2.1 v hv), e1, gm, mul_inv_cancel_left, mul_assoc, ← map_mul, show cell₃ u a d x = gv v h from e.symm]
          rw [show (gv v h)⁻¹ * cell₃ 0 a₀ 1 0 * ((cell₃ 0 a₀ 1 0)⁻¹ * gv v h) = 1 by group, map_one, mul_one]
        show (0 : ℂ) = _ * (_ / _)
        rw [this]; simp
      · have : sv v i w z (pv v M.val) (gv v h) = 0 := by unfold sv; rw [dif_neg hs]
        rw [this, zero_mul]

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → EisensteinSums.BigCellFactorsUnique → EisensteinSums.BigCellSectionWellDefined → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.EisensteinSectionAtPlace := by
  intro hp ha h1 hb hl hU hF hc _ _ _ _ _ _ _ _ k _ _ _ v i c S M b Φ z w κ hv hS hk
  have hS1 : SecD S M b (co c 0 Φ) constOneGLOne := ⟨hS.md, hS.lt, ⟨GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_lev h1 c 0 M hS.lev.1, hS.lev.2⟩,
    ⟨GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_cont hp ha c 0 hS.cont.1, hS.cont.2.1, hS.cont.2.2⟩, hS.cpt, hS.pos⟩
  exact core (hb k) (hc k) hl hU hF hv M b hS1 hk.1 hk.2 z
end GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
