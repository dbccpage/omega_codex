import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DerivativeIntegrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicResiduesDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicDifferentialsDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_logDeriv_eq_mul_logDeriv_uniformizer (V : Place k F) {t u : F} (ht : IsUnif V t) (hn : ord V u ≠ 0) :
    ∃ h : F, V.1.valuation h = 1 ∧ V.1.valuation (h - ((ord V u : ℤ) : F)) < 1 ∧
      dx k F u = u * (h * (dx k F t / t)) ∧ u ≠ 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (ord_zero V)
  have ht0 : t ≠ 0 := ht.1
  have htv : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  obtain ⟨n, hnd⟩ : ∃ n, n = ord V u := ⟨_, rfl⟩
  rw [← hnd] at hn ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = u / t ^ n := ⟨_, rfl⟩
  have hw1 : V.1.valuation w = 1 := by
    rw [hw, map_div₀, map_zpow₀, ord_spec V ht hu0, ← hnd, div_self (zpow_ne_zero _ htv)]
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw1; exact zero_ne_one hw1
  have hwV : w ∈ V.1 := (V.1.valuation_le_one_iff _).1 hw1.le
  have hdt := dx_ne_zero_of_uniformiser V ht
  have ha := dx_div_dx_mem_of_isUnif V t ht hdt w hwV
  have hun : u = t ^ n * w := by rw [hw]; field_simp
  have hs : V.1.valuation (t * (dx k F w / dx k F t) / w) < 1 := by
    rw [map_div₀, hw1, div_one, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 ha)) ht.2.1
  have hnk : (n : k) ≠ 0 := Int.cast_ne_zero.2 hn
  have hnv : V.1.valuation ((n : ℤ) : F) = 1 := by
    rw [← map_intCast (algebraMap k F)]; exact places_val_const V hnk
  refine ⟨(n : F) + t * (dx k F w / dx k F t) / w, ?_, ?_, ?_, hu0⟩
  · rw [Valuation.map_add_eq_of_lt_left _ (by rw [hnv]; exact hs), hnv]
  · rw [add_sub_cancel_left]; exact hs
  · have key : dx k F u / u = ((n : F) + t * (dx k F w / dx k F t) / w) * (dx k F t / t) := by
      rw [hun, dlog_logDeriv (dx k F) ht0 hw0 n]
      field_simp
    rw [← key]; field_simp

theorem ord_and_residue_by_logDeriv (V : Place k F) (u : F) (hn : ord V u ≠ 0) : dx k F u ≠ 0 ∧ ∀ f, (f ≠ 0 → formOrder₂ V f + 1 = ord V (u * f / dx k F u)) ∧
    (u * f / dx k F u ∈ V.1 → ∀ c : k, V.1.valuation (u * f / dx k F u - algebraMap k F c) < 1 → placeResidue V f = ord V u * c) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨h, hv1, hvn, hdu, hu0⟩ := exists_logDeriv_eq_mul_logDeriv_uniformizer V ht hn
  have hdt := dx_ne_zero_of_uniformiser V ht
  have h0 : h ≠ 0 := by rintro rfl; rw [map_zero] at hv1; exact zero_ne_one hv1
  have ht0 : t ≠ 0 := ht.1
  have hdu0 : dx k F u ≠ 0 := by
    rw [hdu]; exact mul_ne_zero hu0 (mul_ne_zero h0 (div_ne_zero hdt ht0))
  have hq : ∀ f, u * f / dx k F u = t * (f / dx k F t) / h := by
    intro f; rw [hdu]; field_simp
  refine ⟨hdu0, fun f => ⟨fun hf => ?_, fun hg c hc => ?_⟩⟩
  · have hfd : f / dx k F t ≠ 0 := div_ne_zero hf hdt
    rw [hq, ordw_eq_ord_div_dx_uniformizer V ht f, ord_div V (mul_ne_zero ht0 hfd) h0, ord_mul V ht0 hfd, ord_unif V ht,
      ord_eq_of_val V ht (f := h) (n := 0) (by rw [hv1, zpow_zero])]
    ring
  · have hf : f = (u * f / dx k F u) * h * dx k F t / t := by rw [hq]; field_simp
    have hκ : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have hc' : V.1.valuation ((u * f / dx k F u) * h - algebraMap k F (c * (ord V u : k))) < 1 := by
      have e : (u * f / dx k F u) * h - algebraMap k F (c * (ord V u : k)) =
          (u * f / dx k F u - algebraMap k F c) * h + algebraMap k F c * (h - ((ord V u : ℤ) : F)) := by
        rw [map_mul, map_intCast]; ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hv1, mul_one]; exact hc
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hκ) hvn
    rw [hf, resF_mul_dlog_uniformiser V ht hc', mul_comm]
end

theorem valuation_sub_ev_lt_one₂ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {g : M.F} (hg : g ∈ P.1) :
    P.1.valuation (g - M.κ (CoordinatisedFunctionField.ev P g)) < 1 := by
  obtain ⟨c, hc⟩ := exists_value_thm P hg
  unfold CoordinatisedFunctionField.ev
  rw [if_pos hg]
  exact Classical.epsilon_spec (p := fun a => P.1.valuation (g - M.κ a) < 1) ⟨c, hc⟩

theorem ordResidueByLogDeriv_holds : OrdResidueByLogDeriv := by
  intro k _ _ _ M P u hn
  obtain ⟨h1, h2⟩ := ord_and_residue_by_logDeriv P u hn
  exact ⟨h1, fun f => ⟨(h2 f).1, fun hg => (h2 f).2 hg _ (valuation_sub_ev_lt_one₂ P hg)⟩⟩

theorem ordResidueByLogDeriv_of_functionAndNormValues : FunctionAndNormValues₂ → OrdResidueByLogDeriv := fun _ => ordResidueByLogDeriv_holds
end ProPGrothendieck.NodalCurveReduction
