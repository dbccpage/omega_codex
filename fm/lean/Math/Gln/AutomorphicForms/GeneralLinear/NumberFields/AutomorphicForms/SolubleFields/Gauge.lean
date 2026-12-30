import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ProductGauge

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Gauge
open GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing (scalarMatrix_eq_diagonal_const mul_scalarMatrix_comm_field uni_one)
open GeneralLinearForms.Proofs₂.CellWordDerivatives (mp_bd norm_archimedeanChar_le_exp)

def cen (n : ℕ) (L : List CharacterEntry) (z : ℂˣ) : ℂ := ∏ i : Fin n, ch (L.getD i 0) z * mp z.val (((n : ℂ) - 1) / 2 - i.val)

theorem wf_cen {n : ℕ} (μ : Measure ℂ) (c : ℂ) {L : List CharacterEntry} {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (z : ℂˣ) (g) :
    Wf μ c L f (blockScalarDiagonal n z * g) = cen n L z * Wf μ c L f g := by
  unfold Wf
  have : (fun x : GL (Fin n) ℂ => f (x * (blockScalarDiagonal n z * g))) = cen n L z • fun x => f (x * g) := by
    funext x
    have h := hf.2 1 (fun _ => z) (x * g) uni_one
    rw [one_mul, ← scalarMatrix_eq_diagonal_const] at h
    rw [← mul_assoc, mul_scalarMatrix_comm_field, mul_assoc, h]; rfl
  rw [this, map_smul]; rfl

theorem cen_le (n : ℕ) (L : List CharacterEntry) : ∃ e : ℕ, ∀ (z : ℂˣ) (C : ℝ), ‖z.val‖ ≤ C → ‖z.val‖⁻¹ ≤ C → ‖cen n L z‖ ≤ C ^ e := by
  set K : ℝ := ∑ i : Fin n, (‖(L.getD i 0).2‖ + ‖((n : ℂ) - 1) / 2 - i.val‖) * (dd ℂ : ℝ) with hK
  refine ⟨⌈K⌉₊, fun z C h1 h2 => ?_⟩
  have hC1 : 1 ≤ C := by
    rcases le_total 1 ‖z.val‖ with h | h
    · linarith
    · have := (one_le_inv₀ (norm_pos_iff.2 z.ne_zero)).2 h; linarith
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC1
  rw [cen, norm_prod]
  calc _ ≤ ∏ i : Fin n, Real.exp ((‖(L.getD i 0).2‖ + ‖((n : ℂ) - 1) / 2 - i.val‖) * (dd ℂ : ℝ) * Real.log C) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_mul]
        refine (mul_le_mul (norm_archimedeanChar_le_exp h1 h2 _) (mp_bd z.ne_zero h1 h2 _) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (K * Real.log C) := by rw [← Real.exp_sum, hK, Finset.sum_mul]
    _ ≤ Real.exp ((⌈K⌉₊ : ℝ) * Real.log C) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil K) hlog)
    _ = C ^ ⌈K⌉₊ := by rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]

end Gauge

open Gauge Main.Top GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing GeneralLinearForms.Proofs₂.SphericalCompactInvariance in
theorem s_gauge {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_gauge D := by
  rintro _ ⟨sh, f, hs, hf, rfl⟩
  have hB := s_converseTheoremPreliminaries_St_base
  have hj := (hB.cmp k (r + 1)).jE
  have wt : ∀ w, ∀ F ∈ NormalisedPrincipalSeries (n := r + 1) (D.β w), IsWhittakerTypeWithGauges 1 (Wf E.μ 1 (D.β w) F) := fun w =>
    (s_ArchimedeanWhittaker_St_wf ℂ E.μ (r + 1) 1 E.dual one_ne_zero (D.β w)).1
  have tr : ∀ y g, D.W sh f (g * y) = (∏ w, Wf E.μ 1 (D.β w) (fun x => f w (x * gA E.A w y)) (gA E.A w g)) * sh (g * y) := fun y g => by
    simp only [Data.W, Wf, map_mul, mul_assoc]
  have hT : ∀ W' ∈ translates (D.W sh f), IsDominatedByGauge D.S W' ∧ ConverseTheoremPreliminaries.Fam D.S 1 W' := by
    rintro _ ⟨y, rfl⟩
    refine ⟨?_, Proofs₂.WhittakerGaugeEstimate.fam_right D.S 1 _ (fam E.A D.unr hs fun w => wt w _ (hf w)) y⟩
    simp only [tr]
    exact gw E.A D.unr hs (fun w => wt w _ (mul_right_mem_inducedSpace (hf w) _)) y
  refine ⟨fun x => ⟨sh, fun w y => f w (y * gA E.A w (jE x)), hs, fun w => mul_right_mem_inducedSpace (hf w) _, funext fun g => ?_⟩, fun z => ?_, ?_, hT, fun a a' ha ha' => ?_⟩
  · rw [tr, hs.dep (g * jE x) g fun v _ => by rw [map_mul, (hj x).2, mul_one]]; rfl
  · obtain ⟨e, he⟩ := (s_ArchimedeanConverse_St_shK k (r + 1) 1 D.S D.b sh D.unr hs).2 z
    refine ⟨(∏ w, cen (r + 1) (D.β w) (Units.map (cA E.A w).toMonoidHom z)) * e, fun g => ?_⟩
    unfold Data.W
    rw [he, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [map_mul, complexComponent_eq_map₂ E.A w (blockScalarDiagonal _ z), map_partialScalar₂, wf_cen _ _ (hf w)]
  · choose e he using fun w => cen_le (r + 1) (D.β w)
    refine ⟨∑ w, e w, fun z g => ?_⟩
    unfold Data.W
    rw [norm_mul, norm_mul, ← mul_assoc, hs.dep (jE (blockScalarDiagonal (r + 1) z) * g) g fun v _ => by rw [map_mul, (hj _).2, one_mul]]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
    rw [map_mul, show gA E.A w (jE (blockScalarDiagonal (r + 1) z)) = E.A.gI w (blockScalarDiagonal (r + 1) z) from congrArg (E.A.gI w) (hj _).1, UniformInfinitePlaces.gI, map_partialScalar₂,
      wf_cen _ _ (hf w), norm_mul]
    refine mul_le_mul_of_nonneg_right (he w _ _ ((E_le E.A w z.val).trans (le_add_of_nonneg_right (norm_nonneg _))) ?_) (norm_nonneg _)
    rw [← norm_inv, ← Units.val_inv_eq_inv_val, ← map_inv]
    exact (E_le E.A w z.inv).trans (le_add_of_nonneg_left (norm_nonneg _))
  · have h1 : (1 : G k (r + 1)) ∈ (BoundedEntriesSet₂ 2 : Set (G k (r + 1))) := mem_of_mem_nhds (hB.om k (r + 1)).nhd
    obtain ⟨hG, hF⟩ := hT (D.W sh f) ⟨1, by simp only [mul_one]⟩
    have hfam := s_converseTheoremPreliminaries_St_fam k D.S
    have hG' := gaugeBoundPassesToDual_holds k (r + 1) D.S _ hG
    have hF' := (hfam 1).1 (r + 1) _ hF
    obtain ⟨hac, hU1⟩ := converseParameterLists_gw_holds k r D.S 1 1 _ a hG hF ha
    obtain ⟨hbc, hU2⟩ := converseParameterLists_gw_holds k r D.S (-1) (-1) _ a' hG' hF' ha'
    exact ⟨Proofs₂.GaugeClassFamilies.gauge_of_uniform h1 hG.1 hac hU1, (hfam 1).2 r _ a hF ha,
      Proofs₂.GaugeClassFamilies.gauge_of_uniform h1 hG'.1 hbc hU2, (hfam (-1)).2 r _ a' hF' ha'⟩

end GeneralLinearForms.OneLevel
