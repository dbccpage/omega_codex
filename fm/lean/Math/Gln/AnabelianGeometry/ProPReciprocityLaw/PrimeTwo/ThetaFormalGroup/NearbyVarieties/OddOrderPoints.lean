import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.ThetaForms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open Matrix MvPowerSeries ProP.Family IsUltrametricDist
open ProP.Count (Mat)
open ProP.Comparison (BoundedBy ThetaLaw evalAt evalAt_sub evalAt_X evalAt_origin pderiv_subst)
open ProP.Comparison.Model (constantCoeff_pderiv constantCoeff_subst_of_zero exists_eq_add_single)
open ProP.Comparison.Analytic (boundedBy_X)

variable {ι : ℂ ≃+* ℂ_[2]} {g N : ℕ} {Ω : Mat g ℂ}

theorem norm_evalAt_le_sq {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ_[2]} (hf : BoundedBy 1 f)
    (h₀ : constantCoeff f = 0) (h₁ : ∀ i, coeff (Finsupp.single i 1) f = 0) {z : σ → ℂ_[2]} (hz : ‖z‖ < 1) :
    ‖evalAt z f‖ ≤ ‖z‖ ^ 2 := by
  refine norm_tsum_le_of_forall_le fun d => (ProP.Comparison.Series.norm_term_le le_rfl _ d).trans ?_
  obtain rfl | hd := eq_or_ne d 0
  · simp [h₀]
  obtain ⟨d, i, rfl⟩ := exists_eq_add_single hd
  obtain rfl | hd := eq_or_ne d 0
  · simp [h₁]
  obtain ⟨d, j, rfl⟩ := exists_eq_add_single hd
  exact (mul_le_of_le_one_left (by positivity) (hf _)).trans (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by simp))

theorem norm_evalAt_add_le {F : ThetaLaw ℂ_[2] g} {K} (h : F.IsOver (ProP.Comparison.integers K))
    {z : Fin g ⊕ Fin g → ℂ_[2]} (hz : ‖z‖ < 1) (a) : ‖evalAt z (F.add a) - z (.inl a) - z (.inr a)‖ ≤ ‖z‖ ^ 2 := by
  have bound : BoundedBy 1 (F.add a) := fun d => (h.add_mem a d).2
  have linear (G : Fin g → MvPowerSeries (Fin g ⊕ Fin g) ℂ_[2]) (hG : ∀ i, constantCoeff (G i) = 0) (j) :
      coeff (Finsupp.single j 1) (subst G (F.log a)) = coeff (Finsupp.single j 1) (G a) := by
    rw [← constantCoeff_pderiv, pderiv_subst hG]
    simp [constantCoeff_subst_of_zero hG, constantCoeff_pderiv, h.coeff_log]
  have le := norm_evalAt_le_sq ((bound.sub (boundedBy_X (.inl a))).sub (boundedBy_X (.inr a)))
    (by simp [h.constantCoeff_add]) (fun j => by
      rw [map_sub, map_sub, ← linear _ h.constantCoeff_add, h.log_add, map_add, ProP.Comparison.left,
        ProP.Comparison.right, linear _ (by simp), linear _ (by simp)]
      ring) hz
  rwa [evalAt_sub (bound.sub (boundedBy_X _)).isConvergent (boundedBy_X _).isConvergent hz,
    evalAt_sub bound.isConvergent (boundedBy_X _).isConvergent hz, evalAt_X, evalAt_X] at le

section
variable {M : Model ι Ω} (law : LawIsIntegral ι) (points : HasPoints M)
include law points

theorem point_nsmul {x} (hx : ReducesToZero ι Ω x) (n : ℕ) :
    ReducesToZero ι Ω (n • x) ∧ ∀ a, ‖M.point (n • x) a - n * M.point x a‖ ≤ ‖M.point x‖ ^ 2 := by
  induction n with
  | zero => simp [points.zero]
  | succ n ih =>
    have lt := (points.norm x hx).1
    obtain ⟨reduces, -, add, -⟩ := points.add _ x ih.1 hx
    have le : ‖Sum.elim (M.point (n • x)) (M.point x)‖ ≤ ‖M.point x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Sum.forall.2 ⟨fun a => ?_, norm_le_pi_norm (M.point x)⟩)
      rw [Sum.elim_inl, ← sub_add_cancel (M.point _ a) (n * M.point x a)]
      exact (norm_add_le_max _ _).trans (max_le ((ih.2 a).trans (sq_le (norm_nonneg _) lt.le))
        ((norm_mul_le_of_le (norm_natCast_le_one _ n) (norm_le_pi_norm (M.point x) a)).trans_eq (one_mul _)))
    rw [succ_nsmul]
    refine ⟨reduces, fun a => ?_⟩
    have step := (norm_evalAt_add_le (law g Ω M ⊤ (by simp [IsOver])) (le.trans_lt lt) a).trans
      (pow_le_pow_left₀ (norm_nonneg _) le 2)
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_max _ _).trans (max_le step (ih.2 a)))
    rw [add, Sum.elim_inl, Sum.elim_inr]
    push_cast
    ring

theorem point_eq_zero (hN : Odd N) {m} (hx : ReducesToZero ι Ω (torsionPointOfLabel N m)) : M.point (torsionPointOfLabel N m) = 0 := by
  have zero : M.point (N • torsionPointOfLabel N m) = 0 := by
    rw [← points.zero.2, ← (points.periodic 0 fun i => 2 * m i).2]
    have := hN.pos
    exact congrArg _ (by ext; simp [torsionPointOfLabel]; field)
  have unit : ‖(N : ℂ_[2])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact hN.coprime_two_left
  have le : ‖M.point (torsionPointOfLabel N m)‖ ≤ ‖M.point (torsionPointOfLabel N m)‖ ^ 2 :=
    (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun a => by
      simpa only [zero, Pi.zero_apply, zero_sub, norm_neg, norm_mul, unit, one_mul] using
        (point_nsmul law points hx N).2 a
  exact norm_le_zero_iff.1 (by nlinarith [(points.norm _ hx).1])

theorem label_eq_of_reducesToZero (series : HasSeries M) (hN : Odd N) {m m'}
    (hx : ReducesToZero ι Ω (torsionPointOfLabel N m - torsionPointOfLabel N m')) (i) : (m i : ZMod N) = m' i := by
  rw [← torsionPointOfLabel_sub] at hx
  suffices ∃ c : ℂ, torsionPoint Ω N (m - m') = c • torsionPoint Ω N 0 by
    simpa [sub_eq_zero] using (Varieties.torsionPoint_eq_smul_iff M.isPeriodMatrix hN _ _).1 this i
  refine ⟨M.form none (toComplex (torsionPointOfLabel N (m - m'))), funext fun β => ?_⟩
  have eq := series.evalAt_eq _ hx 1 _ (thetaForm_mem M.isPeriodMatrix (Pi.single β 1))
  rw [point_eq_zero law points hN hx, evalAt_origin, constantCoeff_quotient, Algebra.algebraMap_self_apply,
    ι.injective.eq_iff, pow_one, pow_one, eq_div_iff fun e => by simpa [e] using (points.norm _ hx).2] at eq
  simpa [thetaForm_torsionPointOfLabel, thetaForm_origin, form_origin, torsionPoint_zero, mul_comm] using eq.symm

end

theorem oddPointsAreApart (coordinates : CoordinatesExist ι) (models : ModelsExist ι) (law : LawIsIntegral ι)
    (points : ModelsHavePoints ι) (series : ModelsHaveSeries ι) : OddPointsAreApart ι := by
  intro g Ω hΩ good
  obtain ⟨M, -⟩ := models g Ω hΩ good
  have H := coordinates g Ω hΩ good
  obtain ⟨n, s, generates⟩ := H.generators
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : _ × _ => ‖ι (s p.1 p.2)‖
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt one_pos C
  refine ⟨δ, hδ, fun N m m' c hN near => label_eq_of_reducesToZero law (points g Ω M) (series g Ω M) hN <|
    H.difference _ _ generates _ _ c fun i => lt_of_le_of_lt ?_ small⟩
  simpa [thetaForm_torsionPointOfLabel] using norm_dotProduct_le (u := s i) (v := torsionPoint Ω N m - c • torsionPoint Ω N m')
    (mul_nonneg ((norm_nonneg _).trans (hC (i, 0))) hδ.le) (fun β => hC (i, β)) near

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
