import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ExponentialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Main

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem integral_substFirstVariableAlgHom_iff (f : PowerSeries CC) : UltrametricPolydiscs.HasIntegralCoeffs₃ (substFirstVariableAlgHom f) ↔ ∀ n, ‖coeff n f‖ ≤ 1 :=
  ⟨fun h n => by simpa [c1_coeffV] using h (Finsupp.single 0 n), fun h I => by rw [c1_coeffV]; exact h _⟩

omit [IsUltrametricDist CC] in
theorem exp_eq_oneVariable_series (hL : Lin io β) (a : Fin h → ℤ_[p]) :
    UltrametricPolydiscs.ex p (io.comp (algebraMap ℚ_[p] ℂ_[p])) (fun (i : Fin (0 + 1)) l => β i (Pi.single l 1))
      (fun i => (a i : ℚ_[p])) = substFirstVariableAlgHom (es (β 0 a)) := by
  rw [es, rescale_eq_subst, substFirstVariableAlgHom_eq_inVariable, inV, subst_comp_subst_apply (HasSubst.smul_X' _) (HasSubst.X 0),
    subst_smul (HasSubst.X 0), subst_X (HasSubst.X 0), UltrametricPolydiscs.ex, (hL.2 0).2 a, MvPowerSeries.smul_eq_C_mul]
  congr 1
  exact Fin.sum_univ_one _

variable [CompleteSpace CC] [IsAlgClosed CC]

theorem c1_curve (hL : Lin io β) : ∃ l : PowerSeries CC, constantCoeff l = 0 ∧ coeff 1 l ≠ 0 ∧
    (∀ n : ℕ, ‖coeff n l * n‖ ≤ ‖coeff 1 l‖ ∧ ‖coeff n l‖ ≤ n * ‖coeff 1 l‖) ∧
    (∀ a n, ‖coeff n (e1 l (β 0 a))‖ ≤ 1) ∧
    ∀ z : PowerSeries CC, constantCoeff z = 0 →
      (∀ a n, ‖coeff n (PowerSeries.subst z (e1 l (β 0 a)))‖ ≤ 1) → IsIntegralNoConstantTerm z := by
  have hp := c1_p_one (p := p)
  obtain ⟨L, ⟨h0, h1⟩, h2, h3, h4, h5⟩ := TiltCurvesLeaf.curveLogarithmExistence_holds p CC (io.comp (algebraMap ℚ_[p] ℂ_[p])) h (0 + 1)
    (fun i l => β i (Pi.single l 1))
    (fun x => by rw [RingHom.comp_apply, hL.1, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap])
    (by
      refine (linearIndependent_unique_iff (ι := Fin 1)).2 fun hb => (hL.2 0).1 ?_
      funext a
      rw [(hL.2 0).2 a]
      exact Finset.sum_eq_zero fun l _ => by rw [show β 0 (Pi.single l 1) = 0 from congrFun hb l, mul_zero])
  obtain ⟨l, hl⟩ := exists_substFirstVariableAlgHom_eq (L 0)
  have hLl : L = fun _ => substFirstVariableAlgHom l := funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0, hl]
  subst hLl
  have hl0 : constantCoeff l = 0 := by rw [← constantCoeff_substFirstVariableAlgHom]; exact h0 0
  refine ⟨l, hl0, ?_, fun n => ?_, fun a => ?_, fun z hz hb => ⟨hz, ?_⟩⟩
  · have := h1.ne_zero
    simpa [c1_coeffV] using this
  · by_cases hn : ∃ k, n = p ^ k
    · obtain ⟨k, rfl⟩ := hn
      obtain ⟨o, ho, he⟩ := h3 0 k
      have e := he 0
      simp only [c1_coeffV, Finsupp.single_eq_same] at e
      have e2 : (p : CC) ^ k * coeff (p ^ k) l = o 0 * coeff 1 l := by simpa using e
      have e3 : ‖(p : CC) ^ k * coeff (p ^ k) l‖ ≤ ‖coeff 1 l‖ := by
        rw [e2, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ho 0)
      refine ⟨by rw [Nat.cast_pow, mul_comm]; exact e3, ?_⟩
      rw [norm_mul, norm_pow, c1_norm_p hL, inv_pow, inv_mul_le_iff₀ (by positivity)] at e3
      exact_mod_cast e3
    · have := h2 0 (Finsupp.single 0 n) fun i k e => hn ⟨k, by
        rw [Subsingleton.elim (α := Fin 1) i 0] at e; exact Finsupp.single_injective _ e⟩
      rw [c1_coeffV, Finsupp.single_eq_same] at this
      rw [this]; simp; positivity
  · have := h4 a
    rwa [exp_eq_oneVariable_series hL, subst_substFirstVariableAlgHom hl0, integral_substFirstVariableAlgHom_iff] at this
  · refine (integral_substFirstVariableAlgHom_iff z).1 (h5 (Fin (0 + 1)) (fun _ => substFirstVariableAlgHom z) (fun _ => by rw [constantCoeff_substFirstVariableAlgHom, hz]) (fun a => ?_) 0)
    have hlz : constantCoeff (l.subst z) = 0 := by rw [c1_cc_subst hz, hl0]
    simp only [subst_substFirstVariableAlgHom hz]
    rw [exp_eq_oneVariable_series hL, subst_substFirstVariableAlgHom hlz, integral_substFirstVariableAlgHom_iff,
      ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hl0) (HasSubst.of_constantCoeff_zero' hz)]
    exact hb a

structure c1Disc (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (r : ℝ) (Z : PowerSeries CC) : Prop where
  zero : constantCoeff Z = 0
  one : coeff 1 Z ≠ 0
  up : ∀ (f : PowerSeries CC) (K : ℝ), 0 ≤ K → oneVariableExpSumBound β r f K → ∃ g : PowerSeries CC, BoundedOnClosedDisc 1 g K ∧ f = g.subst Z
  down : ∃ C : ℝ, ∀ (g : PowerSeries CC) (K : ℝ), BoundedOnClosedDisc 1 g K → oneVariableExpSumBound β r (g.subst Z) (C * K)
  small : ∃ (θ : ℝ) (g : PowerSeries CC), θ < 1 ∧ BoundedOnClosedDisc 1 g θ ∧ g.subst Z = rescale (p : CC) Z

theorem c1_disc (hD : OneVariableClosedDisc p) (hL : Lin io β) {r : ℝ} (hr : Gen1 (β 0) r) : ∃ Z, c1Disc β r Z := by
  obtain ⟨Z, C, θ, h0, h1, hθ, hu, hd, G, hG, he⟩ := hD CC io h β (fun _ => r) hL (c1_gen hr)
  refine ⟨Z 0, h0, h1, fun f K hK hf => ?_, ⟨C, fun g K hg => ?_⟩, θ, ?_⟩
  · obtain ⟨G, hG, e⟩ := hu _ K hK hf
    obtain ⟨g, rfl⟩ := exists_substFirstVariableAlgHom_eq G
    rw [coordinateSubst_substFirstVariableAlgHom h0] at e
    exact ⟨g, (polydiscBound_substFirstVariableAlgHom_iff _ _ _).1 hG, substFirstVariableAlgHom_inj e⟩
  · have := hd (substFirstVariableAlgHom g) K ((polydiscBound_substFirstVariableAlgHom_iff _ _ _).2 hg)
    rwa [coordinateSubst_substFirstVariableAlgHom h0] at this
  · obtain ⟨g, rfl⟩ := exists_substFirstVariableAlgHom_eq G
    rw [coordinateSubst_substFirstVariableAlgHom h0, ← substFirstVariableAlgHom_eq_inVariable, sc, pow_one, twist_substFirstVariableAlgHom] at he
    exact ⟨g, hθ, (polydiscBound_substFirstVariableAlgHom_iff _ _ _).1 hG, substFirstVariableAlgHom_inj he⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
