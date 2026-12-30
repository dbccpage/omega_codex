import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem sy_smul_right₂ {D : Type} [Field D] {h : ℕ} (n α : Ix h → D) (c : D) : sy n (c • α) = c * sy n α := by
  simp only [sy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem isUltrametricDist_of_isometry {C₀ C : Type} [NormedField C₀] [NormedField C] [IsUltrametricDist C] {j : C₀ →+* C} (hj : Isometry j) : IsUltrametricDist C₀ :=
  ⟨fun x y z => by simpa only [hj.dist_eq] using IsUltrametricDist.dist_triangle_max (j x) (j y) (j z)⟩
theorem gec_of_lim_overValuationSubring_changeOfScale : LimitsOfRows → ReductionSecondAuxiliaryStatement → ChangeOfScale → GEc := by
  intro hL hO hS p h C _ _ _ _ hp hn I C₀ D K _ _ _ _ _ _ _ _ _ _ _ j 𝒰 l ν X B y Φ b κ O π Y B' f q ω γ s c N J hj hl hν hA hpD hP gs gl gc α hα hG
  have := isUltrametricDist_of_isometry hj
  have hp0 : (p : D) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hG' : IsGoodVector c N ((p : D) • α) := ⟨fun n hn => by rw [sy_smul_right₂]; exact mul_ne_zero hp0 (hG.1 n hn), fun v z ht => hG.2 v z (by
    simpa only [AffineCurveWithVectorField.IsTangentHyperplane, sy_smul_right₂, mul_eq_zero, hp0, false_or] using ht)⟩
  choose a ha ha' using fun m => gs.rs.sur (sy (γ m) ((p : D) • α))
  obtain ⟨z, U, -, -, hAl⟩ := gc.2.2.2 _ a hG' fun m => ⟨ha m, ha' m⟩
  obtain ⟨α', h1, h2, h3⟩ := gl.lf _ a fun m => ⟨ha m, ha' m⟩
  have hlt : ‖(p : D) • α‖ < 1 := by
    rw [norm_smul, hpD]
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    exact (mul_le_of_le_one_right (by positivity) hα).trans_lt this
  choose r hr using fun m => gs.uk.1 (U m).ρ
  obtain ⟨ε, -, η, hη, hev⟩ := (hO I C₀ K 𝒰 κ O ν X B Y B' f q (∑ m, a m • ω m) gs.uk (fun a => (gs.fn a).1) hν gs.ul).2 _ U r hr
  obtain ⟨B₀, hB⟩ := ((hL p h C hp hn I D 𝒰 l Φ α' 0 hl hA).2 (h2 hlt)).2 (2 * h - 2) b (b / η) (by
    filter_upwards [hev, h3] with i ⟨S, _, hS⟩ hF
    exact (hP i).2.gd _ S _ _ η (h2 hlt i) hη hF (hS hAl))
  rw [show (fun t => l (α' · t)) = (p : D) • α from funext fun t => (h1 t).2] at hB
  obtain ⟨b', B₁, h⟩ := ((hS p h D hp hpD α 0 _ b).2 hα).2 _ _ hB
  exact ⟨_, b', B₁, h⟩
end ProPGrothendieck.NodalCurveReduction
