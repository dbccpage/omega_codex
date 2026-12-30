import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.IterateNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.UltrametricPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.PolynomialDensity

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem inv1_kill {T : Fin (m + 1) → Prop} (hT : ∀ j, ¬ T j) (f : PS m CC) : kill T f = f := by
  ext I
  rw [kill_coeff, if_pos fun i hi => absurd hi (hT i)]

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem inv1_hom (hSb : OneVariableSubstitution CC m) (S : Con p CC μ0 m k r) (t : ℕ) :
    ∃ h : PS m CC →+* PS m CC, (∀ f, h f = S.P^[t] f) ∧ ∀ c, h (MvPowerSeries.C c) = MvPowerSeries.C c := by
  obtain ⟨h, h1, h2, -⟩ := (hSb S.pp fun i => (S.mulBySeriesIntegral i).1).1
  induction t with
  | zero => exact ⟨RingHom.id _, fun _ => rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨g, g1, g2⟩ := ih
    refine ⟨h.comp g, fun f => ?_, fun c => ?_⟩
    · rw [Function.iterate_succ_apply', RingHom.comp_apply, g1, h1]; rfl
    · rw [RingHom.comp_apply, g2, h2]

theorem inv1_closure (hSb : OneVariableSubstitution CC m) (S : Con p CC μ0 m k r) {a : Fin m → ℕ} {n1 : ℕ} (ha : ∀ i, a i ≤ n1)
    (t : ℕ) {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {T : Fin (m + 1) → Prop} (hT : ∀ j, ¬ T j)
    (x : FaceGaussPointField (CC := CC) Ψ T (S.rad (n1 + t) (fin a))) (F : Subfield Ψ) (hC : ∀ c, algebraMap CC Ψ c ∈ F)
    (hZ : ∀ j, x.ev (ik (inv_Z S j t)) ∈ F) {f : PS m CC}
    (hf : MvPowerSeries.IsRestricted (S.rad n1 (fin a)) f) :
    x.ev (ik (S.P^[t] f)) ∈ F.topologicalClosure := by
  obtain ⟨h, h1, h2⟩ := inv1_hom hSb S t
  have hc : ∀ g, MvPowerSeries.IsRestricted (S.rad n1 (fin a)) g → Cv T (S.rad (n1 + t) (fin a)) (h g) :=
    fun g hg => Cv_of_isRestricted T (by rw [h1]; exact (inv_iter S hSb ha hg t).1)
  have hL : ∀ Q : MvPolynomial (Fin (m + 1)) CC, ik (h (Q : PS m CC)) ∈ x.L := fun Q =>
    x.ik_mem_L_of_Cv (hc _ (isRestricted_coe_mvPolynomial _ Q))
  have hP : ∀ Q : MvPolynomial (Fin (m + 1)) CC, x.ev (ik (h (Q : PS m CC))) ∈ F := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C, h2, x.ev_C]; exact hC c
    | add P Q hP hQ =>
      rw [MvPolynomial.coe_add, map_add, map_add, x.ev_add _ (hL P) _ (hL Q)]
      exact F.add_mem hP hQ
    | mul_X P j hP =>
      rw [MvPolynomial.coe_mul, map_mul, map_mul, x.ev_mul _ (hL P) _ (hL _)]
      refine F.mul_mem hP ?_
      rw [MvPolynomial.coe_X, h1]
      exact hZ j
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨Q, -, hQ⟩ := exists_mvPolynomial_gaussNorm_kill_sub_le T (Cv_of_isRestricted T hf) (half_pos hε)
  rw [inv1_kill hT] at hQ
  refine ⟨_, hP Q, ?_⟩
  have hr : MvPowerSeries.IsRestricted (S.rad n1 (fin a)) (f - (Q : PS m CC)) :=
    (MvPowerSeries.IsRestricted.subring _).sub_mem hf (isRestricted_coe_mvPolynomial _ Q)
  rw [dist_eq_norm, ← h1, ← x.gaussPoint_ev_sub (x.ik_mem_L_of_Cv (hc f hf)) (hL Q), ← map_sub, ← map_sub,
    x.ev_norm _ (hc _ hr), inv1_kill hT, h1]
  have := (inv_iter S hSb ha hr t).2
  unfold Grp.nm at this
  rw [this]
  linarith

theorem inv1_div {F : Type} [NormedField F] {X Y X0 Y0 κ : F} {c : ℝ} {N : ℕ} (hY : Y ≠ 0) (hY0 : Y0 ≠ 0)
    (hκ : κ ≠ 0) (h : ‖X ^ N * Y0 - κ ^ N * Y ^ N * X0‖ ≤ c * (‖κ‖ * ‖Y‖) ^ N * ‖Y0‖) :
    ‖(κ⁻¹ * (X / Y)) ^ N - X0 / Y0‖ ≤ c := by
  have e : (κ⁻¹ * (X / Y)) ^ N - X0 / Y0 = (X ^ N * Y0 - κ ^ N * Y ^ N * X0) / ((κ * Y) ^ N * Y0) := by
    rw [mul_pow, mul_pow, div_pow, inv_pow]
    field_simp
  rw [e, norm_div, norm_mul, norm_pow, norm_mul, div_le_iff₀ (by positivity), ← mul_assoc]
  exact h

theorem inv1_τ {F : Type} [NormedField F] [IsUltrametricDist F] (τ : F →+* F) (hτ : ∀ y, ‖τ y‖ = ‖y‖)
    {X Y w : F} {c : ℝ} (hY : Y ≠ 0) (h1 : ‖w - X / Y‖ ≤ c) (h2 : ‖τ w - w‖ ≤ c) :
    ‖τ X * Y - X * τ Y‖ ≤ c * ‖Y‖ ^ 2 := by
  have hY' : τ Y ≠ 0 := (map_ne_zero τ).2 hY
  have e : τ X * Y - X * τ Y = ((τ w - w) + (w - X / Y) - τ (w - X / Y)) * (Y * τ Y) := by
    rw [map_sub, map_div₀]
    field_simp
    ring
  rw [e, norm_mul, norm_mul, hτ, ← sq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (inv_sub_le _ _).trans (max_le ((inv_add_le _ _).trans (max_le h2 h1)) (by rwa [hτ]))

theorem inv1_fin {F : Type} [NormedField F] [IsUltrametricDist F] {κ w u v q : F} {K c : ℝ} {N : ℕ} (hK : 0 < K)
    (hκ : ‖κ‖ = K) (hw : ‖w‖ ≤ K) (hu : ‖u‖ ≤ K) (h1 : ‖w - u‖ ≤ c * K) (h2 : ‖(κ⁻¹ * u) ^ N - v‖ ≤ c)
    (h3 : ‖v - q‖ ≤ c) : ‖(κ⁻¹ * w) ^ N - q‖ ≤ c := by
  have hn : ∀ (y : F) (d : ℝ), ‖y‖ ≤ d * K → ‖κ⁻¹ * y‖ ≤ d := fun y d h => by
    rwa [norm_mul, norm_inv, hκ, ← div_eq_inv_mul, div_le_iff₀ hK]
  have h4 := inv_pow_sub_le (hn w 1 (by rwa [one_mul])) (hn u 1 (by rwa [one_mul])) N
  rw [← mul_sub] at h4
  have e : (κ⁻¹ * w) ^ N - q = ((κ⁻¹ * w) ^ N - (κ⁻¹ * u) ^ N) + (((κ⁻¹ * u) ^ N - v) + (v - q)) := by ring
  rw [e]
  exact (inv_add_le _ _).trans (max_le (h4.trans (hn _ _ h1)) ((inv_add_le _ _).trans (max_le h2 h3)))

end
end AbsoluteGrothendieck.DifferentialModuleFamily
