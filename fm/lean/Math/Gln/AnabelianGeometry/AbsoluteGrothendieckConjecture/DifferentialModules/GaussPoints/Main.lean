import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConnectionSubstitutions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.Isometries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.Existence

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

theorem exists_point_gaussPoint_of_connection {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {m k r : ℕ}
    (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) (S : Con p CC μ0 m k r) (z : Ix m) :
    ∃ (y : Point CC μ0 0) (x : FaceGaussPointField (CC := CC) y.Ψ (dead z.a) (S.rad z.n z.a)),
      (∀ w ∈ x.L, S.D w ∈ x.L ∧ y.D (x.ev w) = x.ev (S.D w)) ∧ ∀ σ : S.G, ∃ τ : y.Ψ →+* y.Ψ,
        (∀ w, ‖τ w‖ = ‖w‖) ∧ (∀ w ∈ x.L, S.τK σ w ∈ x.L ∧ τ (x.ev w) = x.ev (S.τK σ w)) ∧
        (∀ c, τ (algebraMap CC _ c) = algebraMap CC _ (S.ac σ c)) ∧ ∀ w, τ (y.D w) = S.v σ • y.D (τ w) := by
  obtain ⟨Ψ, i1, i2, i3, i4, ⟨x⟩⟩ := (gaussPointsExist_holds CC m).1 (dead z.a) (S.rad z.n z.a) fun i => (grp_rad_pos_and_lt_one S.toGrp z.n z.a i).1
  obtain ⟨D, hD, hDe⟩ := x.exists_derivation_extension_gaussPoint S.D (connection_D_ik_C hIn S) (connection_D_at_gaussPoint hIn S z x)
  refine ⟨{ Ψ := Ψ, D := D, D_le := hD, A := 0 }, x, hDe, fun σ => ?_⟩
  obtain ⟨τ, hc, h1, h2⟩ := x.exists_isometry_extension_gaussPoint (S.τK σ : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) (S.τ σ) (S.fieldAction_embedding σ)
    (Cv_tau_and_gaussNorm_kill_tau hSb S σ _ (grp_rad_pos_and_lt_one S.toGrp z.n z.a))
  have h3 : ∀ w ∈ x.L, S.τK σ w ∈ x.L ∧ τ (x.ev w) = x.ev (S.τK σ w) := h2
  have hDc : Continuous D := AddMonoidHomClass.continuous_of_bound D.toLinearMap μ0 hD
  refine ⟨τ, h1, h3, fun c => ?_, fun w => ?_⟩
  · change τ (algebraMap CC Ψ c) = algebraMap CC Ψ _
    rw [← x.ev_C, (h3 _ (x.ik_mem_L_of_Cv (Cv_C₂ _ _ c))).2, S.fieldAction_embedding, connection_tau_C hSb, x.ev_C]
  · refine congrFun (x.continuous_ext_of_eq_on_ev (f := fun w => τ (D w)) (g := fun w => S.v σ • D (τ w)) (hc.comp hDc)
      ((hDc.comp hc).const_smul _) fun y hy => ?_) w
    rw [(hDe y hy).2, (h3 _ (hDe y hy).1).2, S.τK_D, (h3 y hy).2, (hDe _ (h3 y hy).1).2,
      x.ev_mul _ (x.ik_mem_L_of_Cv (Cv_C₂ _ _ _)) _ (hDe _ (h3 y hy).1).1, x.ev_C, Algebra.smul_def]

theorem edgeThicknessClass2_of_substitution_inclusion (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    (μ0 : ℝ) (m k r : ℕ) (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) : ThirdAuxiliaryStatement p CC μ0 m k r := by
  intro S
  choose fd pl hD τ h1 h2 h3 h4 using exists_point_gaussPoint_of_connection hSb hIn S
  exact ⟨⟨fd, pl, hD, τ, h1, h2, h3, h4⟩⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
