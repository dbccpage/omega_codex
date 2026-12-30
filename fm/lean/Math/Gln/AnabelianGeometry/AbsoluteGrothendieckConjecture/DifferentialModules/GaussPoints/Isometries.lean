import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

namespace FaceGaussPointField
variable {Ψ : Type} [NormedField Ψ] [CompleteSpace Ψ] [NormedAlgebra CC Ψ]
  {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) Ψ S ρ)

omit [CompleteSpace Ψ] in
theorem map_mem_L_and_norm_ev_eq (T : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) (t : PS m CC → PS m CC) (hT : ∀ f, T (ik f) = ik (t f))
    (ht : ∀ f, Cv S ρ f → Cv S ρ (t f) ∧ polyradiusGaussNorm ρ (kill S (t f)) = polyradiusGaussNorm ρ (kill S f))
    {y : LeafSeriesFractionField m CC} (hy : y ∈ x.L) : T y ∈ x.L ∧ ‖x.ev (T y)‖ = ‖x.ev y‖ := by
  obtain ⟨f, g, hf, hg, hg0, e⟩ := (x.mem y).1 hy
  have h0 : kill S (t g) ≠ 0 := fun h => hg0 ((polyradiusGaussNorm_eq_zero_iff x.pos hg).1 (by
    rw [← (ht g hg).2]
    exact (polyradiusGaussNorm_eq_zero_iff x.pos (ht g hg).1).2 h))
  have e1 : T y * ik (t g) = ik (t f) := by rw [← hT, ← hT, ← map_mul, e]
  refine ⟨x.mem_L_of_mul_ik_eq (ht f hf).1 (ht g hg).1 h0 e1, ?_⟩
  rw [x.gaussPoint_ev_eq_div (ht f hf).1 (ht g hg).1 h0 e1, x.gaussPoint_ev_eq_div hf hg hg0 e, norm_div, norm_div,
    x.ev_norm _ (ht f hf).1, x.ev_norm _ (ht g hg).1, x.ev_norm _ hf, x.ev_norm _ hg, (ht f hf).2, (ht g hg).2]

theorem exists_isometry_extension_gaussPoint (T : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC) (t : PS m CC → PS m CC) (hT : ∀ f, T (ik f) = ik (t f))
    (ht : ∀ f, Cv S ρ f → Cv S ρ (t f) ∧ polyradiusGaussNorm ρ (kill S (t f)) = polyradiusGaussNorm ρ (kill S f)) :
    ∃ τ : Ψ →+* Ψ, Continuous τ ∧ (∀ z, ‖τ z‖ = ‖z‖) ∧ ∀ y ∈ x.L, T y ∈ x.L ∧ τ (x.ev y) = x.ev (T y) := by
  let T' : x.L →+* x.L := T.restrict x.L x.L fun y hy => (x.map_mem_L_and_norm_ev_eq T t hT ht hy).1
  obtain ⟨τ, hc, h1, -⟩ := x.exists_continuous_extension_ringHom (x.gaussPointEvalHom.comp T') (C := 1) fun y => by
    rw [one_mul]
    exact (x.map_mem_L_and_norm_ev_eq T t hT ht y.2).2.le
  have h2 : ∀ y ∈ x.L, τ (x.ev y) = x.ev (T y) := fun y hy => h1 ⟨y, hy⟩
  refine ⟨τ, hc, fun z => ?_, fun y hy => ⟨(x.map_mem_L_and_norm_ev_eq T t hT ht hy).1, h2 y hy⟩⟩
  refine congrFun (x.continuous_ext_of_eq_on_ev (f := fun z => ‖τ z‖) (g := fun z => ‖z‖) hc.norm continuous_norm fun y hy => ?_) z
  rw [h2 y hy]
  exact (x.map_mem_L_and_norm_ev_eq T t hT ht hy).2

end FaceGaussPointField

end
end AbsoluteGrothendieck.DifferentialModuleFamily
