import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.QuotientLatticePoint

namespace AbsoluteGrothendieck.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Sex AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step
  AbsoluteGrothendieck.W72.Fox
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_step_depth_zero₂ (hEx : GenusZeroDataExist p) (hE : EmbeddingStatement p) {X : Ctx p} {M M' : Mod X} (z : Pt M) (z1 : Pt M')
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M'.V = M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    ∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π ∧
      ∀ l, (∃ j, z'.c l = formPullback π (z.c j)) ∨ ∃ i, z'.c l = z1.c i := by
  have hVk : M.IsModPowerKernel 0 M'.V := fun v => by simp [hV]
  obtain ⟨c, ι, h1, h2, h3⟩ := commutingProductMultilinear_ext _ (linearIndependent_formPullback₄ hVk hπ z) z1.c z1.c_ind fun j =>
    (((hEx.2.2.2 X).2.2 M').2.2.2.2 z1).1 _ (formPullback_weight_one hV.le hπ (z.c_wt j))
  obtain ⟨φ, a1, a2, a3⟩ := exists_gaussField_isometric_embedding hE z.G z1.G ι
  have hw : ∀ l, M'.FormHasWeight 1 (c l) := fun l => by
    rcases h3 l with ⟨j, e⟩ | ⟨i, e⟩
    · rw [e]; exact formPullback_weight_one hV.le hπ (z.c_wt j)
    · rw [e]; exact z1.c_wt i
  exact ⟨⟨c, hw, h2, z1.G⟩, ⟨0, hVk, π, hπ, ι, fun j a => by
    show form (c (ι j)) a = _
    rw [h1, formPullback_form], φ, a1, a2, a3⟩, rfl, rfl, h3⟩

theorem step0_main (p : ℕ) [Fact p.Prime] : BStep0 p := by
  intro hEx hE X M M' z π hV hπ
  refine ⟨?_, fun A hz ⟨U, hU, hK⟩ => ?_⟩
  · obtain ⟨z1⟩ := ((hEx.2.2.2 X).2.2 M').2.1
    obtain ⟨z', s, h1, h2, -⟩ := exists_step_depth_zero₂ hEx hE z z1 π hV hπ
    exact ⟨z', s, h1, h2⟩
  obtain ⟨z1, hz1⟩ := exists_point_isAlgebraicFormOnOpen₂ hEx A M' hU hK
  obtain ⟨z', s, h1, h2, h3⟩ := exists_step_depth_zero₂ hEx hE z z1 π hV hπ
  obtain ⟨U1, hU1, hA⟩ := id hz
  have hm : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V :=
    fun u hu v hv => hV ▸ (hA u hu v (hV ▸ hv)).1
  have hVk : M.IsModPowerKernel 0 M'.V := fun v => by simp [hV]
  obtain ⟨U2, a1, a2, a3⟩ := exists_common_open_form_equivariant₂ (A := A) hU1 z'.c fun l => by
    rcases h3 l with ⟨j, e⟩ | ⟨i, e⟩
    · rw [e]; exact isAlgebraicFormOnOpen_formPullback₄ A hVk hπ z hz hU1 hm j
    · obtain ⟨W, b1, -, b2⟩ := hz1 i
      rw [e]
      exact ⟨W ⊓ U1, b1.inter hU1, inf_le_right, fun u hu => b2 u hu.1⟩
  exact ⟨z', s, h1, h2, U2, a1, fun u hu v hv => ⟨hm u (a2 hu) v hv, a3 u hu v hv⟩⟩

end
end AbsoluteGrothendieck.W80.Mult
