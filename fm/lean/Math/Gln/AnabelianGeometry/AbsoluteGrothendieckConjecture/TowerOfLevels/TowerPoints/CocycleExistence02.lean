import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_act_one {X : Ctx p} {A : Arith X} (T : Pre0 A) (v : X.F) (hv : v ∈ T.D)
    (h : ∀ u, T.a v u = u) : v = 1 := by
  have hE : SemidirectProduct.inl v ∈ T.E := hv
  have h1 : T.act ⟨_, hE⟩ = T.act 1 := by
    ext u
    have := h u
    simp only [Pre0.a, dif_pos hE] at this
    simpa using this
  have h2 := congrArg Subtype.val (T.faith h1)
  simp only [OneMemClass.coe_one] at h2
  exact SemidirectProduct.inl_injective (by simpa using h2)

theorem tw_free {X : Ctx p} {A : Arith X} (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ) :
    Free Φ (fun l j => τ (f l j)) := by
  intro v hv hfix
  obtain ⟨hD, hu⟩ := hT.2.2.2.2.2 v hv τ τ hP.1 hP.1 hfix
  exact tw_act_one T v hD fun u => τ.injective (hu u).symm

open Classical in
theorem exists_isQ_of_embedding₂ {X : Ctx p} {A : Arith X} (Φ : Fam A) (T : Pre0 A) (τ : T.KK →+* Φ.C 0) :
    ∃ q, Φ.IsLiftingSection T τ q :=
  ⟨fun σ => if h : ∃ d, Φ.Cov T τ σ d then h.choose else 1, fun σ h => by
    simp only [dif_pos h]; exact h.choose_spec⟩

end
end AbsoluteGrothendieck.LevelTower.Tw
