import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.KernelStabilityGeneral

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem fullTowerOfCompleteCurve_of_semilinearStable_general (hG : ClosedSurfaceTowers.QuotientBoundByGenus p) (hX : CurveSurfaceGroup.CurveGroupExists p) (hP : CurveSurfaceGroup.Pow_Cut p) (hC : CurveSurfaceGroup.Sec_Cut p)
    (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q) (hK : fullTowerSemilinearStable p Q a b) : fullTowerOfCompleteCurve p Q a b := by
  classical
  intro hS T R B hF
  have hk := pi_eq_one_iff_fixesMaxProPUnramifiedOutside p Q a b hG hR hS T R hF
  have hg := (((hR T).2 R hS.2.1).2 g hF).1
  have hπ : CurveSurfaceGroup.Grp p (∅ : Finset (Place (Qb p) R.M)) R.π := ⟨R.cont, R.surj, fun γ => (hk γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ _ γ)⟩
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := R.M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) R.M) := inferInstance
  obtain ⟨ε, hε⟩ := (hX (Qb p) R.M (AlgebraicClosure R.M) ∅).1
  obtain ⟨O, hO⟩ := (hP (Qb p) R.M (AlgebraicClosure R.M) ε V hε).1
  obtain ⟨G, s, hGo, -, hs, -, hB, -⟩ := hC R.M (AlgebraicClosure R.M) ∅ (B.image R.ι) V O ⊤ hO isOpen_univ
  obtain ⟨H0, ρ1, ρ, -, hj⟩ := CurveSurfaceGroup.curve_group_action_holds R.M (AlgebraicClosure R.M) Q R.π ∅ G s hGo hπ hs (by simp)
  obtain ⟨α, hα⟩ := CurveSurfaceGroup.as_restr s hs.2.1
  have hi := (algebraMap R.M (AlgebraicClosure R.M)).injective
  have hc : ∀ c, R.ι (algebraMap (Qb p) T.KK c) = algebraMap R.M _ (algebraMap (Qb p) R.M c) := fun c => by
    rw [← R.ovr, R.j.commutes]
  refine ⟨G, ρ1, α, ε, hGo, ⟨hg, fun c => c.elim0, fun W => by simp, R.cont, R.surj, hk, fun z => ?_,
    fun σ => ⟨fun c => hi (by rw [← hα, hs.1]), fun c => c.elim0, s σ, hα σ, hj σ⟩, hε, fun c => c.elim0⟩, fun σ => ?_⟩
  · obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap R.M (AlgebraicClosure R.M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hα, h σ hσ])⟩
  have hM : ∀ w, s σ w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range ↔ w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range := by
    intro w
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨(α σ).symm m, (s σ).injective (by rw [hα, ← hm]; simp)⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, (hα σ m).symm⟩
  have hr : R.ι '' fx (Qb p) T.af ⊤ = (algebraMap R.M (AlgebraicClosure R.M)).range := by
    rw [← R.rng]
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (R.ovr m).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, R.ovr m⟩
  have h1 := hK hS T _ R.ι (s σ) (σ : padicAbsGaloisGroup p).toRingEquiv hF (fun c => by rw [hc, hc]; exact hs.1 σ c)
    (by rw [hr]; exact hM)
  obtain ⟨τ, κ, h2, h3, h4⟩ := (hL T T R R).1 (s σ) hM h1
  have hκ : ∀ d, κ d = ρ1 σ d := fun d => by
    obtain ⟨γ, rfl⟩ := R.surj d
    obtain ⟨γ', h⟩ := CurveSurfaceGroup.as_conj (M := R.M) (s σ) (fun z => ⟨(α σ).symm z, by rw [hα]; simp⟩) γ
    rw [← h4 γ γ' h, hj σ γ γ' h]
  refine ⟨τ, fun c => R.ι.injective ?_, fun d z => by rw [h3, hκ], fun z hz => R.ι.injective ?_⟩
  · rw [h2, hc, hc]
    exact hs.1 σ c
  · rw [h2]
    exact hB σ _ (Finset.mem_image_of_mem _ hz)
end ProPGrothendieck
