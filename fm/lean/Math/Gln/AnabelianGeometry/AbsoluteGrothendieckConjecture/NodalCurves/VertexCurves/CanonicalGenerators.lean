import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.CanonicalGeneratorChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.RootsOfUnitySystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Fd : Type} [Group Fd] [TopologicalSpace Fd] [IsTopologicalGroup Fd] [CompactSpace Fd] [T2Space Fd]
  [TotallyDisconnectedSpace Fd]

theorem nu_v (hg : CurveGroupExists p) (hpow : Pow_Cut p) {J : Type} (π' : GaM M →* Fd)
    (S : Finset (Place (Qb p) M)) (hG : Grp p S π') (bb : J → Place (Qb p) M) {ε ε0 : ℕ → Qb p}
    (hε : Eps p ε) (hε0 : Eps p ε0) (y x : J → Fd) {u : ℤ_[p]ˣ}
    (hu : ∀ c : J, ∃ d : Fd, IsPadicPower₄ p (y c) u (d⁻¹ * x c * d))
    (hc : ∀ c : J, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ0 : GaM M),
      NuO p ε0 (bb c) O γ0 ∧ IsConj (π' γ0) (x c)) :
    ∃ h : ℤ_[p]ˣ, ∀ c : J, ∃ (γ : GaM M) (w : Fd),
      IsCanonicalGeneratorAt₂ p ε (bb c) γ ∧ IsPadicPower₄ p (y c) h w ∧ IsConj (π' γ) w := by
  obtain ⟨b, hb⟩ := exists_unit_rootsOfUnitySystem_eq_pow hε0 hε
  have hF : ProP p Fd := ((hg (Qb p) M (AlgebraicClosure M) S).2.2 Fd π' hG).1
  refine ⟨u * b⁻¹, fun c => ?_⟩
  obtain ⟨O, γ0, hν0, hconj⟩ := hc c
  obtain ⟨γ, hγ⟩ := ((hg (Qb p) M (AlgebraicClosure M) S).2.2 Fd π' hG).2 ε hε (bb c) O hν0.1.1
  have h1 : IsPadicPower₄ p (π' γ) b (π' γ0) := nu_change hpow hG.1 hF hε hb hγ hν0
  obtain ⟨d, hd⟩ := hu c
  obtain ⟨s, hs⟩ := isConj_iff.1 hconj
  have h2 : IsPadicPower₄ p (π' γ0) (b⁻¹ : ℤ_[p]ˣ) (π' γ) := padicPower_symm h1
  have e0 : π' γ0 = (s⁻¹ * d) * (d⁻¹ * x c * d) * (s⁻¹ * d)⁻¹ := by
    rw [← hs]
    group
  rw [e0] at h2
  have h3 := padicPower_conj (s⁻¹ * d)⁻¹ h2
  rw [show (s⁻¹ * d)⁻¹ * ((s⁻¹ * d) * (d⁻¹ * x c * d) * (s⁻¹ * d)⁻¹) * (s⁻¹ * d)⁻¹⁻¹ =
    d⁻¹ * x c * d by group] at h3
  have h4 := padicPower_trans hd h3
  refine ⟨γ, _, ⟨O, hγ⟩, ?_, isConj_iff.2 ⟨(s⁻¹ * d)⁻¹, rfl⟩⟩
  rw [Units.val_mul]
  exact h4

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
