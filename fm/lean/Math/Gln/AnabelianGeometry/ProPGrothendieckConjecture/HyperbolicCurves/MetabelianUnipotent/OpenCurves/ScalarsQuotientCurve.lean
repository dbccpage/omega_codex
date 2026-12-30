import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.InducedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A : Cu X P} {A' : Cu X Q} {φ : P →* Q}
theorem cocycle_comp_continuous_hom₂ (c : Continuous φ) {ψ d : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ d) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (ψ ∘ φ) (d ∘ φ) :=
  ⟨((continuousOn_univ.1 z.1).comp c).continuousOn, ((continuousOn_univ.1 z.2.1).comp c).continuousOn, (congrArg ψ (map_one φ)).trans z.2.2.1, fun a _ b _ =>
    ⟨(congrArg ψ (map_mul φ a b)).trans (z.2.2.2 _ trivial _ trivial).1, (congrArg d (map_mul φ a b)).trans (z.2.2.2 _ trivial _ trivial).2⟩⟩
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem continuous_of_proj_eq_comp_quotient (t0 : A.IsProPGroupOfCurve₂) (h : A'.π = φ ∘ A.π) : Continuous φ := by
  obtain ⟨M, C, k, g, eJ, id⟩ := t0
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  refine (g.2.1.isClosedMap.isQuotientMap g.2.1 g.2.2.1).continuous_iff.2 (continuous_of_continuousAt_one (φ.comp k) ?_)
  rw [ContinuousAt, map_one]
  refine ((tendsto_nhds_of_tendsto_nhdsWithin (co_tend A'.mp ⊤)).comp tι).congr fun u => ?_
  obtain ⟨v, a, b⟩ := id (ι u) (eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩))
  rw [h, show u = v from Subtype.ext (AlgEquiv.ext fun x => (hι u x).symm.trans (a x))] at *
  exact congrArg φ b.symm
theorem ns2_bd (hp : p ≠ 2) (t : A.IsProPGroupOfCurve₂) (t' : A'.IsProPGroupOfCurve₂) (cm : A'.IsComposedWith A φ) {Γ Γ' : Subgroup X.Au} (le : Γ' ≤ Γ) (bd : A.SubgroupScalarNearOne Γ) : A'.SubgroupScalarNearOne Γ' := by
  obtain ⟨on, -, ga, -⟩ := galoisActionAndLayers_holds p X hp P A t
  obtain ⟨on', -, ga', -⟩ := galoisActionAndLayers_holds p X hp Q A' t'
  obtain ⟨-, -, eJ, eπ⟩ := cm
  have c := continuous_of_proj_eq_comp_quotient t eπ
  have su : Function.Surjective φ := fun q => (on' q).elim fun s e => ⟨A.π s, (congrFun eπ s).symm.trans e.2⟩
  have gg : ∀ {s κ κ'}, A.IsCompatibleAutomorphismPair s κ → A'.IsCompatibleAutomorphismPair s κ' → ∀ x, φ (κ x) = κ' (φ x) := fun a b x => by
    obtain ⟨g, m, rfl⟩ := on x
    have := (b.2 g (eJ ▸ m)).2.2
    rw [eπ] at this
    exact (congrArg φ (a.2 g m).2.2).symm.trans this
  refine nearOne_mono (nearOne_and bd (ga ⊤).1) fun s ⟨b, κ, g, _⟩ m κ' g' ψ o => ?_
  obtain ⟨a, ha⟩ := b (le m) κ g ⟨ψ.1 ∘ φ, cocycle_comp_continuous_hom₂ c ψ.2.1, fun _ n => (n trivial).elim⟩ fun x h => o (φ x) ⟨trivial, fun l w z =>
    h.2 (l ∘ φ) ⟨cocycle_comp_continuous_hom₂ c z, nearOne_mono (nearOne_and w.2 (ga' ⊤).1) fun _ ⟨e, μ', f, _⟩ μ f' u _ => (congrArg l (gg f' f u)).trans (e μ' f _ trivial)⟩ (cocycle_comp_continuous_hom₂ c z)⟩
  refine ⟨a, fun d z => (ha _ (cocycle_comp_continuous_hom₂ c z)).imp fun _ e => su.forall.2 fun u _ => Eq.trans ?_ (e u trivial)⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, gg g g']
end
theorem nonscalarOfMapToCompleteCurve_of_complete (h : NSc) : NonscalarOfMapToCompleteCurve := by
  rintro p _ Y S _ n x hs ch X A' tg nc rfl nh h6 P _ _ _ _ _ _ B t Q _ _ _ _ _ _ A t' φ cm bd
  exact h p Y S _ n x hs ch X A' tg nc rfl nh h6 P B t Q A t' (ns2_bd Y.odd t' tg cm inf_le_left bd)
end ProPGrothendieck.HyperbolicCurves
