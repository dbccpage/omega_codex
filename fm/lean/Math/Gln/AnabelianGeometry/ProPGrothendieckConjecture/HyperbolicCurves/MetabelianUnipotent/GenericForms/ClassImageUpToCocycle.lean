import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.EigenrowBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q) (ψ : P →* Q) (e : X.Au → Q)
def isClassImageUpToCocycle (z : A₀.P) (z' : A.P) : Prop := ∃ q, HoldsNearIdentity₃ X fun s => ∀ g ∈ A₀.J, ∀ g' ∈ A.J, ∀ κ, s • z.1 = g • z.1 → s • z'.1 = g' • z'.1 → A.IsCompatibleAutomorphismPair s κ → A.π g' * q = κ q * e s * ψ (A₀.π g)
def keepsWeightOneWithNearCocycle : Prop := Continuous ψ ∧ (∀ l, A.HasWeight₂ ⊤ 1 l → A₀.HasWeight₂ ⊤ 1 (l ∘ ψ)) ∧ ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ t ∈ X.PointwiseFixingSubgroup S, ∀ κ, A.IsCompatibleAutomorphismPair s κ → e (s * t) = κ (e t) * e s
end
def linkedClassLineCondition : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => NoBasePointOverMarkedValues A₀ u → ∀ S ∈ A₀.𝓩, ∀ ψ e, keepsWeightOneWithNearCocycle A₀ A ψ e → L3 A₀ A u fun z z' => (∃ k, z k ∈ S ∧ IsParallelPair A₀ A u (z k) (z' 0)) ∧
  ((∃ l, A.HasWeight₂ ⊤ 1 l ∧ A₀.bz 1 (u l - l ∘ ψ) ≠ 0) → isClassImageUpToCocycle A₀ A ψ e (z 0) (z' 0) → IsParallelPair A₀ A u (z 1) (z' 0))
theorem frequentParallelPair_of_linkedClassLineCondition (h : linkedClassLineCondition) : FrequentParallelPair := fun p _ Y St O n x sy ch X A tg nc eO Y₀ S₀ A₀ u t0 n0 nh h6 uq nb S hS => by
  obtain ⟨l, m, V, G, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h p Y St O n x sy ch X A tg nc eO Y₀ S₀ A₀ u t0 n0 nh h6 uq nb S hS 1 1 ⟨continuous_const, fun l w => by
    have o : l 1 = 0 := by simpa using (w.1.2.2.2 1 trivial 1 trivial).2
    rw [show l ∘ ⇑(1 : Y₀.Q →* Y.Q) = 0 from funext fun _ => o]
    exact ⟨⟨continuousOn_const, continuousOn_const, rfl, by simp⟩, ∅, Set.finite_empty, fun s _ κ _ a _ => by rw [Pi.zero_apply, Pi.zero_apply, padicAbsGalois_smul_def, map_zero, mul_zero]⟩, ∅, Set.finite_empty, by simp⟩
  exact ⟨l, m, V, G, a1, a2, a3, a4, a5, a6, a7, fun z j b c d => (a8 z j b c d).1⟩
end ProPGrothendieck.HyperbolicCurves
