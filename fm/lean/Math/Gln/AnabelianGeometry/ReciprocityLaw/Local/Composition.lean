import Gln.AnabelianGeometry.ReciprocityLaw.Local.PadicGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] {X : Extension K} {g : ℕ}

theorem Chart.isCurve_iff (c : Chart p X) (model : CurveIffModel) (descends : CurveDescends p)
    (ascends : CurveAscends p) (hp : p ≠ 2) (hg : 2 ≤ g) (hX : X.HasType g 0) :
    X.IsCurve ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p c.π.ker.subtype c.π (nl _) g True := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CompactSpace c.π.ker :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c.continuous).isCompact
  obtain ⟨cusps, a, b, h⟩ := c.hasType_iff.1 hX
  have m : Matching p X c.π.ker.subtype c.π (nl _) := ⟨c.θ.toRingEquiv, .refl _, c.isOpen,
    continuous_subtype_val, Subtype.val_injective, Subgroup.range_subtype _, c.continuous, c.surjective,
    c.apply, by simp [cusps]⟩
  exact (model K X).trans
    ⟨fun ⟨M⟩ => ascends hp K X _ _ _ _ _ g 0 a b _ _ m (by omega) h rfl (fun _ i => i.elim0) M,
      descends K X _ _ _ _ _ g 0 _ m⟩

theorem localLawOver_of [FiniteDimensional ℚ_[p] K] (model : CurveIffModel) (weights : WeightsAgree p)
    (curves : WeightsOfCurves p) (descends : CurveDescends p) (ascends : CurveAscends p)
    (graphs : GraphsAgree p) (hp : p ≠ 2) (hg : 2 ≤ g) : LocalLawOver p K g := by
  obtain ⟨θ⟩ : Nonempty (AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p) := ⟨IsAlgClosure.equiv ..⟩
  have surface {X : Extension K} (c : Chart p X) (hX : X.HasType g 0) :
      ∃ a b : Fin g → c.π.ker, AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ p c.π a b :=
    let ⟨_, a, b, h⟩ := c.hasType_iff.1 hX; ⟨a, b, c.isOpen, c.continuous, c.surjective, hg, h⟩
  have dichotomy {X : Extension K} (c : Chart p X) (hX : X.HasType g 0)
      (h : ∀ R, X.LayerWeightsZeroOne c.ι R) {R} (h₁ : X.LayerHasWeight c.ι R 1) :
      X.IsCurve ∧ ¬ X.IsGraphOfCurves g ∨ X.IsGraphOfCurves g ∧ ¬ X.IsCurve := by
    obtain ⟨a, b, hB⟩ := surface c hX
    obtain ⟨ψ, U, hU, h0, hψ, hχ⟩ := ((weights K X c).2 R 1).1 h₁
    rw [c.isCurve_iff model descends ascends hp hg hX, graphs hp K X c g]
    exact AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds p hp _ _ c.π g a b hB ((weights K X c).1.1 h)
      ⟨_, ψ, U, R.isOpen.preimage continuous_subtype_val, hU, h0, hψ, by simpa only [pow_one] using hχ⟩
  have converse {X : Extension K} (c : Chart p X) (hX : X.HasType g 0)
      (h : X.IsCurve ∨ X.IsGraphOfCurves g) (R) :
      X.LayerWeightsZeroOne c.ι R ∧ X.LayerHasWeight c.ι R 0 ∧ X.LayerHasWeight c.ι R 1 := by
    obtain ⟨a, b, hB⟩ := surface c hX
    rw [c.isCurve_iff model descends ascends hp hg hX, graphs hp K X c g] at h
    obtain ⟨hW, both⟩ := curves hp _ _ c.π g a b hB h
    simp only [(weights K X c).2]
    exact ⟨(weights K X c).1.2 hW R, both _ (R.isOpen.preimage continuous_subtype_val)⟩
  refine ⟨fun X ι hX => ?_, fun X hX h => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Charts.exists_chart X ι
    tfae_have 1 → 2 := converse c hX
    tfae_have 2 → 3 := fun h => ⟨fun R => (h R).1, ⊤, (h ⊤).2.2⟩
    tfae_have 3 → 1 := fun ⟨h, _, h₁⟩ => (dichotomy c hX h h₁).imp And.left And.left
    tfae_finish
  · have hW := converse (Charts.chart θ X) hX (.inl h.1)
    exact (dichotomy _ hX (fun R => (hW R).1) (hW ⊤).2.2).elim (·.2 h.2) (·.2 h.1)
  · obtain ⟨E, _, _, _, _, _, _, π, a, b, G, ⟨⟨-, hc, hs, -, h⟩, -⟩, hG, -⟩ :=
      AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedProfiniteNodalExistsGenus_holds p hp _ g (Charts.isOpen_range θ) hg
    exact ⟨_, (Charts.extensionChart hc hs).hasType_iff.2 ⟨rfl, a, b, h⟩,
      (graphs hp K _ (Charts.extensionChart hc hs) g).2 ⟨_, G, hG⟩⟩

end
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
