import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem fam_tr (T : BranchedGaloisCover k Q) {K : Type} [Field K] [Algebra k K] (ac : Q → K → K) (e : K ≃ₐ[k] T.KK)
    (he : ∀ d z, e (ac d z) = T.af d (e z)) (Y : Subgroup Q → IntermediateField k K)
    (h : ∀ V : Subgroup Q, IsOpen (V : Set Q) → V.Normal → ((∀ N : Subgroup Q, IsOpen (N : Set Q) → N ≤ V → Y V ≤ Y N) ∧
      (∀ d, ∀ z ∈ Y V, ac d z ∈ Y V) ∧ ∀ d, (∀ z ∈ Y V, ac d z = z) ↔ d ∈ V) ∧ ∃ n ≤ V.index * (g - 1) + 1, IsFunctionFieldOfGenus k (Y V) n) :
    T.Fam g fun V => (Y V.toSubgroup).map (e : K →ₐ[k] T.KK) := by
  refine ⟨fun N V hle => IntermediateField.map_mono _ ((h _ V.isOpen' V.isNormal').1.1 _ N.isOpen' hle), fun V => ?_⟩
  obtain ⟨⟨-, h2, h3⟩, n, hn, h4⟩ := h _ V.isOpen' V.isNormal'
  refine ⟨?_, fun d => Iff.trans ⟨fun h5 z hz => e.injective ?_, ?_⟩ (h3 d), n, hn, ?_⟩
  · rintro d _ ⟨z, hz, rfl⟩
    exact ⟨_, h2 d z hz, he d z⟩
  · exact (he d z).trans (h5 _ ⟨z, hz, rfl⟩)
  · rintro h5 _ ⟨z, hz, rfl⟩
    exact (he d z).symm.trans (congrArg e (h5 z hz))
  · exact ((genusBasicProperties_holds k _ _ n h4).1 (RingEquiv.refl k) ((Y V.toSubgroup).equivMap (e : K →ₐ[k] T.KK)).toRingEquiv
      (fun c => ((Y V.toSubgroup).equivMap (e : K →ₐ[k] T.KK)).commutes c) n).2 rfl
variable {p Q a b} {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ1 : G1 →* MulAut Q} {ρ : H0 →* MulAut Q}
abbrev fam_base (h : IsOddProPSurfaceGroup p a b) (h1 : GalHypS p H0 Q ρ) (h2 : OnlyWeightsZeroOne p ρ) (h3 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) : ClosedSurfaceGroupGalois.L0.Base p :=
  { H0 := H0, F := Q, ρ := ρ, g := g, α := a, β := b, hyp := ⟨h1, h.2.2, h3⟩, w01 := h2 }
abbrev fam_arith (h : IsOddProPSurfaceGroup p a b) (h1 : GalHypS p H0 Q ρ) (h2 : OnlyWeightsZeroOne p ρ) (h3 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) (ha : CurveSurfaceGroup.Act p ρ1 ρ) :
    CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith (fam_base h h1 h2 h3) :=
  { G1 := G1, G1_open := ha.1, ρ1 := ρ1, cont := ha.2.1, mem := ha.2.2.1, res := ha.2.2.2
    ht := PuncturedLineInertia.langFixedVectorBasis_holds p G1 H0 Q ρ1 ρ ha (ClosedSurfaceTowers.CompleteCurveRecognition.as_fg h.2.1 h.2.2) h1.2.2.2.2.2 }
end ProPGrothendieck
