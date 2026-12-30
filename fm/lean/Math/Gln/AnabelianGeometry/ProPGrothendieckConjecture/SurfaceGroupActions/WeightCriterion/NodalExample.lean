import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem sf_val_of_surfSys_top {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (h : SurfSys p ⊤ g a b) :
    IsProPSurfaceGroup p (fun i => (a i).1) (fun i => (b i).1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun P _ _ hP α β hr => ?_⟩
  · have := congrArg (⊤ : Subgroup Q).subtype h2
    rw [map_list_prod, List.map_ofFn] at this
    exact this
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial),
      ⟨t1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext t2, funext t3⟩, fun u ⟨u1, u2, u3⟩ => ?_⟩
    rw [← ht (u.comp (⊤ : Subgroup Q).subtype) ⟨u1.comp_continuous continuous_subtype_val, congrFun u2, congrFun u3⟩]
    rfl

theorem exists_action_of_hasNode (di : ExtensionDictionary) (dn : NoStableClassDictionary) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) (h : NodalSurfaceGroup.IsCyclotomicSurfaceExtension p π a b) (n : NodalSurfaceGroup.HasNode π) :
    ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Y.g = g ∧ Z.IsExactOpenImage ∧ Z.HasWeightsZeroOne₂ ⊤ ∧ (∀ e, Z.H2 e) ∧ ¬ Z.HasNoStableCyclicClass ⊤ := by
  obtain ⟨pr, hpr⟩ : ∃ pr, Γ.subtype.comp π = pr := ⟨_, rfl⟩
  have hΓ : pr.range = Γ := by
    rw [← hpr, MonoidHom.range_comp, MonoidHom.range_eq_top.2 h.2.2.1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  subst hΓ
  have hπ : pr.rangeRestrict = π := MonoidHom.ext fun e => Subtype.ext (DFunLike.congr_fun hpr e).symm
  subst hπ
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h
  have : CompactSpace pr.rangeRestrict.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h2).isCompact
  let Y : ClosedProPSurfaceGroup p := { Q := pr.rangeRestrict.ker, g := g, a := fun i => (a i).1, b := fun i => (b i).1, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out h4, sf := sf_val_of_surfSys_top h5 }
  let Z : Ac Y := { E := E, j := pr.rangeRestrict.ker.subtype, κ := MulAut.conjNormal, pr := pr
                    con := ⟨continuous_subtype_val, Subtype.val_injective, continuous_subtype_val.comp h2⟩
                    inn := fun e q => ⟨rfl, congrArg Subtype.val q.2⟩ }
  have ex : Z.IsExactOpenImage := ⟨((Subgroup.range_subtype _).trans pr.ker_rangeRestrict).symm, h1⟩
  have D := di p Y Z (MulEquiv.refl _) ex fun _ => rfl
  refine ⟨Y, Z, rfl, ex, D.2.2.2.2.1.2 h7, fun e => (D.2.2.2.2.2 e).2 (h6 e), fun s => ?_⟩
  obtain ⟨c, hc, hf⟩ := n
  exact (dn p Y Z (MulEquiv.refl _) ex fun _ => rfl).1 s c hc (fun ⟨i, _⟩ => i.elim0) hf

theorem smoothNodalFibreExamples_of_noStableClassDictionary : N0 → N1 → ExtensionDictionary → NoStableClassDictionary → SettingCounterexampleExists → SmoothNodalFibreExamples := by
  intro n0 n1 di dn mu p hp r h2 hr
  constructor
  · by_contra H
    refine mu p r hp.out h2 hr (n0 _ fun p' _ Y Z W K _ _ _ _ _ F D π a b c d e f g hp' hg o _ _ n h _ => (H ?_).elim)
    subst hp'
    have N := n1 p' Y Z W K F D π a b c d e f g
    refine ⟨Y, Z, W, hg, N.2.2.2.1 h, fun x hx tx ε hε => ?_, N.2.2.1.1 n⟩
    obtain ⟨U, hU, oU, s⟩ := N.2.1 o x hx tx ε hε
    exact ⟨U, hU, N.1 U hU oU, s⟩
  · obtain ⟨E, _, _, _, _, _, _, π, a, b, hW, -, -, hC⟩ := (CharacterOnH2FromWeights.weightedExtensionsExist_holds p h2 ⊤ r isOpen_univ hr).1
    obtain ⟨Γ, a0, b0, -, -, h, n, -⟩ := CharacterOnH2FromWeights.circleGivesChiOnOpenNormal_holds p h2 ⊤ E π r a b hW hC
    have : CompactSpace (NodalSurfaceGroup.Over π Γ) := isCompact_iff_compactSpace.1
      ((Subgroup.isClosed_of_isOpen _ h.1).preimage (continuous_subtype_val.comp hW.2.1)).isCompact
    exact exists_action_of_hasNode di dn h2 _ a0 b0 h n
end ProPGrothendieck.SurfaceActionWeightCriterion
