import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.Part02

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem proP_of_injective_continuous_hom {p : ℕ} [Fact p.Prime] {A B : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [Pf B] (i : A →* B) (c : Continuous i) (j : Function.Injective i) (h : CuspidalExtension.IsProPGroup₃ p B) : SecondMomentDistributions.ProP p A := fun N o _ => by
  obtain ⟨S, s, e⟩ := (c.isClosedEmbedding j).isInducing.isOpen_iff.1 o
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s (map_one i ▸ e.ge N.one_mem)
  obtain ⟨k, u⟩ := h W.toOpenSubgroup
  have a : N.index ∣ (W.toSubgroup.comap i).index := Subgroup.index_dvd_of_le fun x m => e.le (w m)
  rw [Subgroup.index_comap] at a
  exact ((Nat.dvd_prime_pow Fact.out).1 ((a.trans (Subgroup.relIndex_dvd_index_of_normal _ _)).trans u.dvd)).imp fun _ => And.right
theorem inertiaActionGroupTheorem_zero_of (k1 : K1) (cc : MarkedExtensions₂.SurfaceGroupCuspidalElements) (uf : MarkedExtensions₂.MovingCuspBasicProperties) (ex : MarkedExtensions₂.FrameExtendsToAllLevels) (tq : TwoStepPuncturingDataExists) (g0 : G0) (g2 : G2) (rt : CuspTowerSemisimplePointStatement) (tl : TripodInertiaStatement) (sz : CharacterPointExists) : InertiaActionGroupTheorem 0 := by
  intro p _ g X D o fr _ H s oH cs gl i iv
  obtain ⟨U⟩ := (ex p g 0 X D fr).1 0 X .base
  obtain ⟨V⟩ := (ex p g 0 X D fr).1 1 U.fo (.up .base U)
  obtain ⟨Y⟩ := tq p g X D o fr U V
  have := movingCuspNormalizer_profinite cc U
  have cb : Continuous (nb U) := (X.M.π.comp U.A.N.π).continuous.comp continuous_subtype_val
  have sb : Function.Surjective (nb U) := X.M.surj.comp (movingCuspNormalizer_surjective cc U)
  have : CompactSpace (padicInertiaSubgroup p) := isCompact_iff_compactSpace.1 (padicInertiaSubgroup_closed p).isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen oH).isCompact
  have : Pf H := {}
  let E : Subgroup (H × MovingCuspNormalizer U) := (s.comp (.fst _ _)).eqLocus ((nb U).comp (.snd _ _))
  have : CompactSpace E := isCompact_iff_compactSpace.1 (isClosed_eq (cs.comp continuous_fst) (cb.comp continuous_snd)).isCompact
  obtain ⟨σ, cσ, hσ⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p H E ((MonoidHom.fst _ _).comp E.subtype) oH (continuous_fst.comp continuous_subtype_val) (fun t => (sb (s t)).elim fun x e => ⟨⟨(t, x), e.symm⟩, rfl⟩) (by
    have := MeasureValuedCocycles.profinite_ker_of_continuous _ (X.M.π.comp U.A.N.π).continuous
    have : CompactSpace ((MonoidHom.fst _ _).comp E.subtype).ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).isCompact
    exact proP_of_injective_continuous_hom (((MovingCuspNormalizer U).subtype.comp ((MonoidHom.snd _ _).comp (E.subtype.comp (Subgroup.subtype _)))).codRestrict _ fun x => x.1.2.symm.trans ((congrArg s x.2).trans (map_one s)))
      ((continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
      (fun x y e => Subtype.ext (Subtype.ext (Prod.ext (x.2.trans y.2.symm) (Subtype.ext (by injection e))))) (uf p g 0 X U).2.2.2.2.2)
  let t : H →* MovingCuspNormalizer U := (MonoidHom.snd _ _).comp (E.subtype.comp σ)
  have ct : Continuous t := continuous_snd.comp (continuous_subtype_val.comp cσ)
  have e : ∀ x, nb U (t x) = s x := fun x => (σ x).2.symm.trans (congrArg s (hσ x))
  refine tl p H Y.T Y.S (Y.τ.comp t) (X.χ.comp s) o oH ?_ (X.ct.comp cs) (fun x k => by have := Y.ex (t x) k; rwa [e] at this) i fun h c => (sz p H h o oH c).imp fun ζ z => ⟨z, ?_⟩
  · refine (Y.t.continuous.isClosedEmbedding Y.inj).isEmbedding.continuous_iff.2 ?_
    exact (continuous_kernelConj_apply _ (Y.l.continuous.comp (ct.comp continuous_fst)) (Y.t.continuous.comp continuous_snd)).congr fun z => (Y.act _ _).symm
  have w := ((k1 p H).2.2.2 _ t ct).2.1 ζ z.1
  refine rt p g X D o fr U V Y _ (g0 p g X D o fr gl) (g2 p g X D o fr gl U V).1 (g2 p g X D o fr gl U V).2 w fun f a b x m => commutesModuloSubgroup_comap_ker k1 cb sb w (G := D.map X.M.π.toMonoidHom) ?_ f a b x ⟨_, m, rfl⟩
  convert iv h ζ c z using 1
  ext f; exact congrArg ζ (funext fun x => congrArg f (e x))
end ProPGrothendieck.IR.J2
