import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigImageOnOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigImageTheorems
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Frame

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open AnabelianReciprocityLaw

variable {p : ℕ} [Fact p.Prime]

theorem hasBigImage_of_spans_of_traces {P G : Type} [Group P] [TopologicalSpace P] [Group G] {α : G →* MulAut P}
    (spans : ProPGrothendieck.BigImage₂.BigImageAtGeneralCharacters p α) (traces : ProPGrothendieck.BigImage₂.NoLineKeepsTraces p α) : HasBigImage p α := by
  have torelli (N : Subgroup G) : ProPGrothendieck.BigImage₂.ActsByTorelliElements p α N ↔ N ≤ torelliPart p α :=
    ⟨fun h γ hγ l y => l.toMonoidHom.eq_iff.2 (h γ hγ y l.toMonoidHom l.continuous),
      fun h γ hγ y l hl => l.eq_iff.1 (h hγ ⟨l, hl⟩ y)⟩
  obtain ⟨S, hS, spans⟩ := spans _ ((torelli _).2 le_rfl) fun N => (torelli N).1
  refine ⟨⟨S, fun y hy => not_forall.1 fun h => hS y hy fun l hl => h ⟨l, hl⟩, fun ψ hψ ne r ρ hρ => ?_⟩,
    fun N l normal le => traces N l normal ((torelli N).2 le)⟩
  simpa only [ProPGrothendieck.BigImage₂.HasBigAdjointSpan, Fintype.card_fin] using spans ψ hψ ne r ρ hρ

theorem hasBigImage_level (Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E : Type} [Group E] [TopologicalSpace E] [ProPGrothendieck.MeasureValuedCocycles.Pf E] {κ : E →* MulAut Y.Q}
    (cont : Continuous fun z : E × Y.Q => κ z.1 z.2) (weights : ProPGrothendieck.MonodromyTensorLemmas.Kw p κ) (G : OpenSubgroup E)
    (inner : ∀ q, ∃ e : G.toSubgroup, κ e = MulAut.conj q) (V : OpenSubgroup Y.Q) (normal : V.toSubgroup.Normal)
    (six : 6 ≤ V.toSubgroup.index) {α : G.toSubgroup →* MulAut V.toSubgroup} (hα : ∀ e y, (α e y).1 = κ e y) :
    HasBigImage p α := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf G.toSubgroup := ProPGrothendieck.CuspidalExtension.profinite_openSubgroup G
  obtain ⟨x, y, surface⟩ := ProPGrothendieck.BigImage₂.exists_surface_generators_of_openSubgroup Y V
  let Z : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p :=
    { Q := V.toSubgroup, q4 := isCompact_iff_compactSpace.1 V.isClosed.isCompact, g := _, a := x, b := y, odd := Y.odd,
      pro := ProPGrothendieck.SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y _ V.isOpen, sf := surface }
  replace cont : Continuous fun z : G.toSubgroup × V.toSubgroup => α z.1 z.2 := continuous_induced_rng.2 <|
    (cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)).congr fun z => (hα z.1 z.2).symm
  have cite {T} (h : ProPGrothendieck.BigImage₂.ForAllWeightedActions T) : T p Z G.toSubgroup α := h p Z G.toSubgroup α cont (ProPGrothendieck.MonodromyTensorLemmas.M.weight_condition_restrict_open hα weights)
    (Nat.succ_le_succ (six.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt Y.sf.1))))
  obtain ⟨a, mem, l, hl, fixed, unit⟩ := ProPGrothendieck.BigImage₂.exists_root_of_inner_on_proper_layer (V := V) (by omega)
  obtain ⟨e, he⟩ := inner a
  replace he : α e = MulAut.conjNormal a :=
    MulEquiv.ext fun z => Subtype.ext ((hα e z).trans (DFunLike.congr_fun he z.1))
  have root : ProPGrothendieck.BigImage₂.HasRootOfInnerSeenByFixedForm p α := ⟨e, ⟨_, mem⟩, l, hl, by rw [he, ← map_pow]; exact MulEquiv.ext fun _ => Subtype.ext rfl,
    fun z => by rw [he, fixed], unit⟩
  exact hasBigImage_of_spans_of_traces (cite ProPGrothendieck.BigImage₂.bigImageOnProperLayers_holds root) (cite ProPGrothendieck.BigImage₂.noLineKeepsTracesUnderWeights_holds)

theorem weilHasBigLayers (framed : Weights.WeilIsFramed p) : WeilHasBigLayers p := by
  intro g K _ _ X hX
  have F := framed g K X hX
  obtain ⟨a, b, surface⟩ := F.generators
  refine ⟨fun G V α le six hα => ?_, ?_⟩
  · have cont : Continuous fun z : X.E × X.Δ => MulAut.conjNormal z.1 z.2 :=
      continuous_induced_rng.2 ((continuous_fst.mul continuous_snd.subtype_val).mul continuous_fst.inv)
    exact hasBigImage_level { Q := X.Δ, g := g, a := a, b := b, odd := F.odd, pro := F.surface.1, sf := surface }
      (κ := MulAut.conjNormal) cont F.norms G (fun q : X.Δ => ⟨⟨q, le q.2⟩, MulAut.conjNormal_val⟩) V.toOpenSubgroup
      V.isNormal' six hα
  obtain ⟨μ, ⟨-, cup⟩, near⟩ := F.cyclotomic a b surface
  obtain ⟨l, m, hl, hm, one⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one surface
  filter_upwards [(X.continuous.tendsto' 1 1 X.proj.map_one).eventually near] with e near fixes
  have fix {l : X.Δ →* Multiplicative ℤ_[p]} (hl : Continuous l) : ∀ y, l (MulAut.conjNormal e y) = l y := fixes ⟨l, hl⟩
  have same : ProPGrothendieck.om p (MulAut.conjNormal e ∘ a) (MulAut.conjNormal e ∘ b) l m = ProPGrothendieck.om p a b l m := by
    simp only [ProPGrothendieck.om, Function.comp_apply, fix hl, fix hm]
  rw [cup e (MulAut.conjNormal e) (fun _ => rfl) l m hl hm, one, mul_one, near] at same
  exact Units.ext same

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
