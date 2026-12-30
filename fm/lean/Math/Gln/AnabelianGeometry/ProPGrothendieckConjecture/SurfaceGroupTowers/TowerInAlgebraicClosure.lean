import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.AbsoluteGaloisSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
variable (p : ℕ) [Fact p.Prime]
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem rep_ex (T : BranchedGaloisCover k Q) : Nonempty (TowerInAlgebraicClosure₂ T) := by
  obtain ⟨n, _, _, _, -⟩ := T.curveCondition
  have hF : ProfiniteSurfaceGroupLocal.Fix T.af (fx k T.af ⊤).val := fun z =>
    ⟨fun h => ⟨⟨z, (tower_mem_fixedField_top_iff T z).2 h⟩, rfl⟩, fun ⟨m, e⟩ d => e ▸ (tower_mem_fixedField_top_iff T m.1).1 m.2 d⟩
  obtain ⟨ι, ρ, hc, hs, hj, h1, -, h3, h4⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k (fx k T.af ⊤) Q Q T.KK T.af _ (MonoidHom.id Q) T.lin hF
    continuous_id Function.surjective_id fun f hf => T.inj (hf.trans (map_one T.af).symm)
  have he : ∀ γ z, ι (T.af (ρ γ) z) = γ (ι z) := fun γ z => by
    obtain ⟨f, hf⟩ := h1 γ
    rw [h3 γ f hf]
    exact hf z
  refine ⟨⟨fx k T.af ⊤, _, ι, ρ, IntermediateField.fieldRange_val _, fun z => (hF z).symm, hj, hc, hs, he, fun w => ⟨?_, fun h => ?_⟩⟩⟩
  · rintro ⟨z, rfl⟩ γ hγ
    rw [← he, hγ, map_one]
    rfl
  · refine h4 w fun γ hγ => h γ (h3 γ 1 fun z => ?_)
    rw [map_one, hγ]
    rfl

omit [Fact p.Prime] [T2Space Q] in
theorem rep_unr {T : BranchedGaloisCover k Q} (R : TowerInAlgebraicClosure₂ T) (hP : ProP p Q) (S : Finset (Place k T.KK))
    (hS : ∀ (O : Place k T.KK) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) :
    ∃ S' : Finset (Place k R.M), S'.card ≤ S.card ∧ ∀ γ, FixesMaxProPUnramifiedOutside p S' γ → R.π γ = 1 := by
  classical
  obtain ⟨-, o2, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k R.M Q T.KK T.af R.j T.lin fun z => (R.fix z).symm
  choose v hv using o2
  refine ⟨S.image v, Finset.card_image_le, fun γ hγ => ?_⟩
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {R.π γ}ᶜ)
    isOpen_compl_singleton (Ne.symm h1)
  refine hN (hγ (N.toSubgroup.comap R.π) inferInstance (N.isOpen.preimage R.cont) ?_ fun V O hV hO δ hδ => ?_) rfl
  · rw [Subgroup.index_comap_of_surjective _ R.surj]
    exact hP _ N.isOpen inferInstance
  suffices h : R.π δ = 1 by
    rw [Subgroup.mem_comap, h]
    exact one_mem _
  by_contra hf1
  have hcm : (O.comap R.ι).comap (R.j : R.M →+* T.KK) = V.1 := by
    rw [← hO]
    ext m
    show R.ι (R.j m) ∈ O ↔ algebraMap R.M _ m ∈ O
    rw [R.ovr]
  let O1 : Place k T.KK := ⟨O.comap R.ι, fun c => by
    have h := V.2.1 c
    rw [← hcm] at h
    have e : R.j (algebraMap k R.M c) = algebraMap k T.KK c := R.j.commutes c
    rw [← e]
    exact h, fun h => V.2.2 (by
      rw [← hcm, h]
      rfl)⟩
  obtain ⟨O0, h0, e, he⟩ := hS O1 _ hf1 fun z => by
    show R.ι z ∈ O ↔ R.ι (T.af _ z) ∈ O
    rw [R.eqv]
    exact hδ _
  refine hV (Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩)
  rw [← hv O0, (o3 O0 O1).2 ⟨e, he⟩]
  exact hcm

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem rep_gen {T : BranchedGaloisCover k Q} (R : TowerInAlgebraicClosure₂ T) {n : ℕ} (h : IsFunctionFieldOfGenus k (fx k T.af ⊤) n) : FunctionFieldAdelesRiemannRoch.gen k R.M = n := by
  rw [← R.rng] at h
  let e := (AlgEquiv.ofInjectiveField R.j).symm
  exact ((genusBasicProperties_holds k R.j.fieldRange R.M n h).1 (RingEquiv.refl k) e.toRingEquiv e.commutes _).1 ⟨R.iR, R.iD, R.iS, rfl⟩

variable (k Q) in
theorem rep_of : towerRepresentationExists p k Q := fun T => ⟨rep_ex T, fun R hP => by
  refine ⟨?_, fun n hn => ⟨rep_gen R hn.1, ?_⟩⟩
  · obtain ⟨S, hS⟩ := T.ram
    obtain ⟨S', -, h⟩ := rep_unr p R hP S hS
    exact ⟨S', h⟩
  · obtain ⟨S', hc, h⟩ := rep_unr p R hP ∅ fun O d hd hm => (hd (hn.2 O d hm)).elim
    rwa [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h⟩

end ProPGrothendieck
