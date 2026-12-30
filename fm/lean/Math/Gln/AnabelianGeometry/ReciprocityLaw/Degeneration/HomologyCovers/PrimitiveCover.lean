import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.Magnus
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationRiemann
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open DeRham.Specialisation.Riemann (exists_hom_padicInt)

namespace Magnus
variable {G : Type} [Group G] [TopologicalSpace G] {g ℓ : ℕ} [Fact ℓ.Prime] {a b : Fin g → G}

theorem toZMod_eq_zero_iff {z : ℤ_[ℓ]} : z.toZMod = 0 ↔ ¬ IsUnit z :=
  SetLike.ext_iff.1 PadicInt.ker_toZMod z

theorem continuous_toZMod : Continuous (PadicInt.toZMod (p := ℓ)) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
  filter_upwards [eventually_norm_sub_lt x one_pos] with y hy
  rwa [← sub_eq_zero, ← map_sub, toZMod_eq_zero_iff, PadicInt.not_isUnit_iff]

theorem exists_lift (h : IsSurfacePresentation a b Fin.elim0) {η : G → ZMod ℓ} (hc : Continuous η)
    (hm : ∀ x y, η (x * y) = η x + η y) :
    ∃ μ : G → ℤ_[ℓ], Continuous μ ∧ (∀ x y, μ (x * y) = μ x + μ y) ∧ ∀ x, (μ x).toZMod = η x := by
  obtain ⟨μ, hc', hm', hμ⟩ := exists_hom_padicInt ℓ h fun s => (η (Sum.elim a b s)).val
  exact ⟨μ, hc', hm', congrFun <| (existsUnique_class h _).unique (y₁ := PadicInt.toZMod ∘ μ)
    ⟨continuous_toZMod.comp hc', by simp [hm'],
      fun s => by rw [Function.comp_apply, hμ, map_natCast, ZMod.natCast_zmod_val]⟩
    ⟨hc, hm, fun _ => rfl⟩⟩

theorem extend_mem_homs {E : Type} [Group E] [TopologicalSpace E] {i : G →* E}
    (hi : Topology.IsEmbedding i) {μ : G → ℤ_[ℓ]} (hc : Continuous μ)
    (hm : ∀ x y, μ (x * y) = μ x + μ y) : Function.extend i μ 0 ∈ homs ℤ_[ℓ] i.range ∅ := by
  refine ⟨?_, ?_, Function.extend_apply' _ _, by simp⟩
  · rwa [i.coe_range, ← Set.image_univ, hi.continuousOn_image_iff, continuousOn_univ,
      Function.extend_comp hi.injective]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [← map_mul, hi.injective.extend_apply, hm]

private theorem presentation_iff :
    IsSurfacePresentation a b Fin.elim0 ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b Fin.elim0 := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

theorem exists_presentation [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (h : IsSurfacePresentation a b Fin.elim0) (hg : 2 ≤ g)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ (g : ℕ) (a b : Fin g → U), 2 ≤ g ∧ IsSurfacePresentation a b Fin.elim0 := by
  have := U.quotient_finite_of_isOpen hU
  have hd : 0 < U.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨a', b', h', -⟩ :=
    AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType AbsoluteGrothendieck.CurveGroupType.openSubgroupHasType_holds G g a b U (by omega) (presentation_iff.1 h) hU
  exact ⟨_, a', b', Nat.succ_le_succ (Nat.mul_pos hd (by omega)), presentation_iff.2 h'⟩

end Magnus

open Magnus in
theorem exists_unit_on_powers {K : Type} [Field K] {X : Extension K} (hX : X.IsClosedSurface)
    {P : Subgroup X.E} (hP : IsOpenIn P X.Δ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ∃ S, IsOpenIn S X.Δ ∧ ∃ μ ∈ homs ℤ_[ℓ] S ∅, (∃ z, IsUnit (μ z)) ∧
      ∀ x, ∀ f ∈ homs ℤ_[ℓ] P ∅, f x = 1 → ∃ n : ℕ, IsUnit (μ (x ^ n)) := by
  obtain ⟨_, hg, _, _, c, h, -⟩ := hX
  obtain rfl : c = Fin.elim0 := Subsingleton.elim _ _
  let G := P.subgroupOf X.Δ
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hP.isOpen).isCompact
  obtain ⟨g, a, b, hg, h⟩ := exists_presentation h hg G hP.isOpen
  obtain ⟨S, η, hη, powers⟩ := primitivePowers G g ℓ a b hg hℓ h
  obtain ⟨_, _, _, -, hS⟩ := exists_presentation h hg S.toSubgroup S.isOpen
  obtain ⟨μ, hc, hm, hμ⟩ := exists_lift (η := fun x => η x.1) hS
    (hη.1.comp_continuous continuous_subtype_val Subtype.prop) fun x y => hη.2.1 x x.2 y y.2
  let j := G.subtype.comp S.toSubgroup.subtype
  have hj : Topology.IsOpenEmbedding j :=
    hP.isOpen.isOpenEmbedding_subtypeVal.comp S.isOpen.isOpenEmbedding_subtypeVal
  let i := X.Δ.subtype.comp j
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal.comp hj.isEmbedding
  have key (x : G) (f : G → ℤ_[ℓ]) (hc : Continuous f) (hm : ∀ x y, f (x * y) = f x + f y)
      (hx : f x = 1) : ∃ n : ℕ, IsUnit (Function.extend i μ 0 (x.1.1 ^ n)) := by
    obtain ⟨n, hn⟩ := powers x (PadicInt.toZMod ∘ f) ⟨(continuous_toZMod.comp hc).continuousOn,
      fun x _ y _ => by simp [hm], fun _ h => (h trivial).elim, fun _ h => h.elim⟩ (by simp [hx])
    refine ⟨n, ?_⟩
    rwa [show x.1.1 ^ n = i ⟨x ^ n, not_imp_comm.1 (hη.2.2.1 _) hn⟩ from rfl,
      hi.injective.extend_apply, ← toZMod_eq_zero_iff.not_left, hμ]
  refine ⟨i.range, ⟨?_, ?_⟩, _, extend_mem_homs hi hc hm, ?_, fun x f hf hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (j x).2
  · rw [MonoidHom.range_comp, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective X.Δ.subtype_injective]
    exact hj.isOpen_range
  · obtain ⟨f, hc, hm, hf⟩ := exists_hom_padicInt ℓ h 1
    obtain ⟨n, hn⟩ := key _ f hc hm (hf (.inl ⟨0, by omega⟩))
    exact ⟨_, hn⟩
  · have hxP : x ∈ P := not_imp_comm.1 (hf.2.2.1 x) (by simp [hx])
    exact key ⟨⟨x, hP.le hxP⟩, hxP⟩ (fun y => f y.1.1)
      (hf.1.comp_continuous (by fun_prop) fun y => y.2) (fun y z => hf.2.1 _ y.2 _ z.2) hx

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
