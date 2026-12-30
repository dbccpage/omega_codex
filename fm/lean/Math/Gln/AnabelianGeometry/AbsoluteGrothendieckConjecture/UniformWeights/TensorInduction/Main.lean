import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.TrivialModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.FreeModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.CosetIndicators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.ExactSequence

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

theorem isOpen_and_exists_normalisedCyclicCharacter (U : Subgroup G) (x : G) (hI : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p ⊤ U) (hx : x ∉ U) :
    IsOpen (U : Set G) ∧ ∃ F : normalisedCyclicCharacter p G U, F.x = x := by
  obtain ⟨-, ch, hlc, -, hker⟩ := hI
  have hk : ∀ g : G, g ∈ U ↔ Multiplicative.toAdd (ch ⟨g, Subgroup.mem_top g⟩) = 0 := fun g =>
    (hker ⟨g, Subgroup.mem_top g⟩).trans Iff.rfl
  have hx0 : Multiplicative.toAdd (ch ⟨x, Subgroup.mem_top x⟩) ≠ 0 := fun h => hx ((hk x).2 h)
  constructor
  · have hc : Continuous fun g : G => (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)) :=
      continuous_id.subtype_mk _
    have := (hlc.isOpen_fiber 1).preimage hc
    convert this using 1
    ext g
    exact hker ⟨g, Subgroup.mem_top g⟩
  · refine ⟨⟨fun g => Multiplicative.toAdd (ch ⟨g, Subgroup.mem_top g⟩) /
      Multiplicative.toAdd (ch ⟨x, Subgroup.mem_top x⟩), x, ?_, ?_, div_self hx0⟩, rfl⟩
    · intro g h
      have : (⟨g * h, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) =
        ⟨g, Subgroup.mem_top g⟩ * ⟨h, Subgroup.mem_top h⟩ := rfl
      rw [this, map_mul, toAdd_mul, add_div]
    · intro g
      rw [hk, div_eq_zero_iff]
      exact ⟨Or.inl, fun h => h.resolve_right hx0⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_open_normal_le_pow_not_mem (U : Subgroup G) (hU : IsOpen (U : Set G)) (hp : ∀ y : G, y ∉ U → y ^ p ≠ 1) :
    ∃ M : Subgroup G, M.Normal ∧ IsOpen (M : Set G) ∧ M ≤ U ∧ ∀ y : G, y ∉ U → y ^ p ∉ M := by
  have hK : IsClosed ((fun y : G => y ^ p) '' (U : Set G)ᶜ) :=
    (hU.isClosed_compl.isCompact.image (continuous_pow p)).isClosed
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hK.isOpen_compl.inter hU) ⟨by rintro ⟨y, hy, h1⟩; exact hp y hy h1, U.one_mem⟩
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen', fun y hy => (hH hy).2,
    fun y hy h => (hH h).1 ⟨y, hy, rfl⟩⟩

variable (p) in
theorem trivial_module_mem_thick_class : Ten_Cut p := by
  classical
  intro G _ _ _ _ _ _ U x _ hI hFox hx hp T hT
  obtain ⟨hU, F, rfl⟩ := isOpen_and_exists_normalisedCyclicCharacter U x hI hx
  obtain ⟨M, hMn, hMo, hMU, hM⟩ := exists_open_normal_le_pow_not_mem U hU hp
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hU).isCompact
  have hN : IsOpen ((M.subgroupOf U : Subgroup U) : Set U) := hMo.preimage continuous_subtype_val
  have : Finite (U ⧸ M.subgroupOf U) := Subgroup.quotient_finite_of_isOpen _ hN
  have : Fintype (U ⧸ M.subgroupOf U) := Fintype.ofFinite _
  obtain ⟨d, a, ρ, ha, hrel, hsur⟩ := hFox
  have hL : T _ (tensorInducedRep F (leftTranslationRep₂ (Γ := U))) :=
    hT.1 _ _ (smooth_tensorInduction F _ hU smooth_leftTranslation)
      (hasE_tensorInduction_of_free F _ (cosetPartProjector _ hN) (sum_cosetPartProjector _ hN) (leftTranslationRep_mul_cosetPartProjector _ hN) (mem_of_coinducedFamilyAction_eq_self F M hMU hM))
  have hLd : T _ (tensorInducedRep F (leftTranslationOnFamilies (Γ := U) d)) :=
    hT.1 _ _ (smooth_tensorInduction F _ hU (smooth_leftTranslationOnFamilies d))
      (hasE_tensorInduction_of_free F _ (cosetPartProjectorPi _ hN d) (sum_cosetPartProjectorPi _ hN d) (leftTranslationOnFamilies_mul_cosetPartProjectorPi _ hN d) (mem_of_coinducedFamilyAction_eq_self F M hMU hM))
  obtain ⟨Z, hZ1⟩ : ∃ Z : Submodule (ZMod p) (Fin d → LocallyConstant U (ZMod p)),
      ∀ m, m ∈ Z ↔ groupAlgebraSumMap ρ m = 0 := ⟨LinearMap.ker (groupAlgebraSumMap ρ), fun _ => Iff.rfl⟩
  have hZ : ∀ m, m ∈ Z ↔ ∃ f, translationDifferenceMap a f = m := by
    intro m
    rw [hZ1, groupAlgebraSumMap_apply, hrel _ rightTranslationRep smooth_rightTranslation m, exists_crossedHom_iff_mem_range_translationDifferenceMap]
  have hst : ∀ w : U, ∀ m ∈ Z, leftTranslationOnFamilies d w m ∈ Z := by
    intro w m hm
    rw [hZ1] at hm ⊢
    rw [d1_lt, hm, map_zero]
  obtain ⟨rZ, hsZ, hrZ⟩ : ∃ rZ : Representation (ZMod p) U Z, HasOpenStabilizers p rZ ∧
      ∀ (w : U) (m : Z), (rZ w m).1 = leftTranslationOnFamilies d w m.1 :=
    ⟨stableSubmoduleRep (leftTranslationOnFamilies d) Z hst, smooth_subrepresentation _ _ _ (smooth_leftTranslationOnFamilies d), fun _ _ => rfl⟩
  have hTZ : T _ (tensorInducedRep F rZ) := by
    refine thick_tensorInduction_of_shortExact (A := Z) F rZ (leftTranslationOnFamilies d) leftTranslationRep₂ Z.subtype (groupAlgebraSumMap ρ)
      hU hsZ (smooth_leftTranslationOnFamilies d) smooth_leftTranslation (Submodule.injective_subtype _) ?_ ?_
      hrZ (fun y m => d1_lt ρ y m) T hT hLd hL
    · intro f
      obtain ⟨φ, hφ⟩ := hsur rightTranslationRep (fun _ _ _ => rfl) f
      exact ⟨φ, (groupAlgebraSumMap_apply ρ φ).trans hφ⟩
    · intro m
      rw [← hZ1]
      exact ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
  apply trivial_mem_thick_class_of_tensorInducedRep F hU T hT
  refine thick_tensorInduction_of_shortExact (C := Z) F (Representation.trivial (ZMod p) U (ZMod p)) leftTranslationRep₂ rZ constantsInclusionMap
    ((translationDifferenceMap a).codRestrict Z (fun f => (hZ _).2 ⟨f, rfl⟩)) hU ?_ smooth_leftTranslation hsZ ?_ ?_ ?_
    (fun _ _ => rfl) (fun y m => Subtype.ext ((translationDifferenceMap_leftTranslationRep a y m).trans
      (hrZ y ⟨translationDifferenceMap a m, (hZ _).2 ⟨m, rfl⟩⟩).symm)) T hT hL hTZ
  · intro m; convert isOpen_univ; ext y; simp
  · intro c c' h
    exact congrArg (fun φ : LocallyConstant U (ZMod p) => φ 1) h
  · intro m
    obtain ⟨f, hf⟩ := (hZ m).1 m.2
    exact ⟨f, Subtype.ext hf⟩
  · intro f
    rw [← ker_d0 a ha f]
    exact Subtype.ext_iff

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
