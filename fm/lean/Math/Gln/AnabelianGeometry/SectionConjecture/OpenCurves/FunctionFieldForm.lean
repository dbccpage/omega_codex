import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldDefs
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.ExtensionOfPlaces
import Gln.AnabelianGeometry.SectionConjecture.CompletionReduction.GenusSeparableConstants
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.GenusMonotone

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField
open Cardinal IntermediateField

namespace HyperbolicCover
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

theorem red_ext {L L' : Type} [Field L] [Field L'] {z z' : Red L L'} (h : ∀ x a, z.Sends x a ↔ z'.Sends x a) : z = z' := by
  obtain ⟨W, r, _⟩ := z
  obtain ⟨W', r', _⟩ := z'
  obtain rfl : W = W' := ValuationSubring.ext _ _ fun x =>
    ⟨fun hx => ((h x _).1 ⟨hx, rfl⟩).1, fun hx => ((h x _).2 ⟨hx, rfl⟩).1⟩
  obtain rfl : r = r' := RingHom.ext fun x => ((h x _).2 ⟨x.2, rfl⟩).2
  rfl

theorem exists_above [CharZero K] [Normal F E] (hF : IsCurve K F) (ι : AlgebraicClosure K →ₐ[K] E) (z : Red F (AlgebraicClosure K))
    (hz : ∀ a : K, z.Sends (algebraMap K F a) (algebraMap K _ a)) : ∃ w : ValuationSubring E, IsPlace K w ∧
      w.comap (algebraMap F E) = z.W ∧ ∀ x a, z.Sends x a ↔ algebraMap F E x - ι a ∈ w.nonunits := by
  let : Algebra K z.W := ((algebraMap K F).codRestrict z.W fun a => (hz a).1).toAlgebra
  have : IsScalarTower K z.W F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨w, hw, hA, H⟩ := exists_place_red (E := E) hF ι (A := z.W) { z.r with commutes' := fun a => (hz a).2 }
  have key (x : z.W) (a) : z.r x = a ↔ algebraMap F E x - ι a ∈ w.nonunits := by
    refine .trans ?_ (red_eq_iff hF ι hw ⟨_, hA x⟩ a)
    rw [H]; rfl
  have e (x : F) (hx : algebraMap F E x ∈ w) : x ∈ z.W := by
    by_contra h
    have h1 : x⁻¹ ∈ z.W.nonunits := z.W.inv_mem_nonunits_iff.2 (Or.inr h)
    have h2 := (key ⟨x⁻¹, z.W.nonunits_subset h1⟩ 0).1 ((z.ker _).2 h1)
    rw [map_zero, sub_zero, map_inv₀, ValuationSubring.inv_mem_nonunits_iff] at h2
    rcases h2 with h2 | h2
    · exact h ((map_eq_zero _).1 h2 ▸ zero_mem _)
    · exact h2 hx
  refine ⟨w, hw, ValuationSubring.ext _ _ fun x => ⟨e x, fun hx => hA ⟨x, hx⟩⟩, fun x a => ⟨fun ⟨h, h'⟩ => (key ⟨x, h⟩ a).1 h', fun h => ?_⟩⟩
  have hx : x ∈ z.W := e x (by simpa using add_mem (w.nonunits_subset h) (hw.ι_mem ι a))
  exact ⟨hx, (key ⟨x, hx⟩ a).2 h⟩

variable (K F E) in
theorem exists_const (κ : Type) [Field κ] [Algebra K κ] [Algebra κ E] [IsScalarTower K κ E] :
    ∃ _ : Algebra κ (adjoin F (Set.range (algebraMap κ E))), IsScalarTower κ (adjoin F (Set.range (algebraMap κ E))) E ∧
      IsScalarTower K κ (adjoin F (Set.range (algebraMap κ E))) ∧
      adjoin F (Set.range (algebraMap κ (adjoin F (Set.range (algebraMap κ E))))) = ⊤ ∧
      adjoin κ (Set.range (algebraMap F (adjoin F (Set.range (algebraMap κ E))))) = ⊤ := by
  let F₁ := adjoin F (Set.range (algebraMap κ E))
  let : Algebra κ F₁ := ((algebraMap κ E).codRestrict F₁ fun a => subset_adjoin _ _ ⟨a, rfl⟩).toAlgebra
  refine ⟨this, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply K κ E a),
    eq_top_iff.2 fun ⟨x, hx⟩ _ => ?_, eq_top_iff.2 fun ⟨x, hx⟩ _ => ?_⟩
  · induction hx using adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact subset_adjoin _ _ ⟨a, rfl⟩
    | algebraMap x => exact IntermediateField.algebraMap_mem _ x
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | inv x _ hx => exact inv_mem (hx trivial)
    | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  · induction hx using adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact IntermediateField.algebraMap_mem _ a
    | algebraMap x => exact subset_adjoin _ _ ⟨x, rfl⟩
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | inv x _ hx => exact inv_mem (hx trivial)
    | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)

variable [CharZero K] [IsGalois F E] [Algebra (AlgebraicClosure K) E] [IsScalarTower K (AlgebraicClosure K) E]

theorem deg_le (hF : IsCurve K F) (S : Set (ValuationSubring F)) (F₁ : IntermediateField F E) [Algebra (AlgebraicClosure K) F₁]
    [IsScalarTower (AlgebraicClosure K) F₁ E] :
    deg K F S ≤ #{v : Place (AlgebraicClosure K) F₁ // v.1 ∈ {v : ValuationSubring F₁ | v.comap (algebraMap F F₁) ∈ S}} := by
  let ι := IsScalarTower.toAlgHom K (AlgebraicClosure K) E
  choose w hw h₁ h₂ using exists_above hF ι
  refine mk_le_of_injective (f := fun z => ⟨⟨(w z.1 z.2.2.2).comap (algebraMap F₁ E), (isPlace_comap_iff _).2
    ⟨(hw _ _).ne, (hw _ _).ι_mem ι⟩⟩, show (w z.1 z.2.2.2).comap (algebraMap F E) ∈ S from (h₁ z.1 z.2.2.2).symm ▸ z.2.1⟩)
    fun z z' e => Subtype.ext (red_ext fun x a => ?_)
  have e' : (w z.1 z.2.2.2).comap (algebraMap F₁ E) = (w z'.1 z'.2.2.2).comap (algebraMap F₁ E) := congr($e.1.1)
  have : algebraMap F E x - ι a = algebraMap F₁ E (algebraMap F F₁ x - algebraMap _ F₁ a) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
  rw [h₂ _ z.2.2.2, h₂ _ z'.2.2.2, this, ← BU.nonunits_comap, ← BU.nonunits_comap, e']

theorem exists_fixed (s : Gal K →ₜ* (E ≃ₐ[F] E)) (hs : ∀ σ a, s σ (algebraMap _ E a) = algebraMap _ E (σ a))
    [Algebra (AlgebraicClosure K) (adjoin F (Set.range (algebraMap (AlgebraicClosure K) E)))]
    [IsScalarTower (AlgebraicClosure K) (adjoin F (Set.range (algebraMap (AlgebraicClosure K) E))) E]
    (M : IntermediateField (adjoin F (Set.range (algebraMap (AlgebraicClosure K) E))) E)
    [FiniteDimensional (adjoin F (Set.range (algebraMap (AlgebraicClosure K) E))) M] :
    ∃ L : IntermediateField F E, FiniteDimensional F L ∧ (∀ σ, ∀ x ∈ L, s σ x = x) ∧ genus (AlgebraicClosure K) M ≤ genus K L := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (adjoin F (Set.range (algebraMap (AlgebraicClosure K) E))) M
  obtain ⟨T, hT, hs', haT⟩ : ∃ T : Set E, T.Finite ∧ (∀ σ, ∀ x ∈ T, s σ x = x) ∧
      (a : E) ∈ adjoin F (Set.range (algebraMap (AlgebraicClosure K) E) ∪ T) :=
    let ⟨T, h, h'⟩ := adjoin_fixed_eq_top (IsScalarTower.toAlgHom K _ E) s hs a
    ⟨T, T.finite_toSet, fun σ x hx => h x hx σ, h'⟩
  have := hT.to_subtype
  let L := adjoin F T
  have hL (σ) : ∀ x ∈ L, s σ x = x := fun x hx =>
    (adjoin_le_iff (T := fixedField (Subgroup.zpowers (s σ)))).2 (fun y hy g =>
      (Subgroup.zpowers_le (H := MulAction.stabilizer (E ≃ₐ[F] E) y)).2 (hs' σ y hy) g.2) hx ⟨_, Subgroup.mem_zpowers _⟩
  refine ⟨L, finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, hL, ?_⟩
  have : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, _, top, -⟩ := exists_const K L E (AlgebraicClosure K)
  let L₁ := adjoin L (Set.range (algebraMap (AlgebraicClosure K) E))
  have h0 : adjoin F (Set.range (algebraMap (AlgebraicClosure K) E) ∪ T) ≤ L₁.restrictScalars F :=
    adjoin_le_iff.2 (Set.union_subset (subset_adjoin L _) fun x hx => L₁.algebraMap_mem ⟨x, subset_adjoin _ _ hx⟩)
  have h1 := (adjoin.mono F _ _ Set.subset_union_left).trans h0
  have h2 : M ≤ extendScalars h1 := by
    rw [← M.lift_top, ← ha, lift_adjoin_simple, adjoin_simple_le_iff]
    exact h0 haT
  let : Algebra M L₁ := ((algebraMap M E).codRestrict L₁ fun x => h2 x.2).toAlgebra
  have : IsScalarTower M L₁ E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (AlgebraicClosure K) M L₁ := .of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply _ L₁ E x).symm
  have : Algebra.IsAlgebraic M L₁ := .tower_bot M L₁ E
  refine (genus_mono : _ ≤ genus (AlgebraicClosure K) L₁).trans (CompletionGoodReduction.genus_le_of_isSeparable (fun x hx => ?_) top)
  obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one (AlgebraicClosure K) (x : E) (IsAlgClosed.degree_eq_one_of_irreducible _
    (minpoly.irreducible (hx.algebraMap (A := E)).isIntegral.tower_top))
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) b).2 fun σ =>
    (algebraMap _ E).injective (by rw [← hs, hb, hL σ _ x.2])
  exact ⟨c, Subtype.ext ((IsScalarTower.algebraMap_apply K _ E c).trans hb)⟩
end HyperbolicCover

variable {K F E : Type} [Field K] [NumberField K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {S : Set (ValuationSubring F)}

theorem HyperbolicCover.fixesIn (hc : BigCover) (hl : Limit) (hF : IsCurve K F) (hE : IsUnr K F S E)
    (h : (2 < 2 * genus K F + deg K F S ∨ ∃ x y : geo K F E, x * y ≠ y * x) ∨ Basics ∧ S = Set.univ) : FixesIn K F E := by
  intro ι s hs
  have := maximal_unramified_outside_properties.galois K F E S hE
  let := (ι : AlgebraicClosure K →+* E).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) E := .of_algebraMap_eq fun a => (ι.commutes a).symm
  obtain ⟨_, _, _, -, top⟩ := HyperbolicCover.exists_const K F E (AlgebraicClosure K)
  let F₁ := adjoin F (Set.range (algebraMap (AlgebraicClosure K) E))
  obtain ⟨h₁, h₂, -⟩ := constExt.curve K F (AlgebraicClosure K) F₁ (algebraMap F F₁) hF
    ⟨fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply],
      let ⟨t, ht, _⟩ := hF.finite
      ⟨t, ((transcendental_algebraMap_iff (algebraMap F F₁).injective).2 ht).extendScalars _⟩, top⟩
  have hK : #(AlgebraicClosure K) ≤ 𝔠 := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (by simpa using aleph0_le_continuum)
  obtain ⟨M, _, hM⟩ := hc (AlgebraicClosure K) F₁ E _ hK h₁ (maximal_unramified_outside_properties.tower K F _ F₁ E S hE) (by
    rcases h with (h | ⟨x, y, h⟩) | ⟨ba, rfl⟩
    · exact .inl (h.trans_le (add_le_add (by gcongr) (HyperbolicCover.deg_le hF S F₁)))
    · have hg : geo K F E ≤ F₁.fixingSubgroup := (le_iff_le _ _).1 (adjoin_le_iff.2 (by
        rintro _ ⟨a, rfl⟩ σ
        exact σ.2 ⟨_, (Algebra.IsAlgebraic.isAlgebraic a).algHom ι⟩))
      refine .inr ⟨F₁.fixingSubgroupEquiv (Subgroup.inclusion hg x), F₁.fixingSubgroupEquiv (Subgroup.inclusion hg y), fun e => h ?_⟩
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      exact Subgroup.inclusion_injective hg (F₁.fixingSubgroupEquiv.injective e)
    · have := (ba.onePole _ _ h₁).1
      refine .inl (((ofNat_lt_aleph0 (n := 2)).trans_le ((aleph0_le_mk (Place (AlgebraicClosure K) F₁)).trans ?_)).trans_le le_add_self)
      exact mk_le_of_injective (f := fun v => ⟨v, trivial⟩) fun _ _ e => congr($e.1))
  obtain ⟨L, hL, hL', hg⟩ := HyperbolicCover.exists_fixed s hs M
  obtain ⟨w, ⟨hw, hw'⟩, hu⟩ := hl K F E S ι s L hF hE hs hL hL' (hM.trans hg)
  refine ⟨w, fun x hx => ?_, fun w' => ⟨hu w', fun e => e ▸ ⟨hw, hw'⟩⟩⟩
  obtain ⟨a, ha⟩ := red_mem_range hF ι hw (fun σ => ⟨s σ, (constantProjection_eq_iff ι _ _).2 (hs σ), hw' σ⟩) x hx
  refine ⟨a, ?_⟩
  rw [BU.nonunits_comap, map_sub, ← IsScalarTower.algebraMap_apply, ← ι.commutes]
  exact (red_eq_iff hF ι hw _ _).1 ha.symm

theorem fixesIn_of (hc : BigCover) (hl : Limit) (hF : IsCurve K F) (hE : IsUnr K F S E)
    (h : 2 < 2 * genus K F + deg K F S ∨ ∃ x y : geo K F E, x * y ≠ y * x) : FixesIn K F E := HyperbolicCover.fixesIn hc hl hF hE (.inl h)

theorem openForm (hc : BigCover) (hl : Limit) : OpenForm := fun _ _ _ _ _ _ _ hF h => fixesIn_of hc hl hF ⟨AlgEquiv.refl⟩ h

theorem birationalForm (hc : BigCover) (hl : Limit) (ba : Basics) : BirationalForm := fun K F _ _ _ _ hF =>
  HyperbolicCover.fixesIn hc hl hF ⟨((equivOfEq (eq_top_iff.2 fun x _ => (mem_unr_iff K F Set.univ x).2 fun _ _ _ h => (h trivial).elim)).trans
    topEquiv).symm⟩ (.inr ⟨ba, rfl⟩)

end SectionsAndComplements.FunctionField₂
