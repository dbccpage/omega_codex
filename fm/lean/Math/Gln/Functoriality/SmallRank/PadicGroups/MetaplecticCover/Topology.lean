import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.WeilRepresentationSmoothness
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
theorem s_inj : Function.Injective M.s := fun a b h =>
  Subtype.ext (by rw [← M.projSection, ← M.projSection, h])
@[reducible] def coverGroupFilterBasis : GroupFilterBasis M.G where
  sets := {V | ∃ U ∈ 𝓝 (1 : M.K'), V = M.s '' U}
  nonempty := ⟨_, Set.univ, univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
    exact ⟨_, ⟨U ∩ U', inter_mem hU hU', rfl⟩, Set.image_inter_subset _ _ _⟩
  one' := by
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨1, mem_of_mem_nhds hU, map_one _⟩
  mul' := by
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨W, hW, h⟩ := exists_nhds_one_split hU
    refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, h a ha b hb, map_mul _ _ _⟩
  inv' := by
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨_, ⟨U⁻¹, inv_mem_nhds_one _ hU, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, map_inv _ _⟩
  conj' := by
    rintro x _ ⟨U, hU, rfl⟩
    refine ⟨_, ⟨_, LA.ev_conj M x (p := (· ∈ U)) hU, rfl⟩, ?_⟩
    rintro _ ⟨a, ⟨k, hk, e⟩, rfl⟩
    exact ⟨k, hk, by simp [e]⟩
theorem stTop : StTop M := by
  let τ : TopologicalSpace M.G := (coverGroupFilterBasis M).topology
  have : IsTopologicalGroup M.G := (coverGroupFilterBasis M).isTopologicalGroup
  have hn : 𝓝 (1 : M.G) = map M.s (𝓝 1) := by
    ext V
    rw [(coverGroupFilterBasis M).nhds_one_hasBasis.mem_iff, mem_map_iff_exists_image]
    constructor
    · rintro ⟨_, ⟨U, hU, rfl⟩, h⟩; exact ⟨U, hU, h⟩
    · rintro ⟨U, hU, h⟩; exact ⟨_, ⟨U, hU, rfl⟩, h⟩
  have hx : ∀ k, map M.s (𝓝 k) = 𝓝 (M.s k) := fun k => by
    rw [← map_mul_left_nhds_one k, ← map_mul_left_nhds_one (M.s k), hn, Filter.map_map, Filter.map_map]
    congr 1; ext a; simp
  have he : IsOpenEmbedding M.s := isOpenEmbedding_iff_continuous_injective_isOpenMap.2
    ⟨continuous_iff_continuousAt.2 fun k => (hx k).le, s_inj M, IsOpenMap.of_nhds_le fun k => (hx k).ge⟩
  have hr : IsOpen (M.s.range : Set M.G) := by simpa using he.isOpen_range
  have hv : IsOpenEmbedding (Subtype.val : M.K' → _) := M.K'_open.isOpenEmbedding_subtypeVal
  have hp : ∀ x, map M.pr (𝓝 x) = 𝓝 (M.pr x) := fun x => by
    rw [← map_mul_left_nhds_one x, ← map_mul_left_nhds_one (M.pr x), hn, Filter.map_map, Filter.map_map,
      show (1 : Sp n (Fv F v)) = (1 : M.K').1 from rfl, ← hv.map_nhds_eq, Filter.map_map]
    congr 1; ext1 a; simp [M.projSection]
  have pc : Continuous M.pr := continuous_iff_continuousAt.2 fun k => (hp k).le
  have po : IsOpenMap M.pr := IsOpenMap.of_nhds_le fun k => (hp k).ge
  refine ⟨τ, inferInstance, ?_, ?_, he, ?_⟩
  · refine IsTopologicalGroup.t2Space_iff_one_closed.2 ?_
    have hc : IsClosedEmbedding M.s := ⟨he.isEmbedding, by simpa using M.s.range.isClosed_of_isOpen hr⟩
    simpa using hc.isClosedMap _ (isClosed_singleton (x := 1))
  · obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (Sp n (Fv F v))
    have := hD.to_subtype
    let U : D × Bool → Set M.G := fun p => Set.range fun k => (if p.2 then M.zz else 1) * M.lift p.1 * M.s k
    have hU : ∀ p : D × Bool, IsOpenEmbedding fun k => (if p.2 then M.zz else 1) * M.lift p.1 * M.s k :=
      fun p => (Homeomorph.mulLeft _).isOpenEmbedding.comp he
    have : ∀ p, SecondCountableTopology (U p) := fun p =>
      (hU p).isEmbedding.toHomeomorph.symm.secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
      (fun p => (hU p).isOpen_range) (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨d, hd1, hd2⟩ := hd.exists_mem_open (U := {g | g⁻¹ * M.pr x ∈ M.K'})
      (M.K'_open.preimage (f := fun g => g⁻¹ * M.pr x) (continuous_inv.mul continuous_const))
      ⟨M.pr x, by simp⟩
    rcases M.eq_or_eq_central_mul_of_proj_eq (x := x) (y := M.lift d * M.s ⟨_, hd2⟩) (by simp [M.proj_lift₂, M.projSection]) with e | e
    · exact Set.mem_iUnion.2 ⟨(⟨d, hd1⟩, false), ⟨_, hd2⟩, by simpa using e.symm⟩
    · exact Set.mem_iUnion.2 ⟨(⟨d, hd1⟩, true), ⟨_, hd2⟩, by simpa [mul_assoc] using e.symm⟩
  · refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
    have ho : IsOpen (Set.range fun k => x * M.s k) :=
      ((Homeomorph.mulLeft x).isOpenEmbedding.comp he).isOpen_range
    refine ⟨_, ho.mem_nhds ⟨1, by simp⟩, isOpenEmbedding_iff_continuous_injective_isOpenMap.2
      ⟨pc.comp continuous_subtype_val, ?_, po.comp ho.isOpenMap_subtype_val⟩⟩
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    have : a = b := Subtype.ext (by simpa [M.projSection] using h)
    simp [this]
end SymplecticTransfer.G1
