import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembersLevel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Topology Matrix Module AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Existence ProP.Motives.GlobalMembers

variable {p g : ℕ} {K : Type} [Field K] {X : Extension K} (Y : X.Level)

def levelMarking : Marking X Y.proj.ker where
  hom := .mk' (fun x => ⟨x.1.1, (mem_geom x).2⟩) fun _ _ => rfl
  isOpenEmbedding := by
    have : IsEmbedding fun x : Y.proj.ker => x.1.1 := IsEmbedding.subtypeVal.comp .subtypeVal
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 this, ?_⟩
    convert Y.R.isOpen.preimage (continuous_subtype_val (p := (· ∈ X.Δ)))
    exact Set.ext fun x =>
      ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h => ⟨⟨⟨x, h⟩, (Y.mem_ker_proj _).2 x.2⟩, rfl⟩⟩

variable (surface : IsProSurfaceGroup p g X.Δ)
include surface

theorem exists_level_generators :
    ∃ T : Set Y.proj.ker, T.Finite ∧ Dense (Subgroup.closure T : Set Y.proj.ker) := by
  obtain ⟨T, finite, dense⟩ := exists_generators (U := ⊤) surface isOpen_univ
  refine exists_finite_dense_of_isOpenEmbedding _ (levelMarking Y).isOpenEmbedding
    (finite.image (Subgroup.subtype ⊤)).toFinset ?_
  rw [Set.Finite.coe_toFinset, ← MonoidHom.map_closure]
  exact Subgroup.topEquiv.surjective.denseRange.dense_image continuous_subtype_val dense

variable [Fact p.Prime] (unmarked : X.cuspGroups = ∅)
include unmarked

theorem nonempty_layer : Nonempty (Y.Layer p) := by
  obtain ⟨T, finite, dense⟩ := exists_level_generators Y surface
  have := finite.to_subtype
  have : FiniteDimensional ℚ_[p] (Y.H1 p) :=
    .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (Subtype.val : T → _) ∘ₗ (Y.H1 p).subtype) <|
      (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <| funext <|
        mem_of_dense_closure dense f.2.1 f.2.2.1 ⊥ isClosed_singleton fun x hx => congrFun hf ⟨x, hx⟩
  let A : LevelAction (levelMarking Y) ⊤ :=
    ⟨Y, MulAut.conjNormal, fun _ _ => rfl, fun _ _ => trivial, fun r hr => ⟨⟨r, hr⟩, trivial, rfl⟩⟩
  obtain ⟨ρ, hρ⟩ := A.exists_rep (finBasis ℚ_[p] (Y.H1 p))
    (fun f hf => ⟨hf.1, by simp, fun x _ y _ => hf.2.1 x y⟩) fun r f hf =>
      ⟨hf.1.comp (A.continuous_aut.comp (.prodMk_right r)), fun x y => by simp [hf.2.1],
        by simp [Extension.cuspidal, unmarked]⟩
  exact ⟨_, finBasis ℚ_[p] (Y.H1 p), ρ, fun r x => (hρ r x).symm⟩

theorem exists_dotProduct_layer (V : Y.Layer p) {f : Y.proj.ker → PadicAlgCl p} (continuous : Continuous f)
    (additive : ∀ x y, f (x * y) = f x + f y) :
    ∃ c, ∀ x, f x = c ⬝ᵥ algebraMap ℚ_[p] _ ∘ coordinates V.basis x := by
  obtain ⟨T, finite, dense⟩ := exists_level_generators Y surface
  let W := Submodule.span ℚ_[p] (f '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (finite.image _)
  let F (x) : W := ⟨f x, mem_of_dense_closure dense continuous additive W.toAddSubgroup
    W.closed_of_finiteDimensional (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x⟩
  have hF (x y) : F (x * y) = F x + F y := Subtype.ext (additive x y)
  let w := finBasis ℚ_[p] W
  let G (j) : Y.H1 p := ⟨fun x => w.coord j (F x),
    (w.coord j).continuous_of_finiteDimensional.comp (continuous.subtype_mk _),
    fun x y => by simp only [hF, map_add], by simp [Extension.cuspidal, unmarked]⟩
  refine ⟨∑ j, (w j).1 • algebraMap ℚ_[p] _ ∘ V.basis.equivFun (G j), fun x => ?_⟩
  simp only [sum_dotProduct, smul_dotProduct, ← RingHom.map_dotProduct, ← apply_eq_dotProduct]
  refine (congrArg Subtype.val (w.sum_repr (F x))).symm.trans ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ (w j).1).trans (mul_comm _ _)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
