import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Descent

theorem BothWeights.exists_restriction {G k L F : Type} [Group G] [Field k] [Field L] [Field F] [Algebra k L]
    [Algebra k F] [MulSemiringAction G F] [SMulCommClass G k F] (φ : L →ₐ[k] F)
    (h : ∀ (γ : G) y, ∃ y', φ y' = γ • φ y) : ∃ ρ : G →* L ≃ₐ[k] L, ∀ γ y, φ (ρ γ y) = γ • φ y := by
  choose f hf using h
  have inj : Function.Injective φ := φ.injective
  refine ⟨.mk' (fun γ => ⟨⟨f γ, f γ⁻¹, fun _ => inj ?_, fun _ => inj ?_⟩, fun _ _ => inj ?_, fun _ _ => inj ?_,
    fun _ => inj ?_⟩) fun _ _ => AlgEquiv.ext fun _ => inj ?_, hf⟩
  all_goals simp [hf, mul_smul]

namespace PuncturedCurve.Filling
variable {p : ℕ} [Fact p.Prime] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}
  {C : PuncturedCurve p z} {U : OpenNormalSubgroup D} (A : C.Filling U)

theorem continuous_q_conjNormal (γ : D) : Continuous fun x => A.q (MulAut.conjNormal γ x) :=
  A.continuous.comp (((IsTopologicalGroup.continuous_conj γ).comp continuous_subtype_val).subtype_mk _)

theorem ker_le_ker_conjNormal (γ : D) : A.q.ker ≤ (A.q.comp (MulAut.conjNormal γ).toMonoidHom).ker := by
  refine A.ker.trans_le (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    (isClosed_singleton.preimage (A.continuous_q_conjNormal γ)))
  rintro x ⟨j, δ, h⟩
  exact (Subgroup.ext_iff.1 A.ker (MulAut.conjNormal γ x)).2 <|
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, γ * δ, by simpa [mul_assoc] using h⟩)

theorem exists_conj : ∃ ρ : D →* MulAut A.Q, ∀ γ x, ρ γ (A.q x) = A.q (MulAut.conjNormal γ x) := by
  have (γ : D) : ∃ f : A.Q →* A.Q, ∀ x, f (A.q x) = A.q (MulAut.conjNormal γ x) :=
    ⟨A.q.liftOfSurjective A.surjective ⟨_, A.ker_le_ker_conjNormal γ⟩, by simp⟩
  choose f hf using this
  refine ⟨.mk' (fun γ => ⟨⟨f γ, f γ⁻¹, A.surjective.forall.2 ?_, A.surjective.forall.2 ?_⟩, (f γ).map_mul⟩)
    fun _ _ => MulEquiv.ext (A.surjective.forall.2 ?_), hf⟩
  all_goals simp [hf]

def conj : D →* MulAut A.Q := A.exists_conj.choose

theorem conj_q (γ : D) (x : U.toSubgroup) : A.conj γ (A.q x) = A.q (MulAut.conjNormal γ x) :=
  A.exists_conj.choose_spec γ x

theorem exists_lift : ∃ ρ : D →* A.Y.E ≃ₐ[PadicAlgCl p] A.Y.E, ∀ γ y, A.embed (ρ γ y) = γ • A.embed y :=
  BothWeights.exists_restriction _ fun γ y => A.exists_embed _ fun x hx => by
    have := A.embed_smul (MulAut.conjNormal γ⁻¹ x) y
    rwa [← conj_q, MonoidHom.mem_ker.1 hx, map_one, one_smul, MulAut.conjNormal_apply, inv_inv, mul_smul, mul_smul,
      eq_inv_smul_iff, eq_comm] at this

def lift : D →* A.Y.E ≃ₐ[PadicAlgCl p] A.Y.E := A.exists_lift.choose

theorem embed_lift (γ : D) (y : A.Y.E) : A.embed (A.lift γ y) = γ • A.embed y := A.exists_lift.choose_spec γ y

theorem lift_smul (γ : D) (x : A.Q) (y : A.Y.E) : A.lift γ (x • y) = A.conj γ x • A.lift γ y := by
  obtain ⟨x, rfl⟩ := A.surjective x
  exact A.embed.injective (by simp [embed_lift, conj_q, embed_smul, mul_smul])

theorem continuous_conj (γ : D) : Continuous (A.conj γ) :=
  A.Y.continuous_of_equivariant A.Y.toUniversalCover (A.lift γ).toRingEquiv (A.conj γ).toMonoidHom (A.lift_smul γ)

theorem exists_embed_coe_iff {y : C.F} : (∃ y' : A.Y.F, A.embed y' = y) ↔ ∀ x : U.toSubgroup, x.1 • y = y := by
  refine ⟨fun ⟨y', h⟩ x => by rw [← h, ← embed_smul, A.Y.mem_level_top.1 y'.2], fun h => ?_⟩
  obtain ⟨y, rfl⟩ := A.exists_embed y fun x _ => h x
  exact ⟨⟨y, A.Y.mem_level_top.2 <| A.surjective.forall.2 fun x => A.embed.injective ((A.embed_smul x y).trans (h x))⟩, rfl⟩

theorem exists_deck : ∃ ρ : D →* A.Y.F ≃ₐ[PadicAlgCl p] A.Y.F, ∀ γ y, A.embed (ρ γ y) = γ • A.embed y :=
  BothWeights.exists_restriction (A.embed.comp A.Y.F.val) fun γ y => ⟨⟨A.lift γ y, A.Y.mem_level_top.2 <|
    (A.conj γ).surjective.forall.2 fun x => by rw [← lift_smul, A.Y.mem_level_top.1 y.2]⟩, A.embed_lift γ y⟩

def deck : D →* A.Y.F ≃ₐ[PadicAlgCl p] A.Y.F := A.exists_deck.choose

theorem embed_deck (γ : D) (y : A.Y.F) : A.embed (A.deck γ y) = γ • A.embed y := A.exists_deck.choose_spec γ y

theorem lift_coe (γ : D) (y : A.Y.F) : A.lift γ y = A.deck γ y :=
  A.embed.injective ((A.embed_lift γ y).trans (A.embed_deck γ y).symm)

theorem deck_eq_iff {γ : D} {y : A.Y.F} : A.deck γ y = y ↔ γ • A.embed y = A.embed y :=
  A.embed_deck γ y ▸ (A.embed.comp A.Y.F.val).injective.eq_iff.symm

theorem ker_deck [CompactSpace D] : A.deck.ker = U.toSubgroup := by
  refine le_antisymm (fun γ hγ => ?_) fun γ hγ =>
    AlgEquiv.ext fun y => A.deck_eq_iff.2 (A.exists_embed_coe_iff.1 ⟨y, rfl⟩ ⟨γ, hγ⟩)
  let F := FixedPoints.subfield D C.F
  have : IsGaloisGroup D F C.F := ⟨inferInstance, inferInstance, ⟨fun y hy => ⟨⟨y, hy⟩, rfl⟩⟩⟩
  refine (Subgroup.mem_map_iff_mem (Levels.toAlgAut_bijective F C.isOpen_stabilizer).1).1 <|
    (Levels.fixingSubgroup_fixedPoints F C.isOpen_stabilizer U.isClosed).le fun ⟨y, hy⟩ => ?_
  obtain ⟨y, rfl⟩ := A.exists_embed_coe_iff.2 hy
  exact A.deck_eq_iff.1 (AlgEquiv.congr_fun hγ y)

end PuncturedCurve.Filling
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
