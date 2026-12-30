import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Kernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem exists_finset_ringAut_extension_fixing {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (g : IsFunctionFieldOfGenus k M n) (B : Finset M) :
    ∃ C : Finset k, ∀ σ : k ≃+* k, (∀ a ∈ C, σ a = a) → ∃ θ : RingAut M, (∀ a, θ (algebraMap k M a) = algebraMap k M (σ a)) ∧ ∀ z ∈ B, θ z = z := by
  classical
  obtain ⟨_, _, _, -⟩ := g
  have h1 : Algebra.EssFiniteType k (RatFunc k) := fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  obtain ⟨G, hG⟩ := fg_top_iff.2 (Algebra.EssFiniteType.comp k (RatFunc k) M)
  let Ω := AlgebraicClosure M
  let J := algebraMap M Ω
  have al : Algebra.IsAlgebraic (adjoin k (G.image J : Set Ω)) Ω := ⟨fun x => by
    have le : ∀ z, J z ∈ adjoin k (G.image J : Set Ω) := fun z => by
      rw [Finset.coe_image]
      exact (adjoin_map k (G : Set M) (IsScalarTower.toAlgHom k M Ω)).le ⟨z, hG.ge mem_top, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := M) x).ringHom_of_comp_eq (J.codRestrict _ le) (RingHom.id Ω) (RingHom.injective _) rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (G.image J : Set Ω)) Ω := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨t, ts, tb⟩ := exists_isTranscendenceBasis_subset (R := k) (G.image J : Set Ω)
  have := ((G.image J).finite_toSet.subset ts).fintype
  have tb' := tb.comp_equiv (Fintype.equivFin t).symm
  have := tb'.isAlgebraic_field
  obtain ⟨C, h⟩ := exists_extension_of_constants_fixing_finset tb'.1 ((G ∪ B).image J)
  refine ⟨C, fun σ c => ?_⟩
  obtain ⟨s, s1, s2⟩ := h σ c
  replace s2 : ∀ z ∈ G ∪ B, s (J z) = J z := fun z m => s2 _ (.inr (Finset.mem_image_of_mem _ m))
  have kp : ∀ (s : RingAut Ω) (σ : k → k), (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) → (∀ z ∈ G, s (J z) = J z) → ∀ z, s (J z) ∈ Set.range J := fun s σ a b z =>
    (adjoin_le_iff (T := (J.fieldRange.comap (s.toRingHom.comp J)).toIntermediateField fun c => ⟨algebraMap k M (σ c), (a c).symm⟩)).2 (fun y m => ⟨y, (b y m).symm⟩) (hG.ge mem_top)
  obtain ⟨θ, e⟩ := th_res s J fun z => ⟨fun ⟨y, e⟩ => by
    simpa [e] using kp s.symm σ.symm (fun a => s.symm_apply_eq.2 (by simp [s1])) (fun z m => s.symm_apply_eq.2 (s2 z (by simp [m])).symm) y,
    fun ⟨y, e⟩ => e ▸ kp s σ s1 (fun z m => s2 z (by simp [m])) y⟩
  exact ⟨θ, fun a => J.injective ((e _).trans (s1 a)), fun z m => J.injective ((e _).trans (s2 z (by simp [m])))⟩
theorem oneFibre_MD_holds : CurveModelExists := by
  classical
  intro p _ Y k _ _ _ T fl em B hB
  obtain ⟨C, h⟩ := exists_finset_ringAut_extension_fixing fl.1 (B.subtype (· ∈ fx k T.af ⊤))
  refine ⟨C, fun s c => ?_⟩
  obtain ⟨θ, a, b⟩ := h s c
  obtain ⟨τ, κ, o, e⟩ := curveMapsLift_holds p Y k T fl em s θ a
  exact ⟨τ, κ, o.1, o.2.1, fun z m => (e ⟨z, hB z m⟩).trans (congrArg Subtype.val (b ⟨z, hB z m⟩ (Finset.mem_subtype.2 m)))⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
