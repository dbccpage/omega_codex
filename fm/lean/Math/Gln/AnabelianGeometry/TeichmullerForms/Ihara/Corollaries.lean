import Gln.AnabelianGeometry.TeichmullerForms.Ihara.Statement
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Statement
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
open Function

def equivOfBijective {P Q : Type} [Group P] [TopologicalSpace P] [CompactSpace P] [Group Q]
    [TopologicalSpace Q] [T2Space Q] (f : P →* Q) (hc : Continuous f) (h : Bijective f) : P ≃ₜ* Q :=
  ⟨.ofBijective f h, hc, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f h) hc⟩

theorem surjective_embedding (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ) : Surjective θ := by
  have : IsAlgClosed (algebraicClosure ℚ ℂ) := (algebraicClosure.isAlgClosure ℚ ℂ).1
  refine (IsAlgClosed.ringHom_bijective_of_isIntegral θ (.tower_top (algebraMap ℚ _) θ ?_)).2
  convert (AlgebraicClosure.isAlgebraic ℚ).isIntegral.1 using 1
  exact iff_of_eq (congrArg RingHom.IsIntegral (Subsingleton.elim _ _))

theorem iharaIsomorphism_of_surjective (H : LGroupTheorem)
    (onto : ∀ θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ,
      ∀ t ∈ grothendieckTeichmuller, ∃ σ, IharaValue θ σ t) : IharaIsomorphism := by
  have map (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ) : ∃ ι : AnabelianReciprocityLaw.GaloisGroup ℚ →ₜ* Out Tripod,
      Injective ι ∧ Set.range ι = grothendieckTeichmuller ∧ ∀ σ t, IharaValue θ σ t ↔ ι σ = t := by
    have G := (H.galois ℚ).2 0 3 θ (by omega)
    obtain ⟨ι, hι⟩ := G.ihara
    refine ⟨ι, (injective_iff_map_eq_one ι).2 fun σ h => DFunLike.ext _ _ ?_,
      (Set.range_subset_iff.2 fun σ => (hι σ).1).antisymm fun t ht =>
        (onto θ t ht).imp fun σ => ((hι σ).2 t).1, fun σ => (hι σ).2⟩
    exact (surjective_embedding θ).forall.2 ((G.belyi σ).1 (((hι σ).2 1).2 h))
  refine ⟨(H.galois ℚ).1, fun θ => ?_, fun g n θ hyp => ?_⟩ <;> obtain ⟨ι, injective, range, hι⟩ := map θ
  · exact ⟨_, equivOfBijective ι.1.rangeRestrict ((map_continuous ι).subtype_mk _)
      ⟨MonoidHom.rangeRestrict_injective_iff.2 injective, ι.1.rangeRestrict_surjective⟩, range, hι⟩
  obtain ⟨𝒢, GT, T, -, h𝒢, hGT, -, hT⟩ := (H.group g n hyp).tripodMap
  obtain ⟨L, hL⟩ := ((H.galois ℚ).2 g n θ hyp).subgroup
  have : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.1 L.isClosed'.isCompact
  let p : L.toSubgroup →* 𝒢 :=
    ((MonoidHom.fst _ _).comp L.toSubgroup.subtype).codRestrict _ fun x => h𝒢.ge (hL.le x.2).1
  have value (x : L.toSubgroup) : ι x.1.2 = T (p x) :=
    let ⟨t, h, h'⟩ := (hL.le x.2).2
    ((hι _ _).1 h').trans ((hT (p x) t).1 h).symm
  refine ⟨_, _, equivOfBijective p (continuous_subtype_val.fst.subtype_mk _) ⟨fun x y h => ?_, fun s => ?_⟩,
    hL, h𝒢, fun _ => rfl⟩
  · exact Subtype.ext (Prod.ext congr($h.1) (injective (by rw [value, value, h])))
  · obtain ⟨σ, hσ⟩ := onto θ _ (hGT.le (T s).2)
    exact ⟨⟨(s, σ), hL.ge ⟨h𝒢.le s.2, _, (hT s _).2 rfl, hσ⟩⟩, rfl⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
