import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.ClosureEmbeddingSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.TwoMarkedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GaloisActionOnGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.LineGroupFree

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable (l : ℕ) [Fact l.Prime]

theorem line_group_exists : Ex_Cut l := by
  intro k _ _ Ω _ _ _ _ _ ι ε m p hε hι hp
  have hgal := isGalois_ratFunc_closure (K := k) (Ω := Ω)
  have hN : (geN l (Ω := Ω) p).Normal := ge_N_normal l p
  have hC : IsClosed (geN l (Ω := Ω) p : Set (Ω ≃ₐ[RatFunc k] Ω)) := ge_N_closed l p
  have hT : TotallyDisconnectedSpace ((Ω ≃ₐ[RatFunc k] Ω) ⧸ geN l (Ω := Ω) p) := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hC
  let π : (Ω ≃ₐ[RatFunc k] Ω) →* (Ω ≃ₐ[RatFunc k] Ω) ⧸ geN l (Ω := Ω) p := QuotientGroup.mk' _
  have hπc : Continuous π := QuotientGroup.continuous_mk
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπk : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k p γ := fun γ => QuotientGroup.eq_one_iff γ
  have hle : geN l (Ω := Ω) p ≤ (dn_res hι).ker := fun γ hγ => by
    obtain ⟨hg, -⟩ := hγ
    exact AlgEquiv.ext fun s => ι.injective ((dn_res_spec hι γ s).trans (hg _ (ge_ιalg s hι)))
  let pr : (Ω ≃ₐ[RatFunc k] Ω) ⧸ geN l (Ω := Ω) p →* AbsGaloisGroup₂ k := QuotientGroup.lift _ (dn_res hι) hle
  have hpr : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, pr (π γ) = dn_res hι γ := fun _ => rfl
  have hsp : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s) := fun γ s => dn_res_spec hι γ s
  have hprc : Continuous pr := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (dn_res_cont hι)
  have hprs : Function.Surjective pr := fun σ => by
    obtain ⟨γ, hγ⟩ := decompositionGroup_eq_closure_group_image k k Ω ι hι σ fun z c h => by
      have e : z = algebraMap k (Kb k) c := ι.injective (h.trans (hι c).symm)
      rw [e, σ.commutes]
    exact ⟨π γ, proj_eq_of_embedding_eq hsp hγ⟩
  have := co_cpt hprc
  have c : Continuous (co_geo hι hsp) := continuous_induced_rng.2 (hπc.comp continuous_subtype_val)
  have s : Function.Surjective (co_geo hι hsp) := fun f => by
    obtain ⟨γ, hγ⟩ := hπs f.1
    have h1 : dn_res hι γ = 1 := by rw [← hpr, hγ]; exact f.2
    exact ⟨⟨γ, ge_res_geo hι h1⟩, Subtype.ext hγ⟩
  have hk : ∀ γ : Geo k Ω, co_geo hι hsp γ = 1 ↔ InL l k p (γ : Ω ≃ₐ[RatFunc k] Ω) := fun γ =>
    Subtype.ext_iff.trans (hπk γ)
  obtain ⟨z, hz, hν⟩ := line_group_free_on_conj_canonical_generators l (ζ := fun M : ℕ+ => ι (ε M)) (fun M => (hε.1 M).map_of_injective ι.injective)
    (fun M N => by rw [← map_pow, hε.2]) hp c s hk
  have hM : IsMarkedMap pr ε z k p ι π := by
    refine ⟨hπc, hsp, fun γ h => (hπk γ).2 ?_, fun i => ?_⟩
    · obtain ⟨O, a, h1, h2, h3⟩ := h
      exact ⟨h3.1, fun V _ _ _ hV => hV ⟨γ, h3.1⟩ ⟨O, a, h1, h2, h3⟩⟩
    · obtain ⟨ν, h1, h2⟩ := hν i
      obtain ⟨f, hf⟩ := isConj_iff.1 h2.symm
      exact ⟨ν, f, h1, (congrArg Subtype.val hf).symm⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT, pr, z, π,
    mx_of_isMarkedMap l hε hι hprc hprs hz.1 hM hπs, hz, hM, hπs, hπk⟩

theorem ge_ex (_hF : Fr_Cut l) : Ex_Cut l := line_group_exists l

end
end AbsoluteGrothendieck.GenusZeroProLGluing
