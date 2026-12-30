import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_action_apply₃ {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
    (hA : isJointlyContinuousAction p H0 F ρ) (σ : H0) : Continuous (ρ σ) :=
  hA.comp (continuous_const.prodMk continuous_id)

theorem hodgeTateJets_pass_to_quotients : HodgeTateJetsPassToQuotients p := by
  intro H0 F _ _ _ _ _ _ ρ E _ _ _ _ _ _ ρ' π hH0 hA hπ hs he hJ N hN hNn j
  have hNo : IsOpen ((N.comap π : Subgroup F) : Set F) := hN.preimage hπ
  obtain ⟨H, hH, hHH, hsp⟩ := hJ (N.comap π) hNo (hNn.comap π) j
  obtain ⟨H2, hH2, -, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hA _ hNo
  have hq : Topology.IsQuotientMap π := (hπ.isClosedMap).isQuotientMap hπ hs
  have hc : ∀ σ : H0, Continuous (ρ' σ) := fun σ => by
    rw [hq.continuous_iff]
    have : ρ' σ ∘ π = π ∘ ρ σ := funext fun z => (he σ z).symm
    rw [this]
    exact hπ.comp (continuous_action_apply₃ p hA σ)
  refine ⟨H ⊓ H2, by rw [Subgroup.coe_inf]; exact hH.inter hH2, inf_le_left.trans hHH, fun f hf => ?_⟩
  let L : (E → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] π
  have hL : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ hs
  have hst : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H ⊓ H2 → ∀ u ∈ N, ρ' σ u ∈ N := by
    intro σ hσ u hu
    obtain ⟨v, rfl⟩ := hs u
    rw [← he]
    exact (hK σ hσ.2 v).2 hu
  have h1 : L f ∈ funsKilledByDiffs p (N.comap π) j := by
    refine ⟨hf.1.comp hπ, fun l h1 h2 y => ?_⟩
    have := dif_comp_monoidHom₂ π l fun z => f (z * π y)
    rw [hf.2 _ (by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact h1 w hw) (by simpa using h2)] at this
    rw [← this]
    congr 1
    funext z
    rw [← map_mul]
    rfl
  have h2 := mem_span_weightVectors_of_stable p ρ (H ⊓ H2) ((funsKilledByDiffs p N j).map L) (by
      rintro σ hσ _ ⟨f', hf', rfl⟩
      refine ⟨semilinearPullback p ρ' σ f', semilinearPullback_mem_funsKilledByDiffs p ρ' σ (hc σ) N (hst σ hσ) j f' hf', ?_⟩
      funext y
      change inertiaRingHom p _ (f' (ρ' σ (π y))) = inertiaRingHom p _ (f' (π (ρ σ y)))
      rw [he]) (L f) ⟨f, hf, rfl⟩
    (Submodule.span_mono (by
      rintro f' ⟨-, k, hk⟩
      exact ⟨k, fun σ hσ => hk σ hσ.1⟩) (hsp _ h1))
  rw [← Submodule.apply_mem_span_image_iff_mem_span hL]
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨⟨f', hf', rfl⟩, k, hk⟩
  refine ⟨f', ⟨hf', k, fun σ hσ y => ?_⟩, rfl⟩
  obtain ⟨v, rfl⟩ := hs y
  rw [← he]
  exact hk σ hσ v

theorem augmentationJetsHodgeTate_restrict {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    (ρ : H0 →* MulAut F) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut D) (i : D → F) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H1 D ρ1) (he : ∀ (σ : H1) (v : D), i (ρ1 σ v) = ρ ⟨σ, h σ.2⟩ (i v)) (hJ : AugmentationJetsHodgeTate p ρ)
    (hx : ∀ N : Subgroup D, IsOpen (N : Set D) → N.Normal → ∃ N2 : Subgroup F, IsOpen (N2 : Set F) ∧ N2.Normal ∧
      ∀ j : ℕ, ∀ f ∈ funsKilledByDiffs p N j, ∃ f' ∈ funsKilledByDiffs p N2 j, ∀ v : D, f' (i v) = f v) : AugmentationJetsHodgeTate p ρ1 := by
  intro N hN hNn j
  obtain ⟨N2, hN2, hN2n, hext⟩ := hx N hN hNn
  obtain ⟨H, hH, hHH, hsp⟩ := hJ N2 hN2 hN2n j
  obtain ⟨H2, hH2, h21, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ1 hH1 hA _ hN
  refine ⟨H ⊓ H2, by rw [Subgroup.coe_inf]; exact hH.inter hH2, inf_le_right.trans h21, fun f hf => ?_⟩
  obtain ⟨f', hf', e⟩ := hext j f hf
  refine mem_span_weightVectors_of_stable p ρ1 (H ⊓ H2) (funsKilledByDiffs p N j) (fun σ hσ => semilinearPullback_mem_funsKilledByDiffs p ρ1 σ (continuous_action_apply₃ p hA σ) N
    (fun u hu => (hK σ hσ.2 u).2 hu) j) f hf ?_
  have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] i) (hsp f' hf')
  have e2 : LinearMap.funLeft ℂ_[p] ℂ_[p] i f' = f := funext e
  rw [e2] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨-, k, hk⟩, rfl⟩
  refine ⟨k, fun σ hσ y => ?_⟩
  change g (i (ρ1 σ y)) = _ * ((σ : padicInertiaSubgroup p) • g (i y))
  rw [he]
  exact hk ⟨σ, h σ.2⟩ hσ.1 (i y)

end
end AbsoluteGrothendieck.UniformWeights.Jet
