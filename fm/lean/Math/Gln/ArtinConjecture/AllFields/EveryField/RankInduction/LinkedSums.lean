import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.TangentTriples
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)}

theorem IsBase.link (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    ∀ 𝔭 : Ideal (𝒰 O D.K n), 𝔭.IsPrime → sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔭 → 𝔭 ≤ 𝔶 →
    ∀ d₁ ∈ Tan ((mkₐ O 𝔭).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((mkₐ O 𝔭).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    ∃ u ∉ 𝔶, ∃ d ∈ Tan (mkₐ O 𝔭) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (_ ⧸ 𝔭), ∃ s : WildPrime D.K → _ ⧸ 𝔭,
      (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = mkₐ O 𝔭 u * d₁ r) ∧
      let P := (uS O D.K C.k').map ((mkₐ O 𝔭).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - mkₐ O 𝔭 u * d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } := by
  classical
  filter_upwards [ArtinAllFieldsProofs.TwoBlockLinking.smooth_src h C X, ArtinAllFieldsProofs.TwoBlockLinking.smooth_tgt h C X, ArtinAllFieldsProofs.TwoBlockLinking.tan_base_phi h C X]
    with S h1 h2 h3
  have : IsCNL (ArtinAllFieldsProofs.TwoBlockLinking.Tgt O D n ⧸ ArtinAllFieldsProofs.TwoBlockLinking.tgtIdeal O D C S X) := h1.isCompleteNoetherianLocal_quotient₄
  have hΦ := SmoothAt.of_tan h1 h2 (ArtinAllFieldsProofs.TwoBlockLinking.src_le C S X) h3
  obtain ⟨u, hu, H⟩ := hΦ.exists_tan
  intro 𝔭 h𝔭 hle hy d₁ hd₁ d₂ hd₂
  have hs : sols O n S ≤ 𝔭 := le_sup_left.trans hle
  have := h𝔭
  have : IsCNL (𝒰 O D.K n ⧸ 𝔭) := ArtinAllFieldsProofs.DerivationTangentSolutions.isCNL_quotient_of_isPrime_of_sols_le 𝔭 h𝔭 hs
  have : IsLocalHom ((mkₐ O 𝔭).comp (ArtinAllFieldsProofs.TwoBlockLinking.triv O D)) := ArtinAllFieldsProofs.TwoBlockLinking.local_triv 𝔭
  obtain ⟨d, hd, hdA, hdB, hdL⟩ := ArtinAllFieldsProofs.TwoBlockLinking.exists_src_tan C S X 𝔭 hle d₁ hd₁ d₂ hd₂
  obtain ⟨d', hd', hΦd⟩ := H ((mkₐ O 𝔭).comp (ArtinAllFieldsProofs.TwoBlockLinking.triv O D)) (ArtinAllFieldsProofs.TwoBlockLinking.tgt_le_ker C S X 𝔭 hle) d hd
  obtain ⟨ψ, hψ, s, hψ0, key⟩ := ArtinAllFieldsProofs.TwoBlockLinking.tan_split C S X 𝔭 hs d' hd'
  have hA : ∀ r, d' (ArtinAllFieldsProofs.TwoBlockLinking.inS O D (C.constituentSubMap O _ r)) = mkₐ O 𝔭 (ArtinAllFieldsProofs.TwoBlockLinking.triv O D u) * d₁ r := fun r => by
    have e := hΦd (ArtinAllFieldsProofs.TwoBlockLinking.inA O D C r)
    have e2 : ArtinAllFieldsProofs.TwoBlockLinking.Φ O D C (ArtinAllFieldsProofs.TwoBlockLinking.inA O D C r) = ArtinAllFieldsProofs.TwoBlockLinking.inS O D (C.constituentSubMap O D.K r) :=
      DFunLike.congr_fun (ArtinAllFieldsProofs.TwoBlockLinking.phi_comp_inA C) r
    rw [e2, hdA] at e; exact e
  have hB : ∀ r, d' (ArtinAllFieldsProofs.TwoBlockLinking.otherTw O D C r) = mkₐ O 𝔭 (ArtinAllFieldsProofs.TwoBlockLinking.triv O D u) * d₂ r := fun r => by
    have e := hΦd (ArtinAllFieldsProofs.TwoBlockLinking.inB O D C r)
    have e2 : ArtinAllFieldsProofs.TwoBlockLinking.Φ O D C (ArtinAllFieldsProofs.TwoBlockLinking.inB O D C r) = ArtinAllFieldsProofs.TwoBlockLinking.otherTw O D C r :=
      DFunLike.congr_fun (ArtinAllFieldsProofs.TwoBlockLinking.phi_comp_inB C) r
    rw [e2, hdB] at e; exact e
  have hL : ∀ x, d' (ArtinAllFieldsProofs.TwoBlockLinking.inS O D (toLoc O D.K n x)) = 0 := fun x => by
    have e := hΦd (ArtinAllFieldsProofs.TwoBlockLinking.inL O D C x)
    have e2 : ArtinAllFieldsProofs.TwoBlockLinking.Φ O D C (ArtinAllFieldsProofs.TwoBlockLinking.inL O D C x) = ArtinAllFieldsProofs.TwoBlockLinking.inS O D (toLoc O D.K n x) :=
      DFunLike.congr_fun (ArtinAllFieldsProofs.TwoBlockLinking.phi_comp_inL C) x
    rw [e2, hdL, mul_zero] at e; exact e
  refine ⟨ArtinAllFieldsProofs.TwoBlockLinking.triv O D u, hu, d' ∘ₗ (ArtinAllFieldsProofs.TwoBlockLinking.inS O D).toLinearMap, ⟨fun a b => ?_, fun x hx => ?_⟩, ψ, hψ, s, hψ0,
    hA, ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hd'.1, ArtinAllFieldsProofs.TwoBlockLinking.mk_triv_inS]
  · rcases hx with hx | ⟨x, rfl⟩
    · exact hd'.2 _ (ArtinAllFieldsProofs.TwoBlockLinking.inS_mem_targetIdeal C S X hx)
    · exact hL x
  · dsimp only at key ⊢
    rw [← key]
    congr 1
    funext r
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hB]

end ArtinAllFields.EF.RankInduction₂
