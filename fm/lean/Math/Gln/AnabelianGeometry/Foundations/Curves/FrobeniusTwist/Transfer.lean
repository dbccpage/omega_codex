import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedForm
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.LiftExistence

noncomputable section

open Classical

namespace PadicSections.G.KodairaSpencerTransfer

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.TwistIsomorphismExistence PadicSections.G.TwistIsomorphismOnConstants PadicSections.G.PlacePushforward PadicSections.G.FrobeniusTwistData
  PadicSections.G.FrobeniusPowerEquiv PadicSections.G.TwistFormGenerates PadicSections.G.TwistFormScalarAction PadicSections.G.TwistFormPlaces

theorem kodairaSpencerVanishingTransfer_of (hDn0 : CurveFormAuxiliaryA) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) (hKsE : KsE)
    (hLD : PlaceDivisorFirstStatement) (hTwP : TwP) : KodairaSpencerVanishingTransfer := by
  intro p k Ω _ _ _ hp hUm C hC hg L hSL hAr i F hF C₁ j Δ₁ hC₁ hTw hvan Δ D ks hD hKs q hq
  have : Fact p.Prime := ⟨hp⟩
  have hck : CharP k p := hUm.1
  have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hkc : IsAlgClosed k := hUm.2.1.isAlgClosed
  have hΩc : IsAlgClosed Ω := hUm.2.2.1
  have hc1 : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p
  obtain ⟨-, -, -, hyp311⟩ := hTwP p k Ω hp hUm C C₁ hC hC₁ i j hTw
  obtain ⟨Θ, hΘ⟩ := theta_exists p i (j : C.F →+* C₁.F) (fun z => by
    rw [← hTw.2 z]; simp [AlgHom.mem_range, RingHom.mem_range])
  have H : FrobeniusTwistData₄ p i C C₁ Θ j := ⟨hΘ, hyp311⟩
  set φ := iterateFrobeniusEquiv Ω p i with hφ
  have hφpow : ∀ a : Ω, φ.symm (a ^ p ^ i) = a := fun a => frob_symm_pow Ω a
  have hpowφ : ∀ a : Ω, (φ.symm a) ^ p ^ i = a := by
    intro a
    have := φ.apply_symm_apply a
    rwa [hφ, iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
  set D₁ : Ω → Ω := fun a => φ.symm (D (a ^ p ^ i)) with hD₁def
  have hpowL : ∀ a : Ω, a ∈ iO L → a ^ p ^ i ∈ (iO (Lpw p i L) : Subfield Ω) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 ha
    refine Subfield.mem_map.2 ⟨c ^ p ^ i, ?_, by rw [map_pow]⟩
    rw [lpw_eq_map_iterateFrobenius]; exact Subfield.mem_map.2 ⟨c, hc, by rw [iterateFrobenius_def]⟩
  have hsymmL : ∀ b : Ω, b ∈ (iO (Lpw p i L) : Subfield Ω) → φ.symm b ∈ (iO L : Subfield Ω) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hb
    obtain ⟨d, hd, rfl⟩ := exists_eq_pow_of_mem_lpw (p := p) (i := i) hc
    rw [map_pow, hφpow]
    exact Subfield.mem_map.2 ⟨d, hd, rfl⟩
  have hD₁ : DerOn (iO L) D₁ := by
    intro a ha b hb
    obtain ⟨h1, h2, h3⟩ := hD _ (hpowL a ha) _ (hpowL b hb)
    refine ⟨hsymmL _ h1, ?_, ?_⟩
    · simp only [hD₁def]
      rw [add_pow_char_pow, h2, map_add]
    · simp only [hD₁def]
      rw [mul_pow, h3, map_add, map_mul, map_mul, hφpow, hφpow]
  have hF₂ := fm_map_twist H hF
  obtain ⟨δ₁, hδ₁, hlift₁, hreg₁⟩ := PadicSections.G.LiftExistence.valuationDivisionOneDerivation_of hDn0 hDe hDe2 hKa0 hRs hKsE hLD
    p k Ω hp hUm C₁ hC₁ L (F.map Θ.toRingHom) hSL hF₂ D₁ hD₁ Δ₁
    (fun ks h => hvan _ D₁ ks hF₂ hD₁ h)
  have hmemF : ∀ y ∈ F.map Θ.toRingHom, Θ.symm y ∈ F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hy
    show Θ.symm (Θ x) ∈ F
    rw [RingEquiv.symm_apply_apply]; exact hx
  have hΘF : ∀ x ∈ F, Θ x ∈ F.map Θ.toRingHom := fun x hx => Subfield.mem_map.2 ⟨x, hx, rfl⟩
  set δ : C.F → C.F := fun f => Θ.symm (δ₁ (Θ f)) with hδdef
  have hδ : DerOn F δ := by
    intro a ha b hb
    obtain ⟨h1, h2, h3⟩ := hδ₁ _ (hΘF a ha) _ (hΘF b hb)
    refine ⟨hmemF _ h1, ?_, ?_⟩
    · simp only [hδdef]; rw [map_add, h2, map_add]
    · simp only [hδdef]
      rw [map_mul, h3, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  have hlift : ∀ b : Ω, b ∈ (iO (Lpw p i L) : Subfield Ω) → δ (algebraMap Ω C.F b) = algebraMap Ω C.F (D b) := by
    intro b hb
    simp only [hδdef]
    rw [twist_algebraMap_eq_iterateFrobeniusEquiv_symm H, hlift₁ _ (hsymmL b hb), twist_symm_algebraMap_eq_pow H]
    congr 1
    simp only [hD₁def]
    rw [hpowφ, hpowφ]
  have hreg : ∀ V : C.CurvePlace₂, ∀ f ∈ F, f ∈ V.1 → δ f - (0 : C.CurvePlace₂ →₀ C.F) V * Δ.dr f ∈ V.1 := by
    intro V f hf hfV
    rw [Finsupp.zero_apply, zero_mul, sub_zero]
    have he : ∀ c : Ω, Θ.symm (algebraMap Ω C₁.F c) ∈ V.1 := fun c => by
      rw [twist_symm_algebraMap_eq_pow H]; exact V.2.1 _
    have hW := hreg₁ (placeImage₂ Θ V he) (Θ f) (hΘF f hf) (by
      rw [mem_push, RingEquiv.symm_apply_apply]; exact hfV)
    rwa [mem_push] at hW
  have := hKs δ 0 hδ hlift hreg q hq
  rw [← this]
  simp [CoordinateDerivation₂.pr]

end PadicSections.G.KodairaSpencerTransfer
