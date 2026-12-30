import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.InertComparison
set_option autoImplicit false
open Polynomial MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem splitFactor_ne_zero {G : Glob F k} (Q : QS G) (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.splitProportionalityFactor c ω₁ ω₂ s ≠ 0 := by
  unfold QS.splitProportionalityFactor
  have hn : ∀ i, (((‖algebraMap k Q.x.K (c i)‖ * ‖algebraMap k Q.x.K (G.c.σ (c i))‖ : ℝ)) : ℂ) ≠ 0 := fun i => by
    have h1 : algebraMap k Q.x.K (c i) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k Q.x.K).injective]; exact (c i).ne_zero
    have h2 : algebraMap k Q.x.K (G.c.σ (c i)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k Q.x.K).injective, map_eq_zero_iff _ G.c.σ.injective]
      exact (c i).ne_zero
    exact_mod_cast mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)) (Units.ne_zero _)
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (hn 0))
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (hn 1))

theorem split_core {G : Glob F k} {m r' : ℕ} (hA : SplitLocalIdentityUnitary G m r') (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction)
    (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr) (hnx : IsCompactMeasureNormalized Q.D) (hny : IsCompactMeasureNormalized Q.Dy)
    (ω ω' : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E E' : SplitWhittakerFamily Q m Φ)
    (hT : Q.Test ω Φ) (hT' : Q.Test ω' Φ) (hU : IsUniformSplitFamily E) (hU' : IsUniformSplitFamily E') (hu : IsUnitaryCharacter₂ ω) (hu' : IsUnitaryCharacter₂ ω')
    (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (hg1 : σ₁.Generic) (hg2 : σ₂.Generic)
    (he1 : HasExponentsBelowHalf σ₁) (he2 : HasExponentsBelowHalf σ₂) (hc1 : σ₁.IsCentralCharacter ω₁) (hc2 : σ₂.IsCentralCharacter ω₂)
    (pa pb : Polynomial ℂ) (hgf : GamFlatS G Q σ₁ σ₂ pa pb)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)) (hV1 : V ∈ nhds 1) (hV2 : IsCompact V)
    (hV3 : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V)
    (hH : ∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂)
    (hE : ∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s))
    (hE' : ∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E'.W₁ o (g₁ * h₁) = E'.W₁ o g₁ ∧ E'.W₂ o (g₂ * h₂) = E'.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s))
    (W₁ : Q.x.G (r' + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ⁻¹) (W₂ : Q.x.G (r' + 1) → ℂ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ)
    (hs1 : SpecialD Q.D V W₁) (hs2 : SpecialD Q.D V W₂) :
    (∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧ ∃ C : ℝ, ∀ s : ℂ, s.re < C →
        (∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) *
          hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C →
        (∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) =
        ∫ o, E'.f o * (rankinSelbergGamma Q.D (E'.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma Q.Dm (E'.τ₂ o) σ₂ (1 / 2 + s)) ∂E'.μ := by
  obtain ⟨c, M₀, hM⟩ := hA Q a εf rr hL hnx hny
  obtain ⟨ha, hb, hb0, ⟨C, hC⟩, hJ⟩ :=
    hM ω Φ E hT hU hu σ₁ σ₂ ω₁ ω₂ hg1 hg2 he1 he2 hc1 hc2 V hV1 hV2 hV3 hH pa pb hgf hE W₁ hW₁ W₂ hW₂ hs1 hs2
  obtain ⟨ha', hb', hb0', ⟨C', hC'⟩, hJ'⟩ :=
    hM ω' Φ E' hT' hU' hu' σ₁ σ₂ ω₁ ω₂ hg1 hg2 he1 he2 hc1 hc2 V hV1 hV2 hV3 hH pa pb hgf hE' W₁ hW₁ W₂ hW₂ hs1 hs2
  refine ⟨⟨ha, hb, hb0, C, hC⟩, ?_⟩
  have polarization_condition : ha * hb' = ha' * hb := by
    refine pol_eq (fun t : ℝ => (Q.x.q : ℂ) ^ (-(t : ℂ))) (fun t : ℝ => (Q.y.q : ℂ) ^ (-(2 * (t : ℂ))))
      (injective_cpow_neg _ (one_lt_q _)) (injective_cpow_neg_two_mul _ (one_lt_q _))
      (fun t n => Q.slice (m + 1) (r' + 1) Φ n W₁ W₂ (t : ℂ)) (fun t => Q.splitProportionalityFactor c ω₁ ω₂ (t : ℂ))
      (fun t => splitFactor_ne_zero Q c ω₁ ω₂ _) pa pb ha hb ha' hb' hgf.1 M₀ M₀ ?_ ?_
    · intro t ht; exact hJ (t : ℂ) (by simpa using ht)
    · intro t ht; exact hJ' (t : ℂ) (by simpa using ht)
  exact agree_of _ (one_lt_q _) _ _ ha hb ha' hb' hb0 hb0' C C' hC hC' polarization_condition

end ArtinGaloisProofs.LocalDataUniqueness
