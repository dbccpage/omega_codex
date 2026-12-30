import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.SplitComparison
set_option autoImplicit false
open Polynomial MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.EllipticWhittakerLocal

def ExI : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QL G) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic →
  ∀ (ω ω' : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E E' : Fam Q m Φ),
  Q.Test ω Φ → Q.Test ω' Φ →
  ∃ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ nhds 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) ∧
    (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
        E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) ∧
    (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
        E'.W o (g * p) = E'.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) ∧
    ∃ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W'

def ExS : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic →
  ∀ (ω ω' : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E E' : SplitWhittakerFamily Q m Φ),
  Q.Test ω Φ → Q.Test ω' Φ →
  ∃ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ nhds 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) ∧
    (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) ∧
    (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E'.W₁ o (g₁ * h₁) = E'.W₁ o g₁ ∧ E'.W₂ o (g₂ * h₂) = E'.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) ∧
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∃ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ ∧ SpecialD Q.D V W₂

theorem main_of (hI : ExI) (hS : ExS) : ArtinGalois.AutomorphicHeckeAnalysis.LocalUniquenessRestated.LocUniqP := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalUniquenessRestated.LocUniqP ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.LocUniq'
  intro hLocU hLocB hLam k _ _ g n r v hr0 hr2 a ε rr hL
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hr' : 2 * (r' + 1) < 2 * n + 1 := hr2
  refine ⟨fun h σ' hg he hcc Φ ω ω' E E' hT hu hU hT' hu' hU' => ?_,
    fun h σ₁ σ₂ hg1 hg2 he1 he2 hc1 hc2 Φ ω ω' E E' hT hu hU hT' hu' hU' => ?_⟩
  · obtain ⟨ωP, hcc⟩ := hcc
    have hA := (hLocU _ _ g.G (2 * n) r' hodd hr').1
    obtain ⟨lam, hlam⟩ := hLam _ _ g.G (g.Qi v h) a ε rr hL
    obtain ⟨pa, pb, hgf⟩ := hLocB.l5 _ _ g.G (g.Qi v h) r' σ' hg
    obtain ⟨V, hV1, hV2, hV3, hH, hE, hE', W', hW', hsp⟩ := hI _ _ g.G (g.Qi v h) (2 * n) r' hr' σ' hg ω ω' Φ E E' hT hT'
    obtain ⟨h1, h2⟩ := inert_core hA (g.Qi v h) a ε rr lam hL hlam (g.hi v h).2.1 (g.hi v h).2.2.1 ω ω' Φ E E'
      hT hT' hU hU' hu hu' σ' ωP hg he hcc pa pb hgf V hV1 hV2 hV3 hH hE hE' W' hW' hsp
    exact ⟨h1, h2⟩
  · obtain ⟨ω₁, hc1⟩ := hc1
    obtain ⟨ω₂, hc2⟩ := hc2
    have hA := (hLocU _ _ g.G (2 * n) r' hodd hr').2
    obtain ⟨pa, pb, hgf⟩ := hLocB.l5s _ _ g.G (g.Qs v h) r' σ₁ σ₂ hg1 hg2
    obtain ⟨V, hV1, hV2, hV3, hH, hE, hE', W₁, hW₁, W₂, hW₂, hs1, hs2⟩ :=
      hS _ _ g.G (g.Qs v h) (2 * n) r' hr' σ₁ σ₂ hg1 hg2 ω ω' Φ E E' hT hT'
    obtain ⟨h1, h2⟩ := split_core hA (g.Qs v h) a ε rr hL (g.hs v h).2.1 (g.hs v h).2.2.1 ω ω' Φ E E'
      hT hT' hU hU' hu hu' σ₁ σ₂ ω₁ ω₂ hg1 hg2 he1 he2 hc1 hc2 pa pb hgf V hV1 hV2 hV3 hH hE hE' W₁ hW₁ W₂ hW₂ hs1 hs2
    exact ⟨h1, h2⟩

end ArtinGaloisProofs.LocalDataUniqueness
