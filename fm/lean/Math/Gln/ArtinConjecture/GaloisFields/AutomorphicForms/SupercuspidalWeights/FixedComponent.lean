import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.UnitaryCentralCharacter
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.PureDataAtPlaces
open ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces

def Pin {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) {Tw : Tower2 k} {n : ℕ}
    (v : (ArtinGalois.PW.places k).V) (h : (ArtinGalois.PW.places k).split v) (i : ArtinGalois.PW.Fam Tw)
    (σ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) : Prop :=
  ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
    ArtinGalois.Aut.Loc (g.Qs v h).w φ σ

theorem core (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS)
    {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    (hN : Tw.N = 2 * n + 1) (τ : ArtinGalois.PW.Mem Tw i) (v : (ArtinGalois.PW.places k).V) (h : (ArtinGalois.PW.places k).split v)
    (hvS : v.1 ∈ Tw.S) (ρ₁ ρ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) (hpin : Pin g v h i ρ₁) (hd : ρ₁.IsDual ρ₂) :
    ∃ b₀ : ℝ, ∀ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
      ∀ W₁ ∈ σ₁.Wh (g.Qs v h).D.ψ, ∀ W₂ ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      (g.Qs v h).Bv ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b₀ ∧
        ∀ b, (g.Qs v h).Bv ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b → b = b₀ := by
  obtain ⟨φ₀, hφ₀c, hm₀⟩ := exists_memberForm hN τ
  have hτi : τ.1 ∈ i.2.1 := τ.2.1
  have hl₀ : ArtinGalois.Aut.Loc (g.Qs v h).w φ₀ ρ₁ := hpin τ.1 hτi φ₀ hφ₀c hm₀
  have hw : (g.Qs v h).w ∈ Tw.S := by rw [(g.hs v h).1]; exact hvS
  obtain ⟨hsc, ω, hcc, hu⟩ := sc_cc hT hSL hST hm₀ hw hl₀
  obtain ⟨-, b₀, -, hb⟩ := hSch _ _ g.G (g.Qs v h) (2 * n) (g.hs v h).2.1 (g.hs v h).2.2.1 ρ₁ ρ₂ hsc hd ⟨ω, hcc, hu⟩
  refine ⟨b₀, fun σ₁ σ₂ φ hφ hl hd' W₁ hW₁ W₂ hW₂ h1 h2 => ?_⟩
  obtain ⟨hφc, hmφ⟩ := hφ
  have hl' : ArtinGalois.Aut.Loc (g.Qs v h).w φ ρ₁ := hpin τ.1 hτi φ hφc hmφ
  have i1 : σ₁.Iso ρ₁ := loc_iso hT ⟨2 * n + 1, Nat.succ_pos _, φ, hφc⟩ (g.Qs v h).w hl hl'
  have i2 : σ₂.Iso ρ₂ := iso_symm (dual_uniq hT hd (iso_dual i1 hd'))
  rw [whittakerModel_eq_of_iso₂ i1] at hW₁
  rw [whittakerModel_eq_of_iso₂ i2] at hW₂
  obtain ⟨hb1, hb2⟩ := hb W₁ hW₁ W₂ hW₂ h1 h2
  exact ⟨(localMass_iso _ _ i1 i2 _).2 hb1, fun b hb' => hb2 b ((localMass_iso _ _ i1 i2 _).1 hb')⟩

end ArtinGaloisProofs.PureDataAtPlaces
