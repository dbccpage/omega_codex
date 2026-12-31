import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueAutomorphism.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem towerGalois_layer (hD : UnramifiedLTowerHasGoodReduction) (hU : TrivialInertiaIffUnramified)
    {l : ℕ} {k F A Fb Ab : Type} [Field k] [Field F] [Field A] [Field Fb] [Field Ab]
    [Algebra k F] [Algebra F A] {O : ValuationSubring k} [Algebra (IsLocalRing.ResidueField O) Fb]
    [Algebra Fb Ab] {S : Set (HPlace k F)} (R : GoodReductionWithPlaces k O F Fb S) (hS : IsClosedEquicharRankOneValuedField k O) (hb : twBase k F A l)
    (hb' : twBase (IsLocalRing.ResidueField O) Fb Ab l)
    (B : ValuationSubring (twT k F A l S))
    (hBc : B.comap (algebraMap F (twT k F A l S)) = R.Gr.A)
    (r : B →+* twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT k F A l S) < 1)
    (hra : ∀ (a : F) (h : algebraMap F (twT k F A l S) a ∈ B),
      r ⟨_, h⟩ = algebraMap Fb (twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet) (R.Gr.red a))
    (hB : ∀ (σ : towerGaloisGroup₂ k F A l S) (x : twT k F A l S), σ x ∈ B ↔ x ∈ B)
    (ρ : towerGaloisGroup₂ k F A l S →* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb Ab l R.redSet)
    (hρ : ∀ (σ : towerGaloisGroup₂ k F A l S) (b c : B), (c : twT k F A l S) = σ b → ρ σ (r b) = r c)
    (E0 : IntermediateField F A) [FiniteDimensional F E0] [IsGalois F E0]
    (hdeg : ∃ a : ℕ, Module.finrank F E0 = l ^ a) (hunr : twUnramOff k F A S E0)
    (hle : E0 ≤ twT k F A l S) :
    (∀ σ : towerGaloisGroup₂ k F A l S, (∀ b : B, ((b : twT k F A l S) : A) ∈ E0 → ρ σ (r b) = r b) →
      ∀ x : twT k F A l S, (x : A) ∈ E0 → σ x = x) ∧
    ∀ τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb Ab l R.redSet, ∃ σ : towerGaloisGroup₂ k F A l S,
      ∀ b : B, ((b : twT k F A l S) : A) ∈ E0 → ρ σ (r b) = τ (r b) := by
  letI : Algebra k A := ((algebraMap F A).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcu : IsUnramifiedOffPlaces S E0 :=
    (hU k F A l hb.1 hb.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 S E0 inferInstance inferInstance hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', hA1, -, -, huniq, hred, -, hgalb, -, -, φ, hφ⟩ :=
    hD k O F Fb S l hS hb.2.2.2.2.1 hb'.2.2.2.2.2 R E0 hdeg hcu
  letI : Algebra E0 (twT k F A l S) := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower F E0 (twT k F A l S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Normal F (twT k F A l S) := (isGalois_proLTower k F A l _).to_normal
  haveI : Normal Fb Fb' := hgalb.to_normal
  have hA' : R'.Gr.A = B.comap (algebraMap E0 (twT k F A l S)) := by
    refine (huniq _ ?_).symm
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hBc
  have hLT : ∀ c : Fb, ∃ a : F, ∃ h1 : algebraMap F E0 a ∈ R'.Gr.A,
      ∃ h2 : algebraMap F (twT k F A l S) a ∈ B, R'.Gr.res ⟨_, h1⟩ = algebraMap Fb Fb' c ∧
        r ⟨_, h2⟩ = algebraMap Fb (twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet) c := by
    intro c
    obtain ⟨⟨a, ha⟩, rfl⟩ := R.Gr.res_surj c
    have h1 : algebraMap F E0 a ∈ R'.Gr.A := by
      have : a ∈ R'.Gr.A.comap (algebraMap F E0) := by rw [hA1]; exact ha
      exact this
    have h2 : algebraMap F (twT k F A l S) a ∈ B := by
      have : a ∈ B.comap (algebraMap F (twT k F A l S)) := by rw [hBc]; exact ha
      exact this
    refine ⟨a, h1, h2, ?_, ?_⟩
    · rw [← PadicSections.V.Defs_red_mem _ h1, hred a ha, PadicSections.V.Defs_red_mem _ ha]
    · rw [hra a h2, PadicSections.V.Defs_red_mem _ ha]
  obtain ⟨hi, hs⟩ := residue_automorphism_main B r hrk hB ρ hρ R'.Gr.A hA' R'.Gr.res R'.Gr.res_surj
    R'.Gr.res_eq_zero R'.Gr.red (fun a h => PadicSections.V.Defs_red_mem _ h) hLT φ (fun σ a h => hφ σ a h)
  refine ⟨fun σ h x hx => ?_, fun τ => ?_⟩
  · have := hi σ (fun b ⟨e, he⟩ => h b (by rw [← he]; exact e.2)) ⟨x, hx⟩
    exact this
  · obtain ⟨σ, hσ⟩ := hs τ
    exact ⟨σ, fun b hb => hσ b ⟨⟨_, hb⟩, rfl⟩⟩

end PadicSections.G.FunctionFieldLanglands
