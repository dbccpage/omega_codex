import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.NearlyEquivalentMembers
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

theorem sat_of {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : ArtinGalois.Pair.sat φ v = a := by
  unfold ArtinGalois.Pair.sat
  have hex : ∃ a, RamanujanSelberg.Sat v φ a := ⟨a, h⟩
  rw [dif_pos hex]
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique h0 hex.choose_spec h

theorem memDiff_of (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) {k : Fld} [NumberField k] [IsCMField k]
    {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} (τ τ' : ArtinGalois.PW.Mem Tw i)
    (h : ∀ᶠ w in Filter.cofinite, ∀ hw : w ∉ Tw.S, τ.1 ⟨w, hw⟩ = τ'.1 ⟨w, hw⟩) : τ = τ' := by
  obtain ⟨f, hm⟩ := ArtinGaloisProofs.ThetaSpectralExpansion.floor_of Tw i τ
  obtain ⟨f', hm'⟩ := ArtinGaloisProofs.ThetaSpectralExpansion.floor_of Tw i τ'
  have hn : ArtinGalois.Pair.Near f f' := by
    have hS : ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, w ∉ Tw.S := (Tw.S.finite_toSet).compl_mem_cofinite
    filter_upwards [h, hS] with w h1 h2
    intro m _
    show ArtinGalois.Pair.ps (ArtinGalois.Pair.sat f.φ w) m = ArtinGalois.Pair.ps (ArtinGalois.Pair.sat f'.φ w) m
    rw [sat_of f.cusp.ne (hm.2.2.1 ⟨w, h2⟩), sat_of f'.cusp.ne (hm'.2.2.1 ⟨w, h2⟩), h1 h2]
  apply Subtype.ext
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.EpsilonGammaBounds.ofForm_ex hT.comp hL (ArtinGaloisProofs.FamilyCount.member_sph hm)
  have h1 := hNP a ε r hL k f φ hφ
  have hφ' := h1.1 f' (ArtinGaloisProofs.FamilyCount.member_sph hm') hn
  have h2 := hNP a ε r hL k f' φ hφ'
  funext w
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.BaseChangeGaloisConductor.exists_deg hT.llc (LocalCorrespondence.lf w.1) 1
  have a1 := (h1.2.1 w.1 (τ.1 w) (hm.2.2.1 w)).2 Φ (by simpa using hΦ)
  have a2 := (h2.2.1 w.1 (τ'.1 w) (hm'.2.2.1 w)).2 Φ (by simpa using hΦ)
  exact a1.symm.trans a2

end ArtinGaloisProofs.HeckeSpectralProjection
