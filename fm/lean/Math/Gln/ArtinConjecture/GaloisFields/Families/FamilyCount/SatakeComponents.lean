import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers

variable {k : Type} [Field k] [NumberField k]

theorem loc_of_sat {n : ℕ} {φ φ' : RamanujanSelberg.G k n → ℂ} (hφ' : φ' ≠ 0) (hs' : ArtinGalois.Aut.Sph φ') (S : Finset (RamanujanSelberg.Pl k))
    (h : ∀ u ∉ S, ∃ a, RamanujanSelberg.Sat u φ a ∧ RamanujanSelberg.Sat u φ' a) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n}
    (hl : ArtinGalois.Aut.Loc w φ σ) : ArtinGalois.Aut.Loc w φ' σ := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := hl
  refine ⟨hs', T, hT0, hTe, fun y hy => ⟨(hTc y hy).1, ?_⟩⟩
  have hS : ∀ᶠ u in Filter.cofinite, u ∉ S := S.finite_toSet.eventually_cofinite_notMem
  filter_upwards [(hTc y hy).2, hS] with u hu huS
  intro a ha
  obtain ⟨b, hb, hb'⟩ := h u huS
  have := ArtinGaloisProofs.e_tw.sat_unique hφ' ha hb'
  subst this
  exact hu a hb


theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr.Iso σ σ :=
  ⟨LinearEquiv.refl ℂ σ.V, fun g a => by simp⟩

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : LocalCorrespondence.Irr.Iso σ τ) : LocalCorrespondence.Irr.Iso τ σ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g a => ?_⟩
  apply e.injective
  have := he g (e.symm a)
  simp only [LinearEquiv.apply_symm_apply, MonoidHom.one_apply, Units.val_one, one_smul] at this ⊢
  rw [this]

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {σ τ ρ : LocalCorrespondence.Irr x n} (h : LocalCorrespondence.Irr.Iso σ τ) (h' : LocalCorrespondence.Irr.Iso τ ρ) :
    LocalCorrespondence.Irr.Iso σ ρ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun g a => ?_⟩
  have h1 := he g a
  have h2 := he' g (e a)
  simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1 h2 ⊢
  simp only [LinearEquiv.trans_apply]
  rw [h2, h1]

end ArtinGaloisProofs.FamilyCount
