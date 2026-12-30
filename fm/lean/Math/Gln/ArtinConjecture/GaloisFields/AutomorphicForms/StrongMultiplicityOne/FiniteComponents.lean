import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOneSatake₂
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem wdIso_refl (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.Iso V V := ⟨1, by simp, fun w => by simp⟩

theorem wdIso_symm {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) : LocalCorrespondence.WD.Iso U V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have : X⁻¹.val * (U.N * X.val) * X⁻¹.val = X⁻¹.val * (X.val * V.N) * X⁻¹.val := by rw [hN]
    simpa [← mul_assoc, mul_assoc _ X.val X⁻¹.val, Units.mul_inv, Units.inv_mul] using this.symm
  · have : X⁻¹.val * (U.ρ w * X.val) * X⁻¹.val = X⁻¹.val * (X.val * V.ρ w) * X⁻¹.val := by rw [hρ w]
    simpa [← mul_assoc, mul_assoc _ X.val X⁻¹.val, Units.mul_inv, Units.inv_mul] using this.symm

theorem wdIso_trans {V U T : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) (h' : LocalCorrespondence.WD.Iso U T) : LocalCorrespondence.WD.Iso V T := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨Y, hN', hρ'⟩ := h'
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · simp only [Units.val_mul]
    rw [← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · simp only [Units.val_mul]
    rw [← mul_assoc, hρ', mul_assoc, hρ w, mul_assoc]

variable {K : Fld} [NumberField K]

def mkF (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.Form K := ⟨n, hn, φ, h⟩

theorem loc_iff (v : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (σ : LocalCorrespondence.Irr (lf v) n) :
    ArtinGalois.Aut.Loc v φ σ ↔ ArtinGalois.Aut.Sph φ ∧ RegularReciprocity.St.LocOf v φ σ := Iff.rfl

theorem loc_ex (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (v : RamanujanSelberg.Pl K) :
    ∃ σ, ArtinGalois.Aut.Loc v φ σ := by
  obtain ⟨σ, h⟩ := ((RegularReciprocity.LocalGlobal₂.locSan.2 K v).1 (mkF hn φ hc) hs).1
  exact ⟨σ, hs, h⟩

theorem loc_uniq (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (v : RamanujanSelberg.Pl K)
    (σ σ' : LocalCorrespondence.Irr (lf v) n) (h : ArtinGalois.Aut.Loc v φ σ) (h' : ArtinGalois.Aut.Loc v φ σ') : σ.Iso σ' :=
  ((RegularReciprocity.LocalGlobal₂.locSan.2 K v).1 (mkF hn φ hc) h.1).2 σ σ' h.2 h'.2

theorem exists_finiteParameter (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (r : LocalCorrespondence.Rec)
    (v : RamanujanSelberg.Pl K) : ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V := by
  obtain ⟨σ, h⟩ := loc_ex hn φ hc hs v
  exact ⟨r _ n σ, σ, h, wdIso_refl _⟩

theorem finiteParameter_unique (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (v : RamanujanSelberg.Pl K) (V V' : LocalCorrespondence.WD (lf v) n) (h : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V)
    (h' : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V') : LocalCorrespondence.WD.Iso V V' := by
  obtain ⟨σ, hσ, e⟩ := h
  obtain ⟨σ', hσ', e'⟩ := h'
  have hi := (hL.2.2.inj _ n σ σ').1 (loc_uniq hn φ hc v σ σ' hσ hσ')
  exact wdIso_trans (wdIso_trans (wdIso_symm e) hi) e'

end ArtinGaloisProofs.StrongMultiplicityOneSatake₂
