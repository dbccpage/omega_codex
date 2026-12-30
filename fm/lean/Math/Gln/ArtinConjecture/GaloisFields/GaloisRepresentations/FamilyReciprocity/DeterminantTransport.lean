import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.GaloisGroupIdentification
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly

section tr
variable {p : ℕ} [Fact p.Prime] {S S' : Setting p} (hs : Same S S') {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam S k m}
  {Y : Family S'} (φ : Y.𝕋 ≃+* X.T)

def tr (ρ : Det S'.GK (ZMod p) Y.𝕋) : Det S.GK (ZMod p) X.T := (ρ.map φ.toRingHom).comp hs.eG.toMonoidHom
def transportDetInverse (ρ : Det S.GK (ZMod p) X.T) : Det S'.GK (ZMod p) Y.𝕋 := (ρ.map φ.symm.toRingHom).comp hs.eG.symm.toMonoidHom

theorem tr_poly (ρ : Det S'.GK (ZMod p) Y.𝕋) (g : S.GK) :
    (tr hs φ ρ).poly g = (ρ.poly (hs.eG g)).map (φ : Y.𝕋 →+* X.T) := rfl
theorem poly_trb_eq_map (ρ : Det S.GK (ZMod p) X.T) (g : S'.GK) :
    (transportDetInverse hs φ ρ).poly g = (ρ.poly (hs.eG.symm g)).map (φ.symm : X.T →+* Y.𝕋) := rfl

theorem tr_trb_eq_self (ρ : Det S.GK (ZMod p) X.T) : tr hs φ (transportDetInverse hs φ ρ) = ρ := by
  ext1; funext g
  rw [tr_poly, poly_trb_eq_map, Polynomial.map_map, MulEquiv.symm_apply_apply]
  convert Polynomial.map_id using 2
  ext x; simp

variable (hH : ∀ w, S.Good w → w.IsDeep S.K → w ∉ S.R → (Y.H w).map (φ : Y.𝕋 →+* X.T) = X.H w)
include hH

theorem isRho_tr {ρ : Det S'.GK (ZMod p) Y.𝕋} (h : ArtinSoluble.R.IsRho Y ρ) : ArtinGalois.ReciprocityTheoremAssembly.IsRho X (tr hs φ ρ) where
  cont n := by
    have := isCont_map φ ((h.cont n).comp hs.continuous_galoisGroupEquiv)
    simpa [tr_poly, Polynomial.coeff_map] using this
  lev g x hx := by
    rw [tr_poly, tr_poly, map_mul, h.level]
    rw [← hs.levelKer_eq]; exact hx
  pol g g' hg := by
    rw [tr_poly, tr_poly]
    congr 1
    have hk : S'.c⁻¹ * S.c ∈ S'.K := hs.symm.c
    let k : S'.GK := ⟨_, hk⟩
    have e1 : hs.eG g' = S'.cK (k * hs.eG g * k⁻¹) := by
      apply Subtype.ext
      simp only [Setting.coe_conj_complexConjugation, Subgroup.coe_mul, Subgroup.coe_inv, Same.coe_galoisGroupEquiv, k, hg]
      group
    rw [e1, h.polarised, show (k * hs.eG g * k⁻¹)⁻¹ = k * (hs.eG g)⁻¹ * k⁻¹ by group, Det.poly_conj, map_inv]
  deep w hg hd hR g hf := by
    rw [← hH w hg hd hR, tr_poly]
    congr 1
    have h2 : Place.IsFrob (↑S'.K) w (g : 𝔾 p) := by rw [← hs.K]; exact hf
    exact h.frob w (by rw [← hs.R]; exact hR) ((hs.good_iff w).1 hg) (by rw [← hs.K]; exact hd) _ h2

theorem isRho_trb_of_isRho {ρ : Det S.GK (ZMod p) X.T} (h : ArtinGalois.ReciprocityTheoremAssembly.IsRho X ρ) : ArtinSoluble.R.IsRho Y (transportDetInverse hs φ ρ) where
  cont n := by
    have hc : Continuous fun g : S'.GK => hs.eG.symm g := Continuous.subtype_mk continuous_subtype_val _
    have := isCont_map φ.symm ((h.cont n).comp hc)
    simpa [poly_trb_eq_map, Polynomial.coeff_map] using this
  level g x hx := by
    rw [poly_trb_eq_map, poly_trb_eq_map, map_mul, h.lev]
    rw [hs.levelKer_eq]; exact hx
  polarised g := by
    rw [poly_trb_eq_map, poly_trb_eq_map]
    congr 1
    have hk : S.c⁻¹ * S'.c ∈ S.K := hs.c
    let k : S.GK := ⟨_, hk⟩
    have hcoe : ((hs.eG.symm (S'.cK g) : S.GK) : 𝔾 p) = S.c * ((k * hs.eG.symm g * k⁻¹ : S.GK) : 𝔾 p) * S.c⁻¹ := by
      show (S'.c * (g : 𝔾 p) * S'.c⁻¹ : 𝔾 p) = S.c * ((S.c⁻¹ * S'.c) * (g : 𝔾 p) * (S.c⁻¹ * S'.c)⁻¹) * S.c⁻¹
      group
    rw [h.pol (k * hs.eG.symm g * k⁻¹) _ hcoe,
      show (k * hs.eG.symm g * k⁻¹)⁻¹ = k * (hs.eG.symm g)⁻¹ * k⁻¹ by group, Det.poly_conj, map_inv]
  frob w hR hg hd f hf := by
    have h2 : Place.IsFrob (↑S.K) w (f : 𝔾 p) := by rw [hs.K]; exact hf
    rw [poly_trb_eq_map, h.deep w ((hs.good_iff w).2 hg) (by rw [hs.K]; exact hd) (by rw [hs.R]; exact hR) _ h2, ← hH w ((hs.good_iff w).2 hg) (by rw [hs.K]; exact hd) (by rw [hs.R]; exact hR),
      Polynomial.map_map]
    convert Polynomial.map_id using 2
    ext x; simp

theorem uniq_tr {ρ : Det S'.GK (ZMod p) Y.𝕋} (hu : ∀ ρ', ArtinSoluble.R.IsRho Y ρ' → ρ' = ρ) (ρ' : Det S.GK (ZMod p) X.T)
    (h : ArtinGalois.ReciprocityTheoremAssembly.IsRho X ρ') : ρ' = tr hs φ ρ := by
  rw [← tr_trb_eq_self hs φ ρ', hu _ (isRho_trb_of_isRho hs φ hH h)]

end tr
end ArtinGaloisProofs.ReciprocityGaloisIdentification
