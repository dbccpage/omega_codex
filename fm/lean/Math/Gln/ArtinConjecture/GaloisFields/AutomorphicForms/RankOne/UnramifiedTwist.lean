import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.CharacterTwist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_r1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)

variable {F : Type} [Field F] [NumberField F]

def twF (φ : Fam F) (cfin : ∀ v : RamanujanSelberg.Pl F, WD (lf v) 1) (cre : ∀ w : InfinitePlace F, w.IsReal → RealParameter₄)
    (cco : ∀ w : InfinitePlace F, w.IsComplex → ComplexParameter₅)
    (cdr : ∀ w hw, ((cre w hw).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1) (cdc : ∀ w hw, (cco w hw).card = 1)
    (cunr : ∀ᶠ v in cofinite, (cfin v).Unr) : Fam F where
  n := φ.n
  fin v := tw1 (φ.fin v) (cfin v)
  re w hw := tensorReal (φ.re w hw) (cre w hw)
  co w hw := tensorComplex (φ.co w hw) (cco w hw)
  dimR w hw := by
    obtain ⟨b, t, e⟩ := single_of_dim _ (cdr w hw)
    rw [e, dim_real_tensor_character]; exact φ.dimR w hw
  dimC w hw := by rw [card_tensor_complex_eq_mul, cdc, mul_one, φ.dimC]
  unr := (φ.unr.and cunr).mono fun _ h => character_twist_unramified h.1 h.2

theorem unr_tw (hM : Main) (hNP : NearPar) (hk : HeckeCharacterRankOneForm) (f g χ : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (hf : Sph f.φ)
    (hg : Sph g.φ) (hn : χ.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) (hu : Unr v f.φ) :
    Unr v g.φ ↔ Unr v χ.φ := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ofForm_ex hM hL f hf
  obtain ⟨c, hc⟩ := ofForm_ex hM hL χ (sph_one hk χ hn)
  have hcU := (hNP a ε r hL F χ c hc).2.2.1 v
  have hφU := (hNP a ε r hL F f φ hφ).2.2.1 v
  have hφn : 0 < φ.n := by obtain ⟨h, -⟩ := hφ; rw [← h]; exact f.pos
  have hcn : χ.n = c.n := by obtain ⟨h, -⟩ := hc; exact h
  obtain ⟨cn, cfin, cre, cco, cdr, cdc, cunr⟩ := c
  change χ.n = cn at hcn
  rw [hn] at hcn
  subst hcn
  have hten : IsTensorFamily₃ φ ⟨1, cfin, cre, cco, cdr, cdc, cunr⟩ (twF φ cfin cre cco cdr cdc cunr) :=
    ⟨fun v => isTensor_character_twist _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  have hgη := (hM.compTw a ε r hL F f g φ _ hφ hg).2 χ _ hn hc hten hae
  rw [← (hNP a ε r hL F g _ hgη).2.2.1 v, ← hcU]
  exact character_twist_unramified_iff (cfin v) (hφU.2 hu) hφn

end ArtinGaloisProofs.e_r1
