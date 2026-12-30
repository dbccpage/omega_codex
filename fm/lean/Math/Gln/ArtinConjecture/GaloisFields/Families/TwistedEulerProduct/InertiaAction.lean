import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.CyclicCharacters
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsOfDeepUnits
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomials₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

theorem matrix_fin_one_pow_apply₃ (M : Matrix (Fin 1) (Fin 1) ℂ) (f : ℕ) : (M ^ f) 0 0 = (M 0 0) ^ f := by
  induction f with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem rho_pow_one {x : LocalCorrespondence.LF} {n f : ℕ} {V : LocalCorrespondence.WD x n} {U : Fin n → LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.IsSum U 0 V)
    (u : x.W) (hu : ∀ i, ((U i).ρ u 0 0) ^ f = 1) : V.ρ u ^ f = 1 := by
  rw [← map_pow]
  refine (ArtinGaloisProofs.F8f_lev.sum_iff h (u ^ f)).2 fun i => ?_
  rw [map_pow, matrix_fin_one_pow_apply₃, hu i]

theorem parameter_inertia_pow_eq_one {K K' : Fld} [NumberField K] [NumberField K'] {f : ℕ} (hc : ArtinGalois.Data.CycExt f K K') {n : ℕ}
    (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ)
    (h : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin n → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
      ∀ j, ∃ η : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K', ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 →
        RegularReciprocity.St.IsWeilGroupImage i u s → (U j).ρ u 0 0 = galoisCharacterValue η.1 s) :
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∀ u, LocalCorrespondence.LF.deg u = 0 → V.ρ u ^ f = 1 := by
  intro ar ε r hL V hV u hu
  obtain ⟨U, hS, hU⟩ := h ar ε r hL V hV
  refine rho_pow_one hS u fun j => ?_
  obtain ⟨η, hη⟩ := hU j
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  obtain ⟨s, hs, hsK⟩ := ArtinGaloisProofs.e_loc3.img_ex hi u
  rw [hη i u s hi hu hs, galoisCharacterValue, dif_pos hsK, ← Units.val_pow_eq_pow_val, character_pow_degree_eq_one hc η ⟨s, hsK⟩, Units.val_one]

end ArtinGaloisProofs.TwistedEulerPolynomials₂
