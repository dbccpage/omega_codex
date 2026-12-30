import Mathlib
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeInfinitesimalCharacter
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
variable {F : Type} [Field F] [NumberField F]

theorem jconj (w : InfinitePlace F) (E : w.Completion ≃+* ℂ) (g : GL (Fin 1) ℂ) :
    RamanujanSelberg.infinitePlaceEmbedding w (E.trans starRingAut) g = RamanujanSelberg.infinitePlaceEmbedding w E (GeneralLinearGroup.map (starRingEnd ℂ) g) := by
  apply Units.ext
  ext a b
  fin_cases a; fin_cases b
  simp [RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb]
  show ((Pi.single w (E.symm (starRingAut.symm _)), 0) : _) - (Pi.single w (E.symm (starRingAut.symm 1)), 0) =
    (Pi.single w (E.symm _), 0) - (Pi.single w (E.symm 1), 0)
  rw [map_one]
  rfl

theorem map_conj_oneParameter_one (t : ℝ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (gam (Matrix.single 0 0 1) t) = gam (Matrix.single 0 0 1) t := by
  apply Units.ext
  ext a b; fin_cases a; fin_cases b
  rw [GeneralLinearGroup.map_apply, exp_one]
  simp [← Complex.exp_conj]

theorem map_conj_oneParameter_I (t : ℝ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (gam (Matrix.single 0 0 Complex.I) t) =
      gam (Matrix.single 0 0 Complex.I) (-t) := by
  apply Units.ext
  ext a b; fin_cases a; fin_cases b
  rw [GeneralLinearGroup.map_apply, exp_one, exp_one]
  simp [← Complex.exp_conj]

variable (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (w : InfinitePlace F) (E : w.Completion ≃+* ℂ)

theorem fX_conj_single_one : fX c (RamanujanSelberg.infinitePlaceEmbedding w (E.trans starRingAut)) (Matrix.single 0 0 1) = fX c (RamanujanSelberg.infinitePlaceEmbedding w E) (Matrix.single 0 0 1) :=
  funext fun t => by simp only [fX]; rw [jconj, map_conj_oneParameter_one]

theorem fX_conj_single_I : fX c (RamanujanSelberg.infinitePlaceEmbedding w (E.trans starRingAut)) (Matrix.single 0 0 Complex.I) =
    fun t => fX c (RamanujanSelberg.infinitePlaceEmbedding w E) (Matrix.single 0 0 Complex.I) (-t) :=
  funext fun t => by simp only [fX]; rw [jconj, map_conj_oneParameter_I]

theorem place_exps {φ : RamanujanSelberg.G F 1 → ℂ} (hφc : ∀ g, φ g = φ 1 * c (GeneralLinearGroup.det g)) (hc1 : ∀ z, ‖c z‖ = 1)
    (h1 : φ 1 ≠ 0) {l l' : ℂ} (hl : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w E) φ {l})
    (hl' : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w (E.trans starRingAut)) φ {l'}) :
    (l + l').re = 0 ∧ (∀ t : ℝ, fX c (RamanujanSelberg.infinitePlaceEmbedding w E) (Matrix.single 0 0 1) t = Complex.exp ((l + l') * t)) ∧
      ∀ t : ℝ, fX c (RamanujanSelberg.infinitePlaceEmbedding w E) (Matrix.single 0 0 Complex.I) t = Complex.exp (Complex.I * (l - l') * t) := by
  obtain ⟨l0, e0, hd⟩ := inf_one hφc h1 _ hl
  obtain ⟨l1, e1, hd'⟩ := inf_one hφc h1 _ hl'
  rw [Multiset.singleton_inj] at e0 e1
  subst e0 e1
  rw [fX_conj_single_one, fX_conj_single_I, deriv_comp_neg, neg_zero] at hd'
  set j := RamanujanSelberg.infinitePlaceEmbedding w E
  set d1 := deriv (fX c j (Matrix.single 0 0 1)) 0
  set dI := deriv (fX c j (Matrix.single 0 0 Complex.I)) 0
  have a1 : d1 = l + l' := by linear_combination hd + hd'
  have aI : dI = Complex.I * (l - l') := by linear_combination Complex.I * hd - Complex.I * hd' + dI * Complex.I_sq
  have hs := hl.2.1
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [← a1]
    exact re_zero (fX_add_eq_mul c j _) (fX_zero_eq_one c j _) (differentiableAt_fX_zero hφc j hs h1 _) (norm_fX_eq_one c j _ hc1)
  · rw [← a1]
    exact one_param (fX_add_eq_mul c j _) (fX_zero_eq_one c j _) (differentiableAt_fX_zero hφc j hs h1 _) t
  · rw [← aI]
    exact one_param (fX_add_eq_mul c j _) (fX_zero_eq_one c j _) (differentiableAt_fX_zero hφc j hs h1 _) t

end ArtinGaloisProofs.F8B_hecke
