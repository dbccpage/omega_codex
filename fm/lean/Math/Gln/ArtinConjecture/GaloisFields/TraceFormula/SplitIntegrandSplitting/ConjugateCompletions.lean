import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem cc (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : g.c (g.c x) = x := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1 x

theorem cnorm (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖ :=
  (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).2 x w

theorem conjOf_conjOf₂ (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := ArtinGaloisProofs.g1true.conjOf_conjOf w

theorem c_loc (g : GlobalChoices k) {x x' : RamanujanSelberg.Ad k} {w : RamanujanSelberg.Pl k} (h : x.2 (conjOf w) = x'.2 (conjOf w)) :
    (g.c x).2 w = (g.c x').2 w := by
  have h1 : ‖(g.c (x - x')).2 w‖ = 0 := by
    rw [cnorm]
    have : (x - x').2 (conjOf w) = x.2 (conjOf w) - x'.2 (conjOf w) := rfl
    rw [this, h, sub_self, norm_zero]
  rw [map_sub] at h1
  have h2 := norm_eq_zero.1 h1
  have : (g.c x - g.c x').2 w = (g.c x).2 w - (g.c x').2 w := rfl
  rw [this] at h2
  exact sub_eq_zero.1 h2

theorem c_inf (g : GlobalChoices k) {x x' : RamanujanSelberg.Ad k} (h : x.1 = x'.1) : (g.c x).1 = (g.c x').1 := by
  have hz : x - x' = ArtinGaloisProofs.a12_conj.eF * (x - x') := by
    refine Prod.ext ?_ ?_
    · show x.1 - x'.1 = 0 * (x.1 - x'.1)
      rw [h, sub_self, mul_zero]
    · show x.2 - x'.2 = 1 * (x.2 - x'.2)
      rw [one_mul]
  have h2 : (g.c (x - x')).1 = 0 := by
    rw [hz, map_mul]
    show (g.c ArtinGaloisProofs.a12_conj.eF).1 * (g.c (x - x')).1 = 0
    rw [ArtinGaloisProofs.a12_conj.map_finiteIdempotent_fst g.c g.hc, zero_mul]
  rw [map_sub] at h2
  exact sub_eq_zero.1 h2

theorem singleAdele_fst₂ (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y).1 = 0 := rfl
theorem singleAdele_snd_same (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y).2 w = y :=
  RestrictedProduct.single_eq_same _ _ _
theorem singleAdele_snd_of_ne₂ {w w' : RamanujanSelberg.Pl k} (y : w.adicCompletion k) (h : w' ≠ w) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y).2 w' = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h

theorem conj_singleAdele_fst (g : GlobalChoices k) (u : RamanujanSelberg.Pl k) (y : u.adicCompletion k) : (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ u y)).1 = 0 := by
  rw [c_inf g (x' := 0) (singleAdele_fst₂ u y), map_zero]; rfl

theorem conj_singleAdele_snd_of_ne (g : GlobalChoices k) (u : RamanujanSelberg.Pl k) (y : u.adicCompletion k) {w' : RamanujanSelberg.Pl k} (h : w' ≠ conjOf u) :
    (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ u y)).2 w' = 0 := by
  have h' : conjOf w' ≠ u := fun e => h (by rw [← e, conjOf_conjOf₂])
  rw [c_loc g (x' := 0) (by rw [singleAdele_snd_of_ne₂ y h']; rfl), map_zero]; rfl

theorem c_apply (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (g.c x).2 w = cw g w (x.2 (conjOf w)) :=
  c_loc g (x' := ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) (x.2 (conjOf w))) (by rw [singleAdele_snd_same])

theorem conj_single_conjugatePlace (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) :
    g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y) = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (cw g w y) := by
  refine Prod.ext (conj_singleAdele_fst g _ y) ?_
  apply RestrictedProduct.ext
  intro w'
  by_cases hw : w' = w
  · subst hw
    show (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w') y)).2 w' = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w' (cw g w' y)).2 w'
    rw [singleAdele_snd_same]; rfl
  · show (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y)).2 w' = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (cw g w y)).2 w'
    rw [singleAdele_snd_of_ne₂ _ hw, conj_singleAdele_snd_of_ne g _ y (by rwa [conjOf_conjOf₂])]

theorem psi_c (g : GlobalChoices k) (z : RamanujanSelberg.Ad k) : g.ψ (g.c z) = (g.ψ z)⁻¹ := by
  have h1 : g.ψ (z + g.c z) = 1 := g.hψ.2 _ (by rw [map_add, cc, add_comm])
  rw [AddChar.map_add_eq_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem completionConj_snd_conjOf (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : cw g w (x.2 (conjOf w)) = (g.c x).2 w := (c_apply g x w).symm

theorem norm_cw_eq_norm (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : ‖cw g w y‖ = ‖y‖ := by
  show ‖(g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y)).2 w‖ = ‖y‖
  rw [cnorm, singleAdele_snd_same]

def eR (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : (conjOf w).adicCompletion k ≃+* w.adicCompletion k where
  toFun := cw g w
  invFun := fun y => (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y)).2 (conjOf w)
  left_inv := fun y => by
    show (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (cw g w y))).2 (conjOf w) = y
    rw [← conj_single_conjugatePlace, cc, singleAdele_snd_same]
  right_inv := fun y => by
    show cw g w ((g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y)).2 (conjOf w)) = y
    rw [completionConj_snd_conjOf, cc, singleAdele_snd_same]
  map_mul' := fun y z => by
    have : y * z = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y * ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) z).2 (conjOf w) := by
      show y * z = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y).2 (conjOf w) * (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) z).2 (conjOf w)
      rw [singleAdele_snd_same, singleAdele_snd_same]
    show cw g w (y * z) = cw g w y * cw g w z
    rw [this, completionConj_snd_conjOf, map_mul]
    show (g.c _).2 w * (g.c _).2 w = _
    rfl
  map_add' := fun y z => by
    have : y + z = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) z).2 (conjOf w) := by
      show y + z = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) y).2 (conjOf w) + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) z).2 (conjOf w)
      rw [singleAdele_snd_same, singleAdele_snd_same]
    show cw g w (y + z) = cw g w y + cw g w z
    rw [this, completionConj_snd_conjOf, map_add]
    rfl

theorem completionConjEquiv_apply (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : eR g w y = cw g w y := rfl

theorem norm_eR_eq_norm (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : ‖eR g w y‖ = ‖y‖ := norm_cw_eq_norm g w y

theorem continuous_completionConjEquiv (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : Continuous (eR g w) :=
  AddMonoidHomClass.continuous_of_bound (eR g w) 1 (fun y => by rw [norm_eR_eq_norm, one_mul])

theorem continuous_completionConjEquiv_symm (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : Continuous (eR g w).symm :=
  AddMonoidHomClass.continuous_of_bound (eR g w).symm 1 (fun y => by
    rw [one_mul, ← norm_eR_eq_norm g w ((eR g w).symm y), RingEquiv.apply_symm_apply])

theorem completionConjEquiv_algebraMap (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (a : k) :
    eR g w (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  have h1 : (algebraMap k (RamanujanSelberg.Ad k) a).2 (conjOf w) = algebraMap k _ a := rfl
  rw [completionConjEquiv_apply, ← h1, completionConj_snd_conjOf, g.hc.2]
  rfl

end
end ArtinGaloisProofs.SplitIntegrandFactorisation
