import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslationKernelConjugation
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ThetaSpectralExpansion

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k]

theorem iw_snd_apply_self (u : RamanujanSelberg.Pl k) (z : u.adicCompletion k) : (adeleSingleAtPlace u z).2 u = z := by
  show RestrictedProduct.single _ u z u = z
  exact RestrictedProduct.single_eq_same _ _ _

theorem iw_fst_eq_zero (u : RamanujanSelberg.Pl k) (z : u.adicCompletion k) : (adeleSingleAtPlace u z).1 = 0 := rfl

theorem mul_placeInclusion₂ (X : RamanujanSelberg.Ad k) (u : RamanujanSelberg.Pl k) (z : u.adicCompletion k) : X * adeleSingleAtPlace u z = adeleSingleAtPlace u (X.2 u * z) := by
  refine Prod.ext ?_ ?_
  · show X.1 * 0 = 0
    exact mul_zero _
  · refine RestrictedProduct.ext _ _ fun v => ?_
    show X.2 v * (adeleSingleAtPlace u z).2 v = (adeleSingleAtPlace u (X.2 u * z)).2 v
    by_cases h : v = u
    · subst h; rw [iw_snd_apply_self, iw_snd_apply_self]
    · rw [iw_snd_apply_of_ne u v _ h, iw_snd_apply_of_ne u v _ h, mul_zero]

theorem placeInclusion_add (u : RamanujanSelberg.Pl k) (a b : u.adicCompletion k) : adeleSingleAtPlace u (a + b) = adeleSingleAtPlace u a + adeleSingleAtPlace u b := by
  refine Prod.ext ?_ ?_
  · show (0 : InfiniteAdeleRing k) = 0 + 0
    simp
  · refine RestrictedProduct.ext _ _ fun v => ?_
    show (adeleSingleAtPlace u (a + b)).2 v = (adeleSingleAtPlace u a).2 v + (adeleSingleAtPlace u b).2 v
    by_cases h : v = u
    · subst h; rw [iw_snd_apply_self, iw_snd_apply_self, iw_snd_apply_self]
    · rw [iw_snd_apply_of_ne u v _ h, iw_snd_apply_of_ne u v _ h, iw_snd_apply_of_ne u v _ h, add_zero]

theorem placeInclusion_mul (u : RamanujanSelberg.Pl k) (a b : u.adicCompletion k) : adeleSingleAtPlace u (a * b) = adeleSingleAtPlace u a * adeleSingleAtPlace u b := by
  rw [mul_placeInclusion₂, iw_snd_apply_self]

theorem field_idem {K : Type} [NormedField K] (a : K) (h : a * a = a) (h1 : ‖a‖ = 1) : a = 1 := by
  have h0 : a ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have := mul_left_cancel₀ h0 (h.trans (mul_one a).symm)
  exact this

variable (g : GlobalChoices k)

theorem cc (x : RamanujanSelberg.Ad k) : g.c (g.c x) = x := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1 x
theorem cn (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖ := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).2 x w

theorem conj_placeInclusion_one (w : RamanujanSelberg.Pl k) : g.c (adeleSingleAtPlace (conjOf w) 1) = adeleSingleAtPlace w 1 := by
  have hcc := ArtinGaloisProofs.g1true.conjOf_conjOf w
  set e := g.c (adeleSingleAtPlace (conjOf w) 1) with he
  set f : RamanujanSelberg.Ad k := adeleSingleAtPlace w 1 with hf
  have hidem : ∀ (u : RamanujanSelberg.Pl k), adeleSingleAtPlace u (1 : u.adicCompletion k) * adeleSingleAtPlace u 1 = adeleSingleAtPlace u 1 := fun u => by
    rw [← placeInclusion_mul, mul_one]
  have he2 : e.2 w = 1 := by
    refine field_idem _ ?_ ?_
    · have : e * e = e := by rw [he, ← map_mul, hidem]
      exact congrArg (fun X : RamanujanSelberg.Ad k => X.2 w) this
    · rw [he, cn, iw_snd_apply_self, norm_one]
  have hfe : e * f = f := by rw [hf, mul_placeInclusion₂, he2, mul_one]
  have hcf : g.c f * adeleSingleAtPlace (conjOf w) 1 = g.c f := by
    have := congrArg g.c hfe
    rw [map_mul, he, cc] at this
    rw [mul_comm]; exact this
  have hcf2 : (g.c f).2 (conjOf w) = 1 := by
    refine field_idem _ ?_ ?_
    · have : g.c f * g.c f = g.c f := by rw [← map_mul, hf, hidem]
      exact congrArg (fun X : RamanujanSelberg.Ad k => X.2 (conjOf w)) this
    · rw [cn, hcc, hf, iw_snd_apply_self, norm_one]
  have : g.c f = adeleSingleAtPlace (conjOf w) 1 := by rw [← hcf, mul_placeInclusion₂, hcf2, mul_one]
  rw [he, ← this, cc]

theorem conj_placeInclusion (w : RamanujanSelberg.Pl k) (z : (conjOf w).adicCompletion k) :
    g.c (adeleSingleAtPlace (conjOf w) z) = adeleSingleAtPlace w ((g.c (adeleSingleAtPlace (conjOf w) z)).2 w) := by
  have h1 : adeleSingleAtPlace (conjOf w) z = adeleSingleAtPlace (conjOf w) z * adeleSingleAtPlace (conjOf w) 1 := by rw [mul_placeInclusion₂, iw_snd_apply_self, mul_one]
  conv_lhs => rw [h1, map_mul, conj_placeInclusion_one, mul_placeInclusion₂, mul_one]

theorem c_iw' (u u' : RamanujanSelberg.Pl k) (hu : conjOf u' = u) (z : u.adicCompletion k) :
    g.c (adeleSingleAtPlace u z) = adeleSingleAtPlace u' ((g.c (adeleSingleAtPlace u z)).2 u') := by
  subst hu; exact conj_placeInclusion g u' z

end ArtinGaloisProofs.TranslationKernelConjugation
