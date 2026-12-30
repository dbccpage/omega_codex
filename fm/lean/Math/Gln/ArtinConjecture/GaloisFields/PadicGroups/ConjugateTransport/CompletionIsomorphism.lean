import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.ActionOnPlaces
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ConjugateCompletionIso
open ArtinGaloisProofs.LatticePermutationAction

section gen
variable {K : Type} [Field K] [NumberField K]

def cst {a b : HeightOneSpectrum (𝓞 K)} (h : a = b) : a.adicCompletion K ≃+* b.adicCompletion K := by
  subst h; exact RingEquiv.refl _

theorem cst_cont {a b : HeightOneSpectrum (𝓞 K)} (h : a = b) : Continuous (cst h) := by
  subst h; exact continuous_id

theorem cst_alg {a b : HeightOneSpectrum (𝓞 K)} (h : a = b) (x : K) :
    cst h (algebraMap K _ x) = algebraMap K _ x := by
  subst h; rfl

theorem cst_symm {a b : HeightOneSpectrum (𝓞 K)} (h : a = b) (x : b.adicCompletion K) :
    (cst h).symm x = cst h.symm x := by
  subst h; rfl

theorem plc_plc_of_involutive (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) :
    pullbackPlace g (pullbackPlace g w) = w := by
  apply HeightOneSpectrum.ext
  ext x
  have hx : RingOfIntegers.mapRingEquiv g (RingOfIntegers.mapRingEquiv g x) = x :=
    RingOfIntegers.ext (by simp [hg])
  simp only [pullbackPlace, HeightOneSpectrum.comap_asIdeal, Ideal.mem_comap]
  change RingOfIntegers.mapRingEquiv g (RingOfIntegers.mapRingEquiv g x) ∈ w.asIdeal ↔ _
  rw [hx]

theorem ext_cont {a b : HeightOneSpectrum (𝓞 K)} (f₁ f₂ : a.adicCompletion K →+* b.adicCompletion K)
    (h1 : Continuous f₁) (h2 : Continuous f₂) (h : ∀ x : K, f₁ (algebraMap K _ x) = f₂ (algebraMap K _ x)) :
    f₁ = f₂ := by
  have := (HeightOneSpectrum.denseRange_algebraMap (K := K) (v := a)).equalizer h1 h2 (funext h)
  exact RingHom.ext (congrFun this)

def gInv (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) :
    w.adicCompletion K →+* (pullbackPlace g w).adicCompletion K :=
  (gHat g (pullbackPlace g w)).comp (cst (plc_plc_of_involutive g hg w).symm).toRingHom

theorem gInv_cont (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) : Continuous (gInv g hg w) :=
  (gHat_cont g (pullbackPlace g w)).comp (cst_cont _)

theorem gInv_alg (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    gInv g hg w (algebraMap K _ x) = algebraMap K _ (g x) := by
  simp only [gInv, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [cst_alg, gHat_alg]

def gE (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) :
    (pullbackPlace g w).adicCompletion K ≃+* w.adicCompletion K where
  toFun := gHat g w
  invFun := gInv g hg w
  left_inv x := by
    have := ext_cont ((gInv g hg w).comp (gHat g w)) (RingHom.id _) ((gInv_cont g hg w).comp (gHat_cont g w))
      continuous_id (fun a => by simp [gHat_alg, gInv_alg, hg])
    exact congrArg (fun f : _ →+* _ => f x) this
  right_inv x := by
    have := ext_cont ((gHat g w).comp (gInv g hg w)) (RingHom.id _) ((gHat_cont g w).comp (gInv_cont g hg w))
      continuous_id (fun a => by simp [gHat_alg, gInv_alg, hg])
    exact congrArg (fun f : _ →+* _ => f x) this
  map_mul' := map_mul _
  map_add' := map_add _

theorem gE_cont (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) : Continuous (gE g hg w) :=
  gHat_cont g w
theorem gE_symm_cont (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) :
    Continuous (gE g hg w).symm :=
  gInv_cont g hg w
theorem gE_alg (g : K ≃+* K) (hg : ∀ x, g (g x) = x) (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    gE g hg w (algebraMap K _ x) = algebraMap K _ (g x) :=
  gHat_alg g w x
end gen

section cm
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

abbrev cc : k ≃+* k := (IsCMField.complexConj k).toRingEquiv
theorem cc_cc (x : k) : cc (cc x) = x := IsCMField.complexConj_apply_apply (K := k) x

theorem conjOf_eq_plc_cc (w : RamanujanSelberg.Pl k) : ArtinGalois.PW.conjOf w = pullbackPlace cc w := by
  rw [ArtinGaloisProofs.a12_conj.conjOf_cPl]
  apply HeightOneSpectrum.ext
  ext x
  simp only [AutomorphyLiftingStatement.conjPlace, pullbackPlace, HeightOneSpectrum.comap_asIdeal, Ideal.mem_comap]
  rfl

def E (w : RamanujanSelberg.Pl k) : (ArtinGalois.PW.conjOf w).adicCompletion k ≃+* w.adicCompletion k :=
  (cst (conjOf_eq_plc_cc w)).trans (gE cc cc_cc w)

theorem E_cont (w : RamanujanSelberg.Pl k) : Continuous (E w) := (gE_cont cc cc_cc w).comp (cst_cont _)
theorem E_symm_cont (w : RamanujanSelberg.Pl k) : Continuous (E w).symm := by
  have : ⇑(E w).symm = (cst (conjOf_eq_plc_cc w)).symm ∘ (gE cc cc_cc w).symm := rfl
  rw [this]
  refine Continuous.comp ?_ (gE_symm_cont cc cc_cc w)
  have h2 : ⇑(cst (conjOf_eq_plc_cc w)).symm = ⇑(cst (conjOf_eq_plc_cc w).symm) := funext (cst_symm _)
  rw [h2]; exact cst_cont _
theorem E_alg (w : RamanujanSelberg.Pl k) (x : k) : E w (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) := by
  simp only [E, RingEquiv.trans_apply, cst_alg]
  exact gE_alg cc cc_cc w x

theorem E_uniq (w : RamanujanSelberg.Pl k) (e : (ArtinGalois.PW.conjOf w).adicCompletion k ≃+* w.adicCompletion k) (he : Continuous e)
    (ha : ∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) (x) : e x = E w x := by
  have := ext_cont e.toRingHom (E w).toRingHom he (E_cont w) (fun a => by
    change e _ = E w _; rw [ha, E_alg])
  exact congrArg (fun f : _ →+* _ => f x) this
end cm
end ArtinGaloisProofs.ConjugateCompletionIso
