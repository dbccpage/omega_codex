import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.TestFunctionFactorization
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

section A
variable {k : Fld} [NumberField k] [IsCMField k]

theorem hC : ConjStd := ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds

theorem c_comp (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x x' : RamanujanSelberg.Ad k) (h : x.2 (conjOf w) = x'.2 (conjOf w)) :
    (g.c x).2 w = (g.c x').2 w := by
  have h1 := (hC k g.c g.hc).2 (x - x') w
  have h2 : (x - x').2 (conjOf w) = 0 := by
    show x.2 (conjOf w) - x'.2 (conjOf w) = 0
    rw [h, sub_self]
  rw [h2, norm_zero, norm_eq_zero, map_sub] at h1
  have h3 : (g.c x).2 w - (g.c x').2 w = 0 := h1
  exact sub_eq_zero.1 h3

theorem cpt_bar_eq (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (y y' : RamanujanSelberg.G k N)
    (h : cpt (conjOf w) y = cpt (conjOf w) y') : cpt w (g.bar y) = cpt w (g.bar y') := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  have := congrArg (fun u : GL (Fin N) _ => u.val i j) h
  exact c_comp g w _ _ this

theorem ev_int {N : ℕ} (y : RamanujanSelberg.G k N) : ∀ᶠ w in Filter.cofinite, cpt w y ∈ RamanujanSelberg.KO w N := by
  have h1 : ∀ i j : Fin N, ∀ᶠ w in Filter.cofinite, (y.val i j).2 w ∈ w.adicCompletionIntegers k ∧
      ((y⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k := fun i j =>
    ((y.val i j).2.2).and (((y⁻¹).val i j).2.2)
  have h2 : ∀ᶠ w in Filter.cofinite, ∀ i j : Fin N, (y.val i j).2 w ∈ w.adicCompletionIntegers k ∧
      ((y⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 i j
  filter_upwards [h2] with w hw
  refine ArtinGaloisProofs.TestFunctionFactorization.mem_integralGL_of_norm_le_one w _ (fun i j => ?_) (fun i j => ?_)
  · exact Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ k w).1 (hw i j).1)
  · rw [← map_inv]
    exact Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ k w).1 (hw i j).2)

theorem conj_inert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) :
    conjOf (g.Qi v h).w = (g.Qi v h).w := by
  rw [(g.hi v h).1]; exact not_not.1 h

def sg (w : RamanujanSelberg.Pl k) (t : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w t)

theorem singleAdele_snd_self₂ (w : RamanujanSelberg.Pl k) (t : w.adicCompletion k) : (sg w t).2 w = t :=
  RestrictedProduct.single_eq_same _ _ _

theorem singleAdele_apply_of_ne₂ {w0 w : RamanujanSelberg.Pl k} (hw : w ≠ w0) (t : w0.adicCompletion k) : (sg w0 t).2 w = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ hw

theorem c_inert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (x : RamanujanSelberg.Ad k) :
    (g.c x).2 (g.Qi v h).w = (g.Qi v h).σ (x.2 (g.Qi v h).w) := by
  set Q := g.Qi v h
  have hw : conjOf Q.w = Q.w := conj_inert g v h
  let φ0 : Q.w.adicCompletion k → Q.w.adicCompletion k := fun t => (g.c (sg Q.w t)).2 Q.w
  have key : ∀ x : RamanujanSelberg.Ad k, (g.c x).2 Q.w = φ0 (x.2 Q.w) := fun x =>
    c_comp g Q.w x _ (by rw [hw, singleAdele_snd_self₂])
  have hadd : ∀ t s, φ0 (t + s) = φ0 t + φ0 s := fun t s => by
    have e : (sg Q.w t + sg Q.w s).2 Q.w = t + s := by
      show (sg Q.w t).2 Q.w + (sg Q.w s).2 Q.w = t + s
      rw [singleAdele_snd_self₂, singleAdele_snd_self₂]
    rw [← e, ← key, map_add]; rfl
  let φ : Q.w.adicCompletion k →+ Q.w.adicCompletion k :=
    { toFun := φ0, map_zero' := by
        have e : ((0 : RamanujanSelberg.Ad k)).2 Q.w = 0 := rfl
        rw [← e, ← key, map_zero]
      map_add' := hadd }
  have hnorm : ∀ t, ‖φ t‖ = ‖t‖ := fun t => by
    have := (hC k g.c g.hc).2 (sg Q.w t) Q.w
    rw [hw, singleAdele_snd_self₂] at this
    exact this
  have hcont : Continuous φ0 := (AddMonoidHomClass.isometry_of_norm φ hnorm).continuous
  have heq : φ0 = Q.σ := by
    refine (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 k) (K := k) (v := Q.w)).equalizer hcont Q.cont ?_
    funext a
    show φ0 (algebraMap k _ a) = Q.σ (algebraMap k _ a)
    have h1 : φ0 (algebraMap k _ a) = (g.c (algebraMap k (RamanujanSelberg.Ad k) a)).2 Q.w := (key (algebraMap k (RamanujanSelberg.Ad k) a)).symm
    have h2 := Q.ext a
    rw [g.hG a] at h2
    rw [h1, g.hc.2 a]
    exact h2.symm
  rw [key x, heq]

end A
end ArtinGaloisProofs.InertIntegrandFactorisation
