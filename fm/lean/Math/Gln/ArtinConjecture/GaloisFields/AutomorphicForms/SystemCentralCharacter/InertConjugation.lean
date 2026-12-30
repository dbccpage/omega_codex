import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.AdelicConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.FiniteStatement
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

def singleTerm₂ (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : FiniteAdeleRing (𝓞 k) k :=
  RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w y

theorem continuous_finiteAdeleSingle₂ (w : RamanujanSelberg.Pl k) : Continuous (singleTerm₂ (k := k) w) := by
  have hle : (cofinite : Filter (RamanujanSelberg.Pl k)) ≤ Filter.principal ({w}ᶜ) :=
    Filter.le_principal_iff.2 (Set.finite_singleton w).compl_mem_cofinite
  let sP : w.adicCompletion k → RestrictedProduct (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (Filter.principal ({w}ᶜ)) :=
    fun y => ⟨Pi.single w y, Filter.eventually_principal.2 fun v hv => by
      rw [Pi.single_eq_of_ne hv]; exact zero_mem _⟩
  have hc : Continuous sP := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.2 fun v => ?_
    by_cases hv : v = w
    · subst hv
      convert continuous_id using 1
      funext y
      exact Pi.single_eq_same (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v y
    · convert continuous_const (y := (0 : v.adicCompletion k)) using 1
      funext y
      exact Pi.single_eq_of_ne (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) hv y
  have e : singleTerm₂ (k := k) w = RestrictedProduct.inclusion _ _ hle ∘ sP := by
    funext y
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v = w
    · subst hv
      exact (RestrictedProduct.single_eq_same _ v y).trans
        (Pi.single_eq_same (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v y).symm
    · exact (RestrictedProduct.single_eq_of_ne _ y hv).trans
        (Pi.single_eq_of_ne (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) hv y).symm
  rw [e]
  exact (RestrictedProduct.continuous_inclusion hle).comp hc

theorem finiteAdeleSingle_self (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) : singleTerm₂ w a w = a := by
  unfold singleTerm₂; exact RestrictedProduct.single_eq_same _ w a

theorem finiteAdeleSingle_of_ne₂ (w v : RamanujanSelberg.Pl k) (h : v ≠ w) (a : w.adicCompletion k) : singleTerm₂ w a v = 0 := by
  unfold singleTerm₂; exact RestrictedProduct.single_eq_of_ne _ a h

theorem finiteAdeleSingle_mul (w : RamanujanSelberg.Pl k) (a b : w.adicCompletion k) : singleTerm₂ w (a * b) = singleTerm₂ w a * singleTerm₂ w b := by
  apply RestrictedProduct.ext
  intro v
  show singleTerm₂ w (a * b) v = singleTerm₂ w a v * singleTerm₂ w b v
  by_cases h : v = w
  · subst h; rw [finiteAdeleSingle_self, finiteAdeleSingle_self, finiteAdeleSingle_self]
  · rw [finiteAdeleSingle_of_ne₂ w v h, finiteAdeleSingle_of_ne₂ w v h, finiteAdeleSingle_of_ne₂ w v h, mul_zero]

theorem finiteAdeleSingle_add (w : RamanujanSelberg.Pl k) (a b : w.adicCompletion k) : singleTerm₂ w (a + b) = singleTerm₂ w a + singleTerm₂ w b := by
  apply RestrictedProduct.ext
  intro v
  show singleTerm₂ w (a + b) v = singleTerm₂ w a v + singleTerm₂ w b v
  by_cases h : v = w
  · subst h; rw [finiteAdeleSingle_self, finiteAdeleSingle_self, finiteAdeleSingle_self]
  · rw [finiteAdeleSingle_of_ne₂ w v h, finiteAdeleSingle_of_ne₂ w v h, finiteAdeleSingle_of_ne₂ w v h, add_zero]

theorem finiteAdeleSingle_zero (w : RamanujanSelberg.Pl k) : singleTerm₂ w (0 : w.adicCompletion k) = 0 := by
  apply RestrictedProduct.ext
  intro v
  show singleTerm₂ w 0 v = 0
  by_cases h : v = w
  · subst h; rw [finiteAdeleSingle_self]
  · rw [finiteAdeleSingle_of_ne₂ w v h]

theorem inertConjugationIsLocal_holds : InertConjugationIsLocal := by
  intro k _ _ g Q hcj x
  have hn := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).2
  have stepA : ∀ x : RamanujanSelberg.Ad k, (g.c x).2 Q.w = (g.c (mkA 0 (singleTerm₂ Q.w (x.2 Q.w)))).2 Q.w := by
    intro x
    have e : x = mkA x.1 0 + mkA 0 (x.2 - singleTerm₂ Q.w (x.2 Q.w)) + mkA 0 (singleTerm₂ Q.w (x.2 Q.w)) := by
      rw [adeleOfParts_add_adeleOfParts, adeleOfParts_add_adeleOfParts, add_zero, add_zero, ← adeleOfParts_eta x]
      congr 1
      abel
    conv_lhs => rw [e]
    rw [map_add, map_add]
    have h1 : (g.c (mkA x.1 0)).2 = 0 := fin_zero_of g _ rfl
    have h0 : (g.c (mkA 0 (x.2 - singleTerm₂ Q.w (x.2 Q.w)))).2 Q.w = 0 := by
      have h := hn (mkA 0 (x.2 - singleTerm₂ Q.w (x.2 Q.w))) Q.w
      rw [hcj] at h
      apply norm_eq_zero.mp
      rw [h]
      show ‖(x.2 - singleTerm₂ Q.w (x.2 Q.w)) Q.w‖ = 0
      have : (x.2 - singleTerm₂ Q.w (x.2 Q.w)) Q.w = x.2 Q.w - singleTerm₂ Q.w (x.2 Q.w) Q.w := rfl
      rw [this, finiteAdeleSingle_self, sub_self, norm_zero]
    show (g.c (mkA x.1 0)).2 Q.w + (g.c (mkA 0 (x.2 - singleTerm₂ Q.w (x.2 Q.w)))).2 Q.w +
      (g.c (mkA 0 (singleTerm₂ Q.w (x.2 Q.w)))).2 Q.w = _
    rw [h1, h0]
    show (0 : Q.w.adicCompletion k) + 0 + _ = _
    rw [add_zero, zero_add]
  let φ₁ : Q.w.adicCompletion k →+* Q.w.adicCompletion k :=
    { toFun := fun y => (g.c (mkA 0 (singleTerm₂ Q.w y))).2 Q.w
      map_one' := by
        have h := stepA 1
        rw [map_one] at h
        exact h.symm
      map_mul' := fun a b => by
        have e : mkA (0 : InfiniteAdeleRing k) (singleTerm₂ Q.w (a * b)) = mkA 0 (singleTerm₂ Q.w a) * mkA 0 (singleTerm₂ Q.w b) := by
          rw [adeleOfParts_mul_adeleOfParts, mul_zero, finiteAdeleSingle_mul]
        show (g.c (mkA 0 (singleTerm₂ Q.w (a * b)))).2 Q.w = (g.c (mkA 0 (singleTerm₂ Q.w a))).2 Q.w * (g.c (mkA 0 (singleTerm₂ Q.w b))).2 Q.w
        rw [e, map_mul]
        rfl
      map_zero' := by
        have e : mkA (0 : InfiniteAdeleRing k) (singleTerm₂ Q.w 0) = 0 := by
          rw [finiteAdeleSingle_zero]; rfl
        show (g.c (mkA 0 (singleTerm₂ Q.w 0))).2 Q.w = 0
        rw [e, map_zero]; rfl
      map_add' := fun a b => by
        have e : mkA (0 : InfiniteAdeleRing k) (singleTerm₂ Q.w (a + b)) = mkA 0 (singleTerm₂ Q.w a) + mkA 0 (singleTerm₂ Q.w b) := by
          rw [adeleOfParts_add_adeleOfParts, add_zero, finiteAdeleSingle_add]
        show (g.c (mkA 0 (singleTerm₂ Q.w (a + b)))).2 Q.w = (g.c (mkA 0 (singleTerm₂ Q.w a))).2 Q.w + (g.c (mkA 0 (singleTerm₂ Q.w b))).2 Q.w
        rw [e, map_add]
        rfl }
  have hc1 : Continuous φ₁ :=
    (RestrictedProduct.continuous_eval Q.w).comp (continuous_snd.comp
      (g.hc.1.comp (Continuous.prodMk continuous_const (continuous_finiteAdeleSingle₂ Q.w))))
  have hk : ∀ a : k, φ₁ (algebraMap k _ a) = Q.σ (algebraMap k _ a) := by
    intro a
    rw [Q.ext, g.hG]
    have h := stepA (algebraMap k (RamanujanSelberg.Ad k) a)
    rw [g.hc.2] at h
    exact h.symm
  have heq : (φ₁ : Q.w.adicCompletion k → Q.w.adicCompletion k) = Q.σ :=
    (HeightOneSpectrum.denseRange_algebraMap (K := k) (v := Q.w)).equalizer hc1 Q.cont (funext hk)
  rw [stepA x]
  exact congrFun heq (x.2 Q.w)

end ArtinGaloisProofs.SystemCentralCharacter
