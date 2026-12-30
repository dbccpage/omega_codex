import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.ConjugatePlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterNormalisation
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def Nrm (g : GlobalChoices k) {N : ℕ} (t : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) (a b : Fin N) : Prop :=
  (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 →
    (g.Z N).ψl w ((ArtinGalois.AutomorphicAnalyticInputs.cpt w t).val a a * ((ArtinGalois.AutomorphicAnalyticInputs.cpt w t).val b b)⁻¹ * y) = 1) ∧
  ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧
    (g.Z N).ψl w ((ArtinGalois.AutomorphicAnalyticInputs.cpt w t).val a a * ((ArtinGalois.AutomorphicAnalyticInputs.cpt w t).val b b)⁻¹ * y) ≠ 1

theorem nrm_conj (g : GlobalChoices k) {N : ℕ} (t : RamanujanSelberg.G k N) (ht : g.bar t = t) (W : RamanujanSelberg.Pl k) (a b : Fin N)
    (H : Nrm g t W a b) : Nrm g t (conjOf W) a b := by
  have key : ∀ y : (conjOf W).adicCompletion k,
      (g.Z N).ψl (conjOf W) ((ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf W) t).val a a *
        ((ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf W) t).val b b)⁻¹ * y) =
      ((g.Z N).ψl W ((ArtinGalois.AutomorphicAnalyticInputs.cpt W t).val a a * ((ArtinGalois.AutomorphicAnalyticInputs.cpt W t).val b b)⁻¹ *
        ArtinGaloisProofs.ConjugateCompletionIso.E W y))⁻¹ := by
    intro y
    rw [localAdditiveCharacter_conjOf, (ArtinGaloisProofs.ConjugateCompletionIso.E W).map_mul, (ArtinGaloisProofs.ConjugateCompletionIso.E W).map_mul,
      map_inv₀ (ArtinGaloisProofs.ConjugateCompletionIso.E W), ent g t ht, ent g t ht]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [key, H.1 _ (by rw [E_norm g.c g.hc]; exact hy), inv_one]
  · obtain ⟨y0, hy0, hne⟩ := H.2
    refine ⟨(ArtinGaloisProofs.ConjugateCompletionIso.E W).symm y0, ?_, ?_⟩
    · rw [← E_norm g.c g.hc W, RingEquiv.apply_symm_apply]
      unfold RamanujanSelberg.q
      rw [ArtinGaloisProofs.g1true.absNorm_conjOf]
      exact hy0
    · rw [key, RingEquiv.apply_symm_apply]
      exact inv_ne_one.mpr hne

theorem additiveCharacter_split_eq_local (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (r : ℕ) (y : (g.Qs v h).x.K) :
    (g.Qs v h).D.ψ y = (g.Z r).ψl (g.Qs v h).w y :=
  ((g.hs v h).2.2.2 y).trans (localAdditiveCharacter_eq_single g r _ y).symm

theorem additiveCharacter_inert_eq_local (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ) (y : (g.Qi v h).x.K) :
    (g.Qi v h).Dx.ψ y = (g.Z r).ψl (g.Qi v h).w y :=
  ((g.hi v h).2.2.2 y).trans (localAdditiveCharacter_eq_single g r _ y).symm

end ArtinGaloisProofs.AdditiveCharacterNormalisation

open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.AdditiveCharacterNormalisation in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sx.zPsi_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sx.CharacterNormalisationOfConjugation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.CharacterNormalisationOfConjugation ArtinGalois.AutomorphicHeckeAnalysis.Sx.CharacterNormalisationSplit ArtinGalois.AutomorphicHeckeAnalysis.Sx.CharacterNormalisationInert
  intro _
  refine ⟨?_, ?_⟩
  · intro _ _ k _ _ _ g n v h t _ ht H w hw a b hab
    have H' : Nrm g t (g.Qs v h).w a b := by
      obtain ⟨H1, y, hy, hne⟩ := H a b hab
      refine ⟨fun y hy => ?_, y, hy, ?_⟩
      · rw [← additiveCharacter_split_eq_local]; exact H1 y hy
      · rw [← additiveCharacter_split_eq_local]; exact hne
    have hW : (g.Qs v h).w = v.1 := (g.hs v h).1
    have hw' : w = v.1 ∨ w = conjOf v.1 := by
      rcases Finset.mem_insert.mp hw with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_singleton.mp h1)
    rw [hW] at H'
    rcases hw' with rfl | rfl
    · exact H'
    · exact nrm_conj g t ht _ a b H'
  · intro _ _ k _ _ _ g n v h t H w hw a b hab
    have hc : conjOf v.1 = v.1 := by
      by_contra hne
      exact h hne
    have hw' : w = v.1 := by
      rcases Finset.mem_insert.mp hw with h1 | h1
      · exact h1
      · rw [Finset.mem_singleton.mp h1, hc]
    have H' : Nrm g t (g.Qi v h).w a b := by
      obtain ⟨H1, y, hy, hne⟩ := H a b hab
      refine ⟨fun y hy => ?_, y, hy, ?_⟩
      · rw [← additiveCharacter_inert_eq_local]; exact H1 y hy
      · rw [← additiveCharacter_inert_eq_local]; exact hne
    have hW : (g.Qi v h).w = v.1 := (g.hi v h).1
    rw [hW] at H'
    subst hw'
    exact H'
