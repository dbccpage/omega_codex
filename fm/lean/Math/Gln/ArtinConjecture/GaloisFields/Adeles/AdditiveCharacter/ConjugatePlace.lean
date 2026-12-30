import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.CompletionIsomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterNormalisation
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
set_option linter.unusedSectionVars false

abbrev sg (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  ArtinGaloisProofs.a12_conj.inF (RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y)

theorem singleAdele_snd_apply_self (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (sg w y).2 w = y :=
  RestrictedProduct.single_eq_same _ _ _

theorem sig_apply (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
    (y : FiniteAdeleRing (𝓞 k) k) (w : RamanujanSelberg.Pl k) :
    ArtinGaloisProofs.a12_conj.sig c y w = ArtinGaloisProofs.ConjugateCompletionIso.E w (y (conjOf w)) := by
  have := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (f := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
    (g := fun y : FiniteAdeleRing (𝓞 k) k => ArtinGaloisProofs.a12_conj.sig c y w)
    (h := fun y : FiniteAdeleRing (𝓞 k) k => ArtinGaloisProofs.ConjugateCompletionIso.E w (y (conjOf w)))
    ((AutomorphicRepresentationsGL.ev_cont w).comp (ArtinGaloisProofs.a12_conj.sig_cont c hc))
    ((ArtinGaloisProofs.ConjugateCompletionIso.E_cont w).comp (AutomorphicRepresentationsGL.ev_cont (conjOf w)))
    (funext fun a => by
      simp only [Function.comp]
      rw [ArtinGaloisProofs.a12_conj.sig_alg c hc]
      exact (ArtinGaloisProofs.ConjugateCompletionIso.E_alg w a).symm)
  exact congrFun this y

theorem c_snd (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) :
    (c x).2 w = ArtinGaloisProofs.ConjugateCompletionIso.E w (x.2 (conjOf w)) := by
  have h1 : (c x).2 = ArtinGaloisProofs.a12_conj.sig c x.2 := by
    rw [ArtinGaloisProofs.a12_conj.c_eq c hc x]
    change 0 + ArtinGaloisProofs.a12_conj.sig c x.2 = _
    rw [zero_add]
  rw [h1]; exact sig_apply c hc x.2 w

theorem c_single (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (w : RamanujanSelberg.Pl k)
    (z : (conjOf w).adicCompletion k) : c (sg (conjOf w) z) = sg w (ArtinGaloisProofs.ConjugateCompletionIso.E w z) := by
  refine (ArtinGaloisProofs.a12_conj.map_inF c hc _).trans (congrArg ArtinGaloisProofs.a12_conj.inF ?_)
  apply RestrictedProduct.ext
  intro u
  refine (sig_apply c hc _ u).trans ?_
  by_cases hu : u = w
  · subst hu
    exact (congrArg (ArtinGaloisProofs.ConjugateCompletionIso.E u) (singleAdele_snd_apply_self (conjOf u) z)).trans (singleAdele_snd_apply_self u _).symm
  · have hne : conjOf w ≠ conjOf u := fun e => hu (by
      rw [← ArtinGaloisProofs.g1true.conjOf_conjOf u, ← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
    have h1 : (sg (conjOf w) z).2 (conjOf u) = 0 := RestrictedProduct.single_eq_of_ne' _ _ hne
    have h2 : (sg w (ArtinGaloisProofs.ConjugateCompletionIso.E w z)).2 u = 0 := RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm hu)
    exact (congrArg (ArtinGaloisProofs.ConjugateCompletionIso.E u) h1).trans ((map_zero _).trans h2.symm)

theorem E_norm (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (w : RamanujanSelberg.Pl k)
    (z : (conjOf w).adicCompletion k) : ‖ArtinGaloisProofs.ConjugateCompletionIso.E w z‖ = ‖z‖ := by
  have h := ArtinGaloisProofs.a12_conj.c_norm c hc (sg (conjOf w) z) w
  rw [c_single c hc, singleAdele_snd_apply_self, singleAdele_snd_apply_self] at h
  exact h

theorem psi_c (g : GlobalChoices k) (X : RamanujanSelberg.Ad k) : g.ψ (g.c X) = (g.ψ X)⁻¹ := by
  have h := g.hψ.2 (X + g.c X) (by rw [map_add, ArtinGaloisProofs.a12_conj.c_invol g.c g.hc, add_comm])
  rw [AddChar.map_add_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

theorem localAdditiveCharacter_eq_single (g : GlobalChoices k) (r : ℕ) (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) :
    (g.Z r).ψl w y = g.ψ (sg w y) := by
  rw [← g.hψ.1 r]; rfl

theorem localAdditiveCharacter_conjOf (g : GlobalChoices k) (r : ℕ) (w : RamanujanSelberg.Pl k) (z : (conjOf w).adicCompletion k) :
    (g.Z r).ψl (conjOf w) z = ((g.Z r).ψl w (ArtinGaloisProofs.ConjugateCompletionIso.E w z))⁻¹ := by
  rw [localAdditiveCharacter_eq_single, localAdditiveCharacter_eq_single, ← c_single g.c g.hc, psi_c, inv_inv]

theorem ent (g : GlobalChoices k) {N : ℕ} (t : RamanujanSelberg.G k N) (ht : g.bar t = t) (w : RamanujanSelberg.Pl k) (i j : Fin N) :
    ArtinGaloisProofs.ConjugateCompletionIso.E w ((ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf w) t).val i j) = (ArtinGalois.AutomorphicAnalyticInputs.cpt w t).val i j := by
  have h : g.c (t.val i j) = t.val i j := congrArg (fun s : RamanujanSelberg.G k N => s.val i j) ht
  change ArtinGaloisProofs.ConjugateCompletionIso.E w ((t.val i j).2 (conjOf w)) = (t.val i j).2 w
  rw [← c_snd g.c g.hc, h]

end ArtinGaloisProofs.AdditiveCharacterNormalisation
