import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalCharactersAbovePlace
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]

def singleTerm₂ (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : FiniteAdeleRing (𝓞 k) k :=
  RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y

theorem placeSingle_same (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : singleTerm₂ w y w = y :=
  RestrictedProduct.single_eq_same (A := fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y

theorem placeSingle_of_ne {w u : RamanujanSelberg.Pl k} (h : u ≠ w) (y : w.adicCompletion k) : singleTerm₂ w y u = 0 :=
  RestrictedProduct.single_eq_of_ne (A := fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) y h

def one (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : RamanujanSelberg.Ad k := inF (singleTerm₂ w y)

theorem c_one (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (w w' : RamanujanSelberg.Pl k) (hw : conjOf w = w') (hw' : conjOf w' = w)
    (e : w'.adicCompletion k ≃+* w.adicCompletion k) (he : Continuous e)
    (hek : ∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (z : w'.adicCompletion k) : c (one w' z) = one w (e z) := by
  have key : ∀ y : FiniteAdeleRing (𝓞 k) k, sig c y w = e (y w') := fun y => congrFun
    (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (f := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
      (g := fun y : FiniteAdeleRing (𝓞 k) k => sig c y w) (h := fun y : FiniteAdeleRing (𝓞 k) k => e (y w'))
      ((AutomorphicRepresentationsGL.ev_cont w).comp (sig_cont c hc)) (he.comp (AutomorphicRepresentationsGL.ev_cont w'))
      (funext fun a => by
        simp only [Function.comp]
        rw [sig_alg c hc]
        exact (hek a).symm)) y
  unfold one
  rw [map_inF c hc]
  congr 1
  apply AutomorphicRepresentationsGL.ext_ev
  intro u
  show sig c (singleTerm₂ w' z) u = singleTerm₂ w (e z) u
  by_cases hu : u = w
  · subst hu
    rw [key, placeSingle_same, placeSingle_same]
  · rw [placeSingle_of_ne hu]
    have hne : conjOf u ≠ w' := fun h => hu (by rw [← ArtinGaloisProofs.g1true.conjOf_conjOf u, h, hw'])
    have := c_norm c hc (inF (singleTerm₂ w' z)) u
    rw [map_inF c hc] at this
    change ‖sig c (singleTerm₂ w' z) u‖ = ‖singleTerm₂ w' z (conjOf u)‖ at this
    rw [placeSingle_of_ne hne, norm_zero] at this
    exact norm_eq_zero.mp this

theorem anti (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (ψ : AddChar (RamanujanSelberg.Ad k) Circle)
    (hψ : ∀ x, c x = x → ψ x = 1) (x : RamanujanSelberg.Ad k) : ψ (c x) = (ψ x)⁻¹ := by
  have h : ψ (x + c x) = 1 := hψ _ (by rw [map_add, c_invol c hc, add_comm])
  rw [AddChar.map_add_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

end ArtinGaloisProofs.LocalCharactersAbovePlace

namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces
open ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

theorem psiC_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents
  intro k _ _ g r v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hw, -, -, hψ⟩ := g.hs v h
    have hne : (g.Qs v h).w ≠ conjOf (g.Qs v h).w := by rw [hw]; exact Ne.symm h
    refine ⟨hne, ?_, ?_⟩
    · refine DFunLike.ext _ _ fun y => ?_
      rw [hψ y, ← g.hψ.1 r]
      rfl
    · intro e he hek
      refine DFunLike.ext _ _ fun y => ?_
      have h1 : g.c (ArtinGaloisProofs.LocalCharactersAbovePlace.one (conjOf (g.Qs v h).w) (e.symm y)) =
          ArtinGaloisProofs.LocalCharactersAbovePlace.one (g.Qs v h).w y := by
        rw [ArtinGaloisProofs.LocalCharactersAbovePlace.c_one g.c g.hc _ _ rfl (ArtinGaloisProofs.g1true.conjOf_conjOf _) e he hek]
        exact congrArg _ (e.apply_symm_apply y)
      have h2 := ArtinGaloisProofs.LocalCharactersAbovePlace.anti g.c g.hc g.ψ g.hψ.2 (ArtinGaloisProofs.LocalCharactersAbovePlace.one (g.Qs v h).w y)
      rw [← h1, ArtinGaloisProofs.a12_conj.c_invol g.c g.hc] at h2
      rw [h1] at h2
      rw [AddChar.inv_apply', hψ y]
      show (g.Z r).ψ (ArtinGaloisProofs.LocalCharactersAbovePlace.one (conjOf (g.Qs v h).w) (e.symm y)) = _
      rw [g.hψ.1 r, h2]
      rfl
  · obtain ⟨-, -, -, hψ⟩ := g.hi v h
    refine DFunLike.ext _ _ fun y => ?_
    rw [hψ y, ← g.hψ.1 r]
    rfl

end ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces
