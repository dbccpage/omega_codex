import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.SeriesDerivatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound (HasTrivialInfiniteComponents)

variable {k : Fld} [NumberField k] [IsCMField k]

section sys
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
  {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem off0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp

theorem fin_eq (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (x y : RamanujanSelberg.G k (2 * n + 1))
    (hx : g.InAdelicSymmetricSpace x) (hy : g.InAdelicSymmetricSpace y) (h : ArtinGaloisProofs.ThetaRegularity.fp x = ArtinGaloisProofs.ThetaRegularity.fp y) : S.Φf i 0 x = S.Φf i 0 y := by
  obtain ⟨f, -, -, hPure⟩ := S.pure i 0 off0
  obtain ⟨Φs, Φi, hΦ, -⟩ := hPure
  refine (hΦ x hx).trans (Eq.trans ?_ (hΦ y hy).symm)
  simp only [ArtinGaloisProofs.ThetaRegularity.cpt_of_fp h]

theorem fin_const (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (s : RamanujanSelberg.G k (2 * n + 1))
    (hs : g.InAdelicSymmetricSpace s) (x : RamanujanSelberg.G k (2 * n + 1)) (w : InfinitePlace k) (h : GL (Fin (2 * n + 1)) ℂ) :
    S.Φf i 0 (g.act s (x * complexPlaceInclusion₂ w h)) = S.Φf i 0 (g.act s x) :=
  fin_eq hcs S i _ _ (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _) (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _)
    (ArtinGaloisProofs.ThetaRegularity.fp_act hcs g _ (ArtinGaloisProofs.ThetaRegularity.finitePart_mul_complexPlaceEmbedding x w h))

theorem fin_cont (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (s : RamanujanSelberg.G k (2 * n + 1))
    (hs : g.InAdelicSymmetricSpace s) : Continuous fun y => S.Φf i 0 (g.act s y) := by
  obtain ⟨C0, hC0⟩ := S.size
  obtain ⟨Lv, -, hSz⟩ := hC0 i 0 off0
  exact ArtinGaloisProofs.ThetaRegularity.locCst k (2 * n + 1) Lv _ hSz.pos (hSz.lev _ hs) fun y y' h =>
    fin_eq hcs S i _ _ (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _) (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _)
      (ArtinGaloisProofs.ThetaRegularity.fp_act hcs g _ (ArtinGaloisProofs.ThetaRegularity.fp_eq.mpr h))

theorem term_der (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (s : RamanujanSelberg.G k (2 * n + 1))
    (hs : g.InAdelicSymmetricSpace s) (l : List (LieAlgebraBasisIndex k (2 * n + 1))) :
    der l (fun y => S.Φ i 0 (g.act s y)) = der l (fun y => S.Φa (g.act s y)) * fun y => S.Φf i 0 (g.act s y) :=
  ArtinGaloisProofs.ThetaRegularity.der_mul_of_jC_invariant l (fun y => S.Φa (g.act s y)) (fun y => S.Φf i 0 (g.act s y))
    (fin_const hcs S i s hs)

end sys
section comm
variable {N : ℕ}
theorem complexPlaceEmbedding_mul_comm_of_finite {t : RamanujanSelberg.G k N} (ht : HasTrivialInfiniteComponents t) (w : InfinitePlace k) (h : GL (Fin N) ℂ) :
    (complexPlaceInclusion₂ w h : RamanujanSelberg.G k N) * t = t * complexPlaceInclusion₂ w h := by
  have h1 : t.val.map ArtinGaloisProofs.ThetaRegularity.pI = 1 := (isFiniteAdelic_iff_map_eq_one t).1 ht
  have h2 : (complexPlaceInclusion₂ w h : RamanujanSelberg.G k N).val.map ArtinGaloisProofs.ThetaRegularity.pF = 1 := by
    have := congrArg Units.val (ArtinGaloisProofs.ThetaRegularity.finitePart_mul_complexPlaceEmbedding (1 : RamanujanSelberg.G k N) w h)
    rw [one_mul, map_one] at this
    exact this
  apply Units.ext
  apply ArtinGaloisProofs.ThetaRegularity.mat_ext
  · rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, h1, one_mul, mul_one]
  · rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, h2, one_mul, mul_one]

theorem der_right {t : RamanujanSelberg.G k N} (ht : ∀ (w : InfinitePlace k) (h : GL (Fin N) ℂ), (complexPlaceInclusion₂ w h : RamanujanSelberg.G k N) * t = t * complexPlaceInclusion₂ w h)
    (l : List (LieAlgebraBasisIndex k N)) (f : RamanujanSelberg.G k N → ℂ) : (der l fun z => f (z * t)) = fun z => der l f (z * t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l fun z => f (z * t)) z = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) (z * t)
    rw [ih]; unfold RamanujanSelberg.lie
    congr 1; funext τ
    show der l f (z * _ * t) = _
    rw [mul_assoc, ht, ← mul_assoc, mul_assoc]
end comm
end ArtinGaloisProofs.ThetaCentralInvariance
