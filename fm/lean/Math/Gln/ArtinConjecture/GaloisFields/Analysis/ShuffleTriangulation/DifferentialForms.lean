import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.ProductMeasure
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open scoped Classical ContDiff
open Finset MeasureTheory

namespace ArtinGaloisProofs.z6tri

theorem alt_det {n : ℕ} (φ : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℂ) (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    φ (fun k => f (Pi.single k 1)) = ((LinearMap.det f : ℝ) : ℂ) * φ (fun k => Pi.single k 1) := by
  have key : ∀ ψ : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ,
      ψ (fun k => f (Pi.single k 1)) = LinearMap.det f * ψ (fun k => Pi.single k 1) := by
    intro ψ
    let b := Pi.basisFun ℝ (Fin n)
    have hb : ∀ k, b k = Pi.single k 1 := fun k => Pi.basisFun_apply ℝ (Fin n) k
    have h := ψ.eq_smul_basis_det b
    have e1 : (fun k => f (Pi.single k 1)) = f ∘ b := by funext k; simp [hb]
    have e2 : (fun k => (Pi.single k 1 : Fin n → ℝ)) = ⇑b := by funext k; simp [hb]
    rw [e1, e2, h]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp, Module.Basis.det_self]
    ring
  apply Complex.ext
  · have := key (Complex.reLm.compAlternatingMap φ); simpa using this
  · have := key (Complex.imLm.compAlternatingMap φ); simpa using this

theorem isCompact_cornerSimplex (k : ℕ) : IsCompact (cornerSimplex k) := by
  have hc : IsClosed (cornerSimplex k) := by
    have : cornerSimplex k = (⋂ i, {t : Fin k → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
      ext t; simp [cornerSimplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro t ht i _
  refine ⟨ht.1 i, le_trans ?_ ht.2⟩
  exact Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem tri_main {O : Set E} (q q' : ℕ) (β : E → E [⋀^Fin (q + q')]→L[ℝ] ℂ)
    (c : (Fin q → ℝ) × (Fin q' → ℝ) → E) (hβ : ContinuousOn β O)
    (hc : ∀ t ∈ cornerSimplex q, ∀ t' ∈ cornerSimplex q', ContDiffAt ℝ ∞ c (t, t') ∧ c (t, t') ∈ O) :
    ∫ t in cornerSimplex q, ∫ t' in cornerSimplex q', β (c (t, t')) (Fin.append
        (fun i => fderiv ℝ c (t, t') (Pi.single i 1, 0)) fun i => fderiv ℝ c (t, t') (0, Pi.single i 1)) =
      ∑ A ∈ Finset.powersetCard q (Finset.range (q + q')),
        (-1) ^ ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
          ∫ u in cornerSimplex (q + q'), β ((c ∘ shuffleMap q q' A) u)
            (fun i => fderiv ℝ (c ∘ shuffleMap q q' A) u (Pi.single i 1)) := by
  set P := cornerSimplex q ×ˢ cornerSimplex q' with hPdef
  let G : (Fin q → ℝ) × (Fin q' → ℝ) → ℂ := fun p =>
    β (c p) (fun k => fderiv ℝ c p (SplitCoordinatesEquiv q q' (Pi.single k 1)))
  have hcP : ∀ p ∈ P, ContDiffAt ℝ ∞ c p ∧ c p ∈ O := fun p hp => hc p.1 hp.1 p.2 hp.2
  have hGc : ContinuousOn G P := by
    intro p hp
    have h1 : ContinuousWithinAt (fun p => β (c p)) P p :=
      (hβ (c p) (hcP p hp).2).comp (hcP p hp).1.continuousAt.continuousWithinAt
        fun x hx => (hcP x hx).2
    have hd : ContinuousAt (fderiv ℝ c) p :=
      ((hcP p hp).1.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousWithinAt (fun p => fun k : Fin (q + q') => fderiv ℝ c p (SplitCoordinatesEquiv q q' (Pi.single k 1))) P p :=
      (continuousAt_pi.2 fun k => hd.clm_apply continuousAt_const).continuousWithinAt
    exact h1.eval h2
  have hGi : IntegrableOn G P := hGc.integrableOn_compact ((isCompact_cornerSimplex q).prod (isCompact_cornerSimplex q'))
  have hL : ∀ t t', β (c (t, t')) (Fin.append (fun i => fderiv ℝ c (t, t') (Pi.single i 1, 0))
      fun i => fderiv ℝ c (t, t') (0, Pi.single i 1)) = G (t, t') := by
    intro t t'
    simp only [G]
    congr 1
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left, JL_apply_eq_castAdd_natAdd]; congr 1; ext l
      · simp [Pi.single_apply, Fin.castAdd_inj]
      · simp [Pi.single_apply, Fin.ext_iff]; omega
    · rw [Fin.append_right, JL_apply_eq_castAdd_natAdd]; congr 1; ext l
      · simp [Pi.single_apply, Fin.ext_iff]; omega
      · simp [Pi.single_apply, Fin.ext_iff]
  simp only [hL]
  rw [← setIntegral_prod G hGi]
  refine Eq.trans (tri_measure q q' G hGi) ?_
  refine Finset.sum_congr rfl fun A hA => ?_
  have hM := det_Ml_eq_neg_one_pow hA
  have hpt : ∀ u ∈ cornerSimplex (q + q'), β ((c ∘ shuffleMap q q' A) u)
      (fun i => fderiv ℝ (c ∘ shuffleMap q q' A) u (Pi.single i 1)) =
        ((LinearMap.det (ShuffleLinearMap q q' A) : ℝ) : ℂ) * G (shuffleMap q q' A u) := by
    intro u hu
    have hSP : shuffleMap q q' A u ∈ P := HA_subset_simpJ_prod hA ((mem_cornerSimplex_iff_shuffleMap_mem hA u).1 hu)
    let SL := LinearMap.toContinuousLinearMap (ShuffleLinearMap₂ q q' A)
    have hSL : ⇑SL = shuffleMap q q' A := funext fun u => Sl_apply A u
    have hcd : HasFDerivAt c (fderiv ℝ c (shuffleMap q q' A u)) (SL u) := by
      rw [hSL]
      exact ((hcP _ hSP).1.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hcd.comp u SL.hasFDerivAt
    rw [hSL] at hcomp
    have hder : ∀ i, fderiv ℝ (c ∘ shuffleMap q q' A) u (Pi.single i 1) =
        fderiv ℝ c (shuffleMap q q' A u) (SplitCoordinatesEquiv q q' (ShuffleLinearMap q q' A (Pi.single i 1))) := by
      intro i
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, JL_Ml_eq_shuffleMap]
      congr 1
      exact congrFun hSL _
    simp only [hder, Function.comp_apply]
    let φ : (Fin (q + q') → ℝ) [⋀^Fin (q + q')]→ₗ[ℝ] ℂ :=
      (β (c (shuffleMap q q' A u))).toAlternatingMap.compLinearMap
        ((fderiv ℝ c (shuffleMap q q' A u) : _ →ₗ[ℝ] E) ∘ₗ (SplitCoordinatesEquiv q q').toLinearMap)
    have := alt_det φ (ShuffleLinearMap q q' A)
    simpa [φ, G] using this
  rw [setIntegral_congr_fun (measurableSet_cornerSimplex _) hpt, integral_const_mul, ← mul_assoc, hM]
  have : ((-1 : ℂ) ^ cnt q q' A) * (((-1 : ℝ) ^ cnt q q' A : ℝ) : ℂ) = 1 := by
    push_cast; rw [← mul_pow]; simp
  have hc : (Finset.filter (fun s : ℕ × ℕ => s.1 < s.2) ((Finset.range (q + q') \ A) ×ˢ A)).card =
      cnt q q' A := rfl
  rw [hc, this, one_mul]

end ArtinGaloisProofs.z6tri
end
