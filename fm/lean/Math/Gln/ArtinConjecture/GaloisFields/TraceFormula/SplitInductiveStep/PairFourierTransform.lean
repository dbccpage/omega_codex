import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.IndexMerge
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem hat_lc_cs (D : LocalCorrespondence.Ms x) {m : ℕ} {φ : (Fin m → x.K) → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    IsLocallyConstant (LocalCorrespondence.hat D φ) ∧ HasCompactSupport (LocalCorrespondence.hat D φ) := by
  have e : LocalCorrespondence.hat D φ = AutomorphicRepresentationsGL.hat D.ψ φ := (LocalCorrespondence.jacquet_piatetskiShapiro_first_statement x D).2 m φ
  rw [e]
  exact RankinSelbergTheory.fourier_mem_schwartzBruhat D.cont D.ne (show φ ∈ SymplecticTransfer.SchwartzBruhatSpace m x.v from ⟨h1, h2⟩)

def vectorPairEquiv (r : ℕ) : (Fin (r + r) → x.K) ≃ᵐ (Fin r → x.K) × (Fin r → x.K) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin r ⊕ Fin r => x.K) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin r ⊕ Fin r => x.K)

theorem measurePreserving_vectorPairEquiv (D : LocalCorrespondence.Ms x) (r : ℕ) :
    MeasurePreserving (vectorPairEquiv r) (Measure.pi fun _ : Fin (r + r) => D.dx) (muP D r) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  exact (measurePreserving_sumPiEquivProdPi fun _ : Fin r ⊕ Fin r => D.dx).comp
    (measurePreserving_piCongrLeft (fun _ : Fin r ⊕ Fin r => D.dx) finSumFinEquiv.symm)

theorem vectorPairEquiv_apply (r : ℕ) (v : Fin (r + r) → x.K) :
    vectorPairEquiv r v = (fun i => v (Fin.castAdd r i), fun i => v (Fin.natAdd r i)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show MeasurableEquiv.piCongrLeft (fun _ : Fin r ⊕ Fin r => x.K) finSumFinEquiv.symm v (Sum.inl i) = _
    rw [show (Sum.inl i : Fin r ⊕ Fin r) = finSumFinEquiv.symm (Fin.castAdd r i) by rw [finSumFinEquiv_symm_apply_castAdd],
      MeasurableEquiv.piCongrLeft_apply_apply]
  · show MeasurableEquiv.piCongrLeft (fun _ : Fin r ⊕ Fin r => x.K) finSumFinEquiv.symm v (Sum.inr i) = _
    rw [show (Sum.inr i : Fin r ⊕ Fin r) = finSumFinEquiv.symm (Fin.natAdd r i) by rw [finSumFinEquiv_symm_apply_natAdd],
      MeasurableEquiv.piCongrLeft_apply_apply]

theorem vectorPairEquiv_symm_apply (r : ℕ) (p : (Fin r → x.K) × (Fin r → x.K)) :
    (vectorPairEquiv r).symm p = fun t => (finSumFinEquiv.symm t).elim p.1 p.2 := by
  apply (vectorPairEquiv r).injective
  rw [MeasurableEquiv.apply_symm_apply, vectorPairEquiv_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [finSumFinEquiv_symm_apply_castAdd]
  · simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

theorem continuous_vectorPairEquiv (r : ℕ) : Continuous (vectorPairEquiv (x := x) r) := by
  have e : (vectorPairEquiv (x := x) r : (Fin (r + r) → x.K) → _) = fun v => (fun i => v (Fin.castAdd r i), fun i => v (Fin.natAdd r i)) :=
    funext (vectorPairEquiv_apply r)
  rw [e]
  exact (continuous_pi fun i => continuous_apply _).prodMk (continuous_pi fun i => continuous_apply _)

theorem continuous_vectorPairEquiv_symm (r : ℕ) : Continuous (vectorPairEquiv (x := x) r).symm := by
  have e : ((vectorPairEquiv (x := x) r).symm : _ → (Fin (r + r) → x.K)) = fun p => fun t => (finSumFinEquiv.symm t).elim p.1 p.2 :=
    funext (vectorPairEquiv_symm_apply r)
  rw [e]
  refine continuous_pi fun t => ?_
  rcases finSumFinEquiv.symm t with i | i
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd

def twH (r : ℕ) : (Fin r → x.K) × (Fin r → x.K) ≃ₜ (Fin (r + r) → x.K) where
  toFun ζ := (vectorPairEquiv r).symm (-ζ.1, ζ.2)
  invFun v := (-(vectorPairEquiv r v).1, (vectorPairEquiv r v).2)
  left_inv ζ := by simp
  right_inv v := by simp
  continuous_toFun := (continuous_vectorPairEquiv_symm r).comp (continuous_fst.neg.prodMk continuous_snd)
  continuous_invFun := ((continuous_fst.comp (continuous_vectorPairEquiv r)).neg).prodMk (continuous_snd.comp (continuous_vectorPairEquiv r))

theorem dotProduct_twist_eq_neg_sum_add_sum (r : ℕ) (v : Fin (r + r) → x.K) (ζ : (Fin r → x.K) × (Fin r → x.K)) :
    v ⬝ᵥ twH r ζ = -(∑ i, (vectorPairEquiv r v).1 i * ζ.1 i) + ∑ i, (vectorPairEquiv r v).2 i * ζ.2 i := by
  rw [vectorPairEquiv_apply]
  show ∑ t, v t * (vectorPairEquiv r).symm (-ζ.1, ζ.2) t = _
  rw [vectorPairEquiv_symm_apply, Fin.sum_univ_add]
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem pairHat_lc_cs (D : LocalCorrespondence.Ms x) {r : ℕ} {φ : (Fin r → x.K) × (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant φ)
    (h2 : HasCompactSupport φ) :
    IsLocallyConstant (fun ζ : (Fin r → x.K) × (Fin r → x.K) =>
        ∫ y, φ y * (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP D r) ∧
      HasCompactSupport (fun ζ : (Fin r → x.K) × (Fin r → x.K) =>
        ∫ y, φ y * (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP D r) := by
  have e : (fun ζ : (Fin r → x.K) × (Fin r → x.K) =>
      ∫ y, φ y * (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ) ∂muP D r) =
      LocalCorrespondence.hat D (φ ∘ vectorPairEquiv r) ∘ twH r := by
    funext ζ
    have h := (measurePreserving_vectorPairEquiv D r).integral_comp' (fun y : (Fin r → x.K) × (Fin r → x.K) =>
      φ y * (D.ψ (-(∑ i, y.1 i * ζ.1 i) + ∑ i, y.2 i * ζ.2 i) : ℂ))
    rw [← h]
    simp only [Function.comp, LocalCorrespondence.hat]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [dotProduct_twist_eq_neg_sum_add_sum]
  have h1' : IsLocallyConstant (φ ∘ vectorPairEquiv r) := h1.comp_continuous (continuous_vectorPairEquiv r)
  have h2' : HasCompactSupport (φ ∘ vectorPairEquiv r) := by
    let H : (Fin (r + r) → x.K) ≃ₜ (Fin r → x.K) × (Fin r → x.K) :=
      { toEquiv := (vectorPairEquiv r).toEquiv, continuous_toFun := continuous_vectorPairEquiv r, continuous_invFun := continuous_vectorPairEquiv_symm r }
    exact h2.comp_homeomorph H
  obtain ⟨k1, k2⟩ := hat_lc_cs D h1' h2'
  rw [e]
  exact ⟨k1.comp_continuous (twH r).continuous, k2.comp_homeomorph (twH r)⟩

end ArtinGaloisProofs.SplitOrbitStepPositive
