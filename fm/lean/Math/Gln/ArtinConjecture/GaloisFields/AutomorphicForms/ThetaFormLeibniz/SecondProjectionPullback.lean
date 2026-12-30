import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.WedgeForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.Contraction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex
open ArtinGalois.ThetaKernelLeibniz

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ηE (η : X.ValuedDifferentialForm X.q) (a' : FiniteAdelicGeneralLinear₂ K N) : X.H × X.H → (X.H × X.H) [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ) :=
  fun p => (η p.2 a').compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H)

lemma ηE_apply (η : X.ValuedDifferentialForm X.q) (a' : FiniteAdelicGeneralLinear₂ K N) (p : X.H × X.H) (W : Fin X.q → X.H × X.H) :
    ηE X η a' p W = η p.2 a' (fun i => (W i).2) := rfl

lemma ηE_smooth {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (a' : FiniteAdelicGeneralLinear₂ K N) :
    ContDiffOn ℝ ∞ (ηE X η a') (X.cone ×ˢ X.cone) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : X.H × X.H => η p.2 a') (X.cone ×ˢ X.cone) :=
    (hη.smooth a').comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  have hL : ContDiff ℝ ∞ (fun f : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ) => alternatingPullbackCLM X.q (ContinuousLinearMap.snd ℝ X.H X.H) f) :=
    ContinuousLinearMap.contDiff _
  exact hL.comp_contDiffOn h1

lemma ηE_closed {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (a' : FiniteAdelicGeneralLinear₂ K N) :
    ∀ p ∈ X.cone ×ˢ X.cone, extDeriv (ηE X η a') p = 0 := by
  intro p hp
  have hd : DifferentiableAt ℝ (fun y => η y a') p.2 :=
    ((hη.smooth a').contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hp.2)).differentiableAt (by simp)
  have h2 := extDeriv_pullback (f := Prod.snd) (x := p) (r := 2) hd contDiff_snd.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  have hf : ∀ y : X.H × X.H, fderiv ℝ Prod.snd y = ContinuousLinearMap.snd ℝ X.H X.H := fun y => fderiv_snd
  simp only [hf] at h2
  rw [show ηE X η a' = fun y => (η y.2 a').compContinuousLinearMap (ContinuousLinearMap.snd ℝ X.H X.H) from rfl, h2,
    hη.closed a' p.2 hp.2]
  ext; simp

def eι : X.ι ⊕ Fin X.q ≃ Fin (Fintype.card X.ι) ⊕ Fin X.q := Equiv.sumCongr (Fintype.equivFin X.ι) (Equiv.refl _)

def mv (w : X.δ → ℂ) : (X.δ → X.δ → ℂ) →L[ℂ] (X.δ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M b => ∑ b', M b b' * w b'
      map_add' := fun M M' => by ext b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by ext b; simp [Finset.mul_sum, mul_assoc] }

lemma mv_apply (w : X.δ → ℂ) (M : X.δ → X.δ → ℂ) (b : X.δ) : mv X w M b = ∑ b', M b b' * w b' := rfl

theorem omega_eq (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (T : X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] (X.δ → X.δ → ℂ))
    (Ω : X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ))
    (hT : ∀ p ∈ X.cone ×ˢ X.cone, ∀ W : X.ι → X.H × X.H, HasSum (fun l : GL (Fin N) K => (φ (a⁻¹ * iK K N l * a').val *
        cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (W i) j.1 j.2.1 j.2.2).det) • fun b b' => X.Q p.1 p.2 l b b')
        (T p fun i => W ((Fintype.equivFin X.ι).symm i)))
    (hΩ : ∀ p (W : Fin (Fintype.card X.ι) ⊕ Fin X.q → X.H × X.H), Ω p (fun i => W (finSumFinEquiv.symm i)) =
        ∑ τ : Equiv.Perm (Fin (Fintype.card X.ι) ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
          fun b => ∑ b', T p (fun i => W (τ (.inl i))) b b' * ηE X η a' p (fun i => W (τ (.inr i))) b')
    (p : X.H × X.H) (hp : p ∈ X.cone ×ˢ X.cone) (W : X.ι ⊕ Fin X.q → X.H × X.H) :
    (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ) • omW X φ η a a' p W =
      Ω p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))) := by
  rw [hΩ p (fun k => W ((eι X).symm k))]
  rw [← (Equiv.permCongr (eι X)).sum_comp]
  have hS : ∀ τ' : Equiv.Perm (X.ι ⊕ Fin X.q), HasSum (fun l : GL (Fin N) K =>
      ((Equiv.Perm.sign τ' : ℤ) : ℂ) • ((φ (a⁻¹ * iK K N l * a').val *
        cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (W (τ' (.inl i))) j.1 j.2.1 j.2.2).det) •
        (X.Q p.1 p.2 l *ᵥ η p.2 a' fun i => (W (τ' (.inr i))).2)))
      (((Equiv.Perm.sign (Equiv.permCongr (eι X) τ') : ℤ) : ℂ) • fun b => ∑ b',
        T p (fun i => W ((eι X).symm (Equiv.permCongr (eι X) τ' (.inl i)))) b b' *
        ηE X η a' p (fun i => W ((eι X).symm (Equiv.permCongr (eι X) τ' (.inr i)))) b') := by
    intro τ'
    rw [Equiv.Perm.sign_permCongr]
    refine HasSum.const_smul _ ?_
    have h1 := (hT p hp (fun i => W (τ' (.inl i)))).mapL (mv X (η p.2 a' fun i => (W (τ' (.inr i))).2))
    convert h1 using 1
    · funext l; ext b
      simp only [map_smul, Pi.smul_apply, mv_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
    · ext b
      simp only [mv_apply, ηE_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      simp [eι]
  rw [← (hasSum_sum fun τ' _ => hS τ').tsum_eq]
  unfold omW
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'), one_smul]
  congr 1; funext l
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun τ' _ => ?_
  simp only [Matrix.smul_mulVec, smul_smul]; congr 1; ring

end ArtinGaloisProofs.OmegaLeibnizReindex
