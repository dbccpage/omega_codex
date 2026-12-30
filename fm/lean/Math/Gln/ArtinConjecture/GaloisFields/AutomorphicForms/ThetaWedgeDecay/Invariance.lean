import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.WedgeForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.FiniteThetaSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def wt (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N) (p : X.H × X.H)
    (W : X.ι ⊕ Fin X.q → X.H × X.H) (l : GL (Fin N) K) : X.δ → ℂ :=
  (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace)) •
    ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι =>
        X.du p.1 p.2 l (W (τ (.inl i))) j.1 j.2.1 j.2.2).det) •
        X.Q p.1 p.2 l *ᵥ η p.2 a' fun i => (W (τ (.inr i))).2

lemma omW_eq_wt (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N) (p : X.H × X.H)
    (W : X.ι ⊕ Fin X.q → X.H × X.H) : omW X φ η a a' p W = (cst X)⁻¹ • ∑' l, wt X φ η a a' p W l := rfl

lemma wt_apply (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N) (p : X.H × X.H)
    (W : X.ι ⊕ Fin X.q → X.H × X.H) (l : GL (Fin N) K) (d : X.δ) :
    wt X φ η a a' p W l d = ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      thetaFormPairedTerm X φ a a' p.1 p.2 (Pi.single d 1) (η p.2 a') l (fun j => W (τ j)) := by
  simp only [wt, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [thetaFormPairedTerm, single_dot]
  ring

theorem inv_g {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η)
    (a a' : FiniteAdelicGeneralLinear₂ K N) {p : X.H × X.H} (hp : p ∈ X.cone ×ˢ X.cone) (W : X.ι ⊕ Fin X.q → X.H × X.H)
    (g : GL (Fin N) K) :
    omW X φ η a (iK K N g * a') (p.1, X.act g p.2) (fun s => ((W s).1, X.act g (W s).2)) =
      omW X φ η a a' p W := by
  rw [omW_eq_wt, omW_eq_wt]
  congr 1
  rw [← (Equiv.mulRight g⁻¹).tsum_eq]
  refine tsum_congr fun l => ?_
  funext d
  rw [wt_apply, wt_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := omegaDensity_mv2 X φ hφ a a' g X.U.one_mem hp.1 hp.2 (Pi.single d 1) hη l (fun j => W (τ j))
  simp only [mul_one] at h
  simp only [Equiv.coe_mulRight]
  rw [h]

theorem inv_u {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η)
    (a a' : FiniteAdelicGeneralLinear₂ K N) {p : X.H × X.H} (hp : p ∈ X.cone ×ˢ X.cone) (W : X.ι ⊕ Fin X.q → X.H × X.H)
    {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) : omW X φ η a (a' * u) p W = omW X φ η a a' p W := by
  rw [omW_eq_wt, omW_eq_wt]
  congr 1
  refine tsum_congr fun l => ?_
  have e : a⁻¹ * iK K N l * (a' * u) = (a⁻¹ * iK K N l * a') * u := by group
  simp only [wt, hη.lev u hu p.2 hp.2 a', e, Units.val_mul, (hφ.2.2 u hu _).1]

end ArtinGaloisProofs.OmegaLeibnizDecay
