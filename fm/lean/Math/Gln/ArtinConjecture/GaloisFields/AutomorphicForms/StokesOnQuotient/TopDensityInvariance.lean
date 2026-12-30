import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.TopPairingMultilinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.DualPairingInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

def DetAct : Prop := ForallSetups fun K _ _ N X => ∀ g : GL (Fin N) K,
  ((LinearMap.det (congruenceActionLinearMap X g) : ℝ) : ℂ) = ((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) ^ ((N : ℂ) / 2)

theorem alt_det {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis ι ℝ M) (Ω : MultilinearMap ℝ (fun _ : ι => M) ℂ) (L : M →ₗ[ℝ] M) :
    ∑ τ : Equiv.Perm ι, ((Equiv.Perm.sign τ : ℤ) : ℂ) * Ω (fun j => L (b (τ j))) =
      ((LinearMap.det L : ℝ) : ℂ) * ∑ τ : Equiv.Perm ι, ((Equiv.Perm.sign τ : ℤ) : ℂ) * Ω (fun j => b (τ j)) := by
  set f := MultilinearMap.alternatization Ω
  have hf : ∀ v : ι → M, f v = ∑ τ : Equiv.Perm ι, ((Equiv.Perm.sign τ : ℤ) : ℂ) * Ω (fun j => v (τ j)) := by
    intro v
    rw [MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  have key : f (L ∘ b) = ((LinearMap.det L : ℝ) : ℂ) * f b := by
    have hre := (LinearMap.compAlternatingMap Complex.reLm f).eq_smul_basis_det b
    have him := (LinearMap.compAlternatingMap Complex.imLm f).eq_smul_basis_det b
    have h1 := congrArg (fun F => F (L ∘ b)) hre
    have h2 := congrArg (fun F => F (L ∘ b)) him
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self,
      smul_eq_mul, mul_one] at h1 h2
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      simpa [mul_comm] using h1
    · rw [Complex.im_ofReal_mul]
      simpa [mul_comm] using h2
  rw [hf, hf] at key
  simpa only [Function.comp_apply] using key

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem linearIndependent_top_degree_vectors : LinearIndependent ℝ (fun j : Unit ⊕ Fin X.q' ⊕ Fin X.q => X.e (X.b₀ j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrFun (congrFun (congrFun hc (X.b₀ j).1) (X.b₀ j).2.1) (X.b₀ j).2.2
  simpa [Setup.e, Finset.sum_apply, X.b₀.injective.eq_iff, eq_comm] using this

def TopDegreeBasis : Module.Basis (Unit ⊕ Fin X.q' ⊕ Fin X.q) ℝ X.H :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_top_degree_vectors X) (by rw [finrank_H]; simp [Fintype.card_sum]; ring)

theorem topDegreeBasis_apply (j : Unit ⊕ Fin X.q' ⊕ Fin X.q) : TopDegreeBasis X j = X.e (X.b₀ j) := by
  simp [TopDegreeBasis]

theorem top_eq (y : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.top y α β = ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        topPairingMultilinear X (dlogDetLinearMap X y) α β (fun j => TopDegreeBasis X (τ j)) := by
  unfold Setup.top
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [topPairingMultilinear_apply, topDegreeBasis_apply]
  show _ = _ * (X.dlog y _ * _)
  ring

end

theorem topInv_of_detAct (hD : DetAct) : TopInv := by
  intro K _ _ N X α γ hα hγ g x hx a
  have hΩ : ∀ v : Unit ⊕ Fin X.q' ⊕ Fin X.q → X.H,
      topPairingMultilinear X (dlogDetLinearMap X (X.act g x)) (α (X.act g x) (iK K N g * a)) (γ (X.act g x) (iK K N g * a))
        (fun j => congruenceActionLinearMap X g (v j)) = topPairingMultilinear X (dlogDetLinearMap X x) (α x a) (γ x a) v := by
    intro v
    simp only [topPairingMultilinear_apply]
    show X.dlog (X.act g x) (X.act g (v _)) * (α _ _ (fun i => X.act g (v _)) ⬝ᵥ γ _ _ (fun i => X.act g (v _))) =
      X.dlog x (v _) * _
    rw [dlog_act, hα.eqv g x hx a, hγ.eqv g x hx a, rho_dot]
  rw [top_eq, top_eq]
  have hs := alt_det (TopDegreeBasis X) (topPairingMultilinear X (dlogDetLinearMap X (X.act g x)) (α (X.act g x) (iK K N g * a)) (γ (X.act g x) (iK K N g * a)))
    (congruenceActionLinearMap X g)
  simp only [hΩ] at hs
  rw [hs, ← hD K N X g]
  ring

theorem stokes_quotient_of_det_act (hD : DetAct) (hC : Cpt) : StY := stokes_quotient_of_top_invariance (topInv_of_detAct hD) hC

end ArtinGaloisProofs.SlabStokes
