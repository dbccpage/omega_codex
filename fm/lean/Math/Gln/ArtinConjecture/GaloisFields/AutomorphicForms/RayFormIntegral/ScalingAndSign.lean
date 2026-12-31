import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.AlternatingSumIdentity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.SummedIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

section asm
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem kernelIntegral_kernelTerm (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) (x x' : X.H) (u : Fin X.q' → X.H) (v' v : X.δ → ℂ) (r : ℝ) :
    rayIntegrand X b φ a a' e' x x' u v' v r = ∑' l : GL (Fin N) K, φ (a⁻¹ * iK K N l * a').val *
      cexp (-∑ σ : X.Φ, (X.u x (r • x') l σ * l.val.map σ.1).trace) *
      DifferentialDeterminant X x (r • x') l b e' x' (fun j => r • u j) * (v' ⬝ᵥ X.Q x (r • x') l *ᵥ v) := rfl

theorem Bk_smul_eq_pow_mul (x y : X.H) (l : GL (Fin N) K) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H)
    (y₀ : X.H) (g : Fin X.q' → X.H) (r : ℝ) :
    DifferentialDeterminant X x y l b e' y₀ (fun j => r • g j) = (r : ℂ) ^ X.q' * DifferentialDeterminant X x y l b e' y₀ g := by
  set cs : Fin X.q ⊕ Fin X.q' ⊕ Unit → ℂ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => (r : ℂ)) fun _ => 1) with hcs
  have hrow : (Matrix.of fun i j => dd X x y l (wS X e' y₀ (fun j => r • g j) (b i)) j) =
      Matrix.of fun i j => cs (b i) * (Matrix.of fun i j => dd X x y l (wS X e' y₀ g (b i)) j) i j := by
    ext i j
    simp only [Matrix.of_apply]
    rcases b i with j' | u | u₀
    · simp [cs, wS]
    · have := congrFun ((duSndLinearMap X x y l).map_smul r (g u)) j
      simp only [duSndLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Complex.real_smul] at this
      simp only [cs, wS, Sum.elim_inr, Sum.elim_inl]
      exact this
    · simp [cs, wS]
  unfold DifferentialDeterminant
  rw [hrow, Matrix.det_mul_column]
  congr 1
  rw [← Equiv.prod_comp b.symm (fun i => cs (b i))]
  simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, cs, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul, mul_one]

theorem sumL_dot (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (e' : Fin X.q → X.H)
    (v' : X.δ → ℂ) :
    v' ⬝ᵥ ArtinGaloisProofs.OmegaSignIdentity.thetaPermutationSum X x y l β e' = ∑ σ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((Matrix.of fun i j => dd X x y l (CombinedFrameVectors X e' (σ (.inl i))) j).det *
        (v' ⬝ᵥ X.Q x y l *ᵥ β (fun j => (CombinedFrameVectors X e' (σ (.inr j))).2))) := by
  unfold ArtinGaloisProofs.OmegaSignIdentity.thetaPermutationSum
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_assoc]
  rfl

theorem eta_scale (η : X.ValuedDifferentialForm X.q) (hη : X.Closed false η) {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r)
    (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) : η (r • x) a v = ((r⁻¹) ^ X.q : ℝ) • η x a v := by
  have h := hη.scale r hr x hx a (fun i => r⁻¹ • v i)
  have e : (r • fun i => r⁻¹ • v i) = v := by
    funext i; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  rw [e] at h
  rw [h, (η x a).map_smul_univ (fun _ => r⁻¹) v]
  simp

theorem sign_fix {X X₀ : Setup K N} (h : Fix X X₀) {b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit}
    {b' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit} (hb : HEq b b') :
    Equiv.Perm.sign (cQ b X.b₀) = Equiv.Perm.sign (cQ b' X₀.b₀) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  have key : ∀ (Φ Φ' : Finset (K →+* ℂ)) (q q₁ q' q'₁ : ℕ) (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ ↥Φ × Fin N × Fin N)
      (b₀' : Unit ⊕ Fin q'₁ ⊕ Fin q₁ ≃ ↥Φ' × Fin N × Fin N)
      (c : ↥Φ × Fin N × Fin N ≃ Fin q ⊕ Fin q' ⊕ Unit) (c' : ↥Φ' × Fin N × Fin N ≃ Fin q₁ ⊕ Fin q'₁ ⊕ Unit),
      Φ = Φ' → q = q₁ → q' = q'₁ → HEq b₀ b₀' → HEq c c' → Equiv.Perm.sign (cQ c b₀) = Equiv.Perm.sign (cQ c' b₀') := by
    intro Φ Φ' q q₁ q' q'₁ b₀ b₀' c c' e1 e2 e3 e4 e5
    subst e1 e2 e3
    rw [eq_of_heq e4, eq_of_heq e5]
  exact key _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 hb

end asm
end ArtinGaloisProofs.RayFormEdgeVectors
