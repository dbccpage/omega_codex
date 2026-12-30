import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.ScalingAndSign
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

section fin
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def RaySeriesTerm (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) (x : X.H) (v' : X.δ → ℂ) (z : X.Z) (r : ℝ) (τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q))
    (l : GL (Fin N) K) : ℂ :=
  φ (a⁻¹ * iK K N l * z.2.out).val * cexp (-∑ σ : X.Φ, (X.u x (r • z.1) l σ * l.val.map σ.1).trace) *
    DifferentialDeterminant X x (r • z.1) l b e' z.1 (fun j => r • X.e (X.b₀ (τ (.inr (.inl j))))) *
    (v' ⬝ᵥ X.Q x (r • z.1) l *ᵥ η z.1 z.2.out (fun i => X.e (X.b₀ (τ (.inr (.inr i))))))

end fin

theorem rayPt : RayPt := by
  intro hH K _ _ N X₀ b₀'
  refine ⟨Equiv.Perm.sign (cQ b₀' X₀.b₀), ?_⟩
  intro X b hfix hb φ η hη hφ a e' x hx v' z hz r hr
  rw [← sign_fix hfix hb]
  have hP : PullbackHasSum := hH.2.2.2.2.1
  obtain ⟨⟨P, hPol⟩, hP2⟩ := hP K N X
  have hrz : r • z.1 ∈ X.cone := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hz
  have hK : ∀ τ, Summable (RaySeriesTerm X b φ η a e' x v' z r τ) := fun τ =>
    (((hP2 P φ a z.2.out v' (η z.1 z.2.out (fun i => X.e (X.b₀ (τ (.inr (.inr i)))))) hPol hφ).2 x hx (r • z.1)
      hrz).2 (fun i => wS X e' z.1 (fun j => r • X.e (X.b₀ (τ (.inr (.inl j))))) (b i))).summable
  have hker : ∀ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
      rayIntegrand X b φ a z.2.out e' x z.1 (fun i => X.e (X.b₀ (τ (.inr (.inl i))))) v'
        (η z.1 z.2.out fun i => X.e (X.b₀ (τ (.inr (.inr i))))) r = ∑' l, RaySeriesTerm X b φ η a e' x v' z r τ l := fun τ => rfl
  simp only [hker]
  have hL : ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      X.dlog z.1 (X.e (X.b₀ (τ (.inl ())))) * ∑' l, RaySeriesTerm X b φ η a e' x v' z r τ l =
      ∑' l, ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        X.dlog z.1 (X.e (X.b₀ (τ (.inl ())))) * RaySeriesTerm X b φ η a e' x v' z r τ l := by
    rw [Summable.tsum_finsetSum fun τ _ => (hK τ).mul_left _]
    simp only [tsum_mul_left]
  rw [hL]
  have hR : omI X φ η x a e' (r • z.1, z.2) ⬝ᵥ v' = (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      ∑' l, φ (a⁻¹ * iK K N l * z.2.out).val * ArtinGaloisProofs.OmegaSignIdentity.ex X x (r • z.1) l *
        (v' ⬝ᵥ ArtinGaloisProofs.OmegaSignIdentity.thetaPermutationSum X x (r • z.1) l (η (r • z.1) z.2.out) e') := by
    rw [ArtinGaloisProofs.OmegaSignIdentity.omI_eq]
    dsimp only
    rw [smul_dotProduct, dotProduct_comm, ArtinGaloisProofs.OmegaSignIdentity.dot_tsum X v' _
      (ArtinGaloisProofs.OmegaSignIdentity.summable_theta_kernel_terms X hP hx hrz a z.2.out φ hφ (η (r • z.1) z.2.out) e')]
    simp only [dotProduct_smul, smul_eq_mul, ArtinGaloisProofs.OmegaSignIdentity.cO]
  rw [hR]
  simp only [← tsum_mul_left]
  congr 1
  funext l
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc := core X η hη hz z.2.out x (r • z.1) l b e' v'
  simp only [PairedFormValue] at hc
  set cl : ℂ := φ (a⁻¹ * iK K N l * z.2.out).val * ArtinGaloisProofs.OmegaSignIdentity.ex X x (r • z.1) l with hcl
  have e1 : ∀ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      X.dlog z.1 (X.e (X.b₀ (τ (.inl ())))) * RaySeriesTerm X b φ η a e' x v' z r τ l =
      (cl * (r : ℂ) ^ X.q') * (((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog z.1 (fb X (τ (.inl ()))) *
        (DifferentialDeterminant X x (r • z.1) l b e' z.1 (fun u => fb X (τ (.inr (.inl u)))) *
          (v' ⬝ᵥ X.Q x (r • z.1) l *ᵥ η z.1 z.2.out (fun j => fb X (τ (.inr (.inr j))))))) := by
    intro τ
    unfold RaySeriesTerm
    rw [Bk_smul_eq_pow_mul]
    simp only [hcl, ArtinGaloisProofs.OmegaSignIdentity.ex, fb]
    ring
  rw [Finset.sum_congr rfl fun τ _ => e1 τ, ← Finset.mul_sum, mul_left_comm, hc]
  have e2 : v' ⬝ᵥ ArtinGaloisProofs.OmegaSignIdentity.thetaPermutationSum X x (r • z.1) l (η (r • z.1) z.2.out) e' = ((r : ℂ)⁻¹) ^ X.q *
      ∑ σ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Matrix.of fun i j => dd X x (r • z.1) l (CombinedFrameVectors X e' (σ (.inl i))) j).det *
          (v' ⬝ᵥ X.Q x (r • z.1) l *ᵥ η z.1 z.2.out (fun j => (CombinedFrameVectors X e' (σ (.inr j))).2))) := by
    rw [sumL_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eta_scale X η hη hz hr, Matrix.mulVec_smul, dotProduct_smul, Complex.real_smul]
    push_cast; ring
  rw [e2, inv_pow]
  push_cast
  field_simp
  try ring
