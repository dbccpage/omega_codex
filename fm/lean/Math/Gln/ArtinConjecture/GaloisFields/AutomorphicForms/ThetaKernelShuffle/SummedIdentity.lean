import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.TermIdentity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.OmegaSignIdentity
open ArtinGalois.Z ArtinGaloisProofs.KernelOperatorEquivariance

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem summable_dot {L : Type} (c : X.δ → ℂ) (f : L → X.δ → ℂ) (hf : Summable f) :
    Summable fun l => c ⬝ᵥ f l := by
  simp only [dotProduct]
  exact summable_sum fun i _ => (Pi.summable.1 hf i).mul_left (c i)

theorem dot_tsum {L : Type} (c : X.δ → ℂ) (f : L → X.δ → ℂ) (hf : Summable f) :
    c ⬝ᵥ ∑' l, f l = ∑' l, c ⬝ᵥ f l := by
  simp only [dotProduct]
  rw [Summable.tsum_finsetSum fun i _ => (Pi.summable.1 hf i).mul_left (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.tsum_apply hf, tsum_mul_left]

theorem topF_tsum {L : Type} (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (f : L → (Fin X.q → X.H) → X.δ → ℂ) (hf : ∀ v, Summable fun l => f l v) :
    topPairingFun X x α (fun v => ∑' l, f l v) = ∑' l, topPairingFun X x α (f l) := by
  unfold topPairingFun
  rw [tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum fun ρ _ => ?_]
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    dsimp only
    rw [dot_tsum X _ _ (hf _), tsum_mul_left]
  · exact (summable_dot X _ _ (hf _)).mul_left _

theorem summable_theta_kernel_terms (hP : PullbackHasSum) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (v : Fin X.q → X.H) :
    Summable fun l => (φ (a⁻¹ * iK K N l * a').val * ex X x x' l) • thetaPermutationSum X x x' l β v := by
  obtain ⟨⟨P, hPol⟩, hP2⟩ := hP K N X
  refine Pi.summable.2 fun b => ?_
  simp only [thetaPermutationSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine summable_sum fun τ _ => ?_
  have h := (((hP2 P φ a a' (Pi.single b 1) (β fun i => (Sum.elim (fun i => ((0 : X.H), X.e i))
    (fun i => (v i, (0 : X.H))) (τ (.inr i))).2) hPol hφ).2 x hx x' hx').2
    (fun i => Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) (τ (.inl i)))).summable
  refine (h.mul_left ((Equiv.Perm.sign τ : ℤ) : ℂ)).congr fun l => ?_
  simp only [single_dotProduct, one_mul, ex]
  ring

theorem lsum (hP : PullbackHasSum) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    ∑' l, φ (a⁻¹ * iK K N l * a').val * X.ker x x' l α β = ((setupShuffleSign X : ℤ) : ℂ) *
      topPairingFun X x α (fun v => cO X • ∑' l, (φ (a⁻¹ * iK K N l * a').val * ex X x x' l) • thetaPermutationSum X x x' l β v) := by
  rw [topPairingFun_smul, topF_tsum X x α _ (summable_theta_kernel_terms X hP hx hx' a a' φ hφ β), ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext l
  rw [ker_eq, topPairingFun_smul, topPairingFun_smul]
  ring

end X
end ArtinGaloisProofs.OmegaSignIdentity
