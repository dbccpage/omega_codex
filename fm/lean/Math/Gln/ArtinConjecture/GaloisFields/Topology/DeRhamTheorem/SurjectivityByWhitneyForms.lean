import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.FiniteDimensionality
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.KernelLiftsIdentity
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.LocallyFiniteSums
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.ExteriorDerivative
import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.Main
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.AcyclicHomotopy
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeRhamSurjectivity
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinGalois.DeRhamListComparison ArtinSoluble ArtinSoluble.L.Op ArtinGaloisProofs.WhitneyFormSplit

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem rho_mul (X : Setup K N) (g h : GL (Fin N) K) : X.ρ false (g * h) = X.ρ false g * X.ρ false h := by
  simp only [Setup.ρ, Bool.false_eq_true, if_false]
  exact ArtinGaloisProofs.CapProductCycle.tensorRep_mul X g h

theorem rho_one (X : Setup K N) : X.ρ false 1 = 1 := by
  simp only [Setup.ρ, Bool.false_eq_true, if_false]
  exact ArtinGaloisProofs.CapProductCycle.tensorRep_one X

def V (X : Setup K N) : GL (Fin N) K →* Matrix X.δ X.δ ℂ where
  toFun γ := (X.ρ false γ⁻¹)ᵀ
  map_one' := by rw [inv_one, rho_one, transpose_one]
  map_mul' g h := by rw [_root_.mul_inv_rev, rho_mul, transpose_mul]

theorem isCochain_of_invariant (X : Setup K N) {θ : Coc X} (h : IsInvariantCochain X θ) : IsComplexCochain (V X) X.U θ where
  nil := h.nil
  left γ s a := by
    show θ (s.map (γ * ·)) (iK K N γ * a) ᵥ* (X.ρ false γ⁻¹)ᵀ = θ s a
    rw [vecMul_transpose, h.left, mulVec_mulVec, ← rho_mul, inv_mul_cancel, rho_one, one_mulVec]
  right := h.right

theorem invariant_of_isCochain (X : Setup K N) {θ : Coc X} (h : IsComplexCochain (V X) X.U θ) : IsInvariantCochain X θ where
  nil := h.nil
  left γ s a := by
    have h1 := h.left γ s a
    change θ (s.map (γ * ·)) (iK K N γ * a) ᵥ* (X.ρ false γ⁻¹)ᵀ = θ s a at h1
    rw [vecMul_transpose] at h1
    rw [← h1, mulVec_mulVec, ← rho_mul, mul_inv_cancel, rho_one, one_mulVec]
  right := h.right

theorem whitneyForm_equivariant {X : Setup K N}
    {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
    {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ) {θ : Coc X} (hθ : IsInvariantCochain X θ)
    (γ : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    WhitneyFormOfCochain Wh φ θ (Equiv.refl X.δ) (X.act γ x) (iK K N γ * a) (fun i => X.act γ (v i)) =
      X.ρ false γ *ᵥ WhitneyFormOfCochain Wh φ θ (Equiv.refl X.δ) x a v := by
  rw [W_apply hO hP θ _ _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hx), W_apply hO hP θ _ a hx]
  let eγ : (Fin (X.q + 1) → GL (Fin N) K) ≃ (Fin (X.q + 1) → GL (Fin N) K) :=
    Equiv.piCongrRight fun _ => Equiv.mulLeft γ
  rw [← finsum_comp_equiv eγ]
  have key : ∀ t, Wh (fa φ (iK K N γ * a)) X.q (eγ t) (X.act γ x) (fun i => X.act γ (v i)) =
      Wh (fa φ a) X.q t x v := fun t =>
    hO.nat a _ (hermitianActionCLM X γ) (γ * ·) (fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hy) (fun g y hy => hP.eqv γ g y hy a)
      X.q t x hx v
  have hc : ∀ t, cf θ (Equiv.refl X.δ) (eγ t) (iK K N γ * a) = X.ρ false γ *ᵥ cf θ (Equiv.refl X.δ) t a := fun t => by
    show θ (List.ofFn fun j => γ * t j) (iK K N γ * a) = X.ρ false γ *ᵥ θ (List.ofFn t) a
    rw [show (List.ofFn fun j => γ * t j) = (List.ofFn t).map (γ * ·) by rw [List.map_ofFn]; rfl, hθ.left]
  simp only [key, hc, ← Matrix.mulVec_smul]
  refine (((X.ρ false γ).mulVecLin.toAddMonoidHom).map_finsum ?_).symm
  exact (fin_supp hO hP a hx X.q).subset fun t ht h => ht (by show Wh (fa φ a) X.q t x v • _ = 0; rw [h]; simp)

theorem deRham_surjective : DeRhamSurjectiveAllDegrees := by
  unfold DeRhamSurjectiveAllDegrees
  intro K _ _ N X hS θ hθ hc hdeg
  obtain ⟨φ, hP⟩ := ArtinGalois.WhitneyFormsOnLists.equivariantPartitionOfUnityExists_holds K N X hS
  obtain ⟨Wh, hO⟩ := exists_isWhitneyFormSystem whitneyFormProperties_holds hP
  refine ⟨WhitneyFormOfCochain Wh φ θ (Equiv.refl X.δ), ⟨fun a => (W_smooth_d hO hP locallyFiniteFormSums_holds θ _ a).1,
    fun g x hx a v => whitneyForm_equivariant hO hP hθ g hx a v, fun u hu x _ a => W_lev hP θ _ hθ.right hu x a,
    fun r hr x hx a v => W_scale hO hP θ _ r hr hx a v, fun x hx a v i hv => W_basic hO hP θ _ hx a v i hv,
    fun a x hx => W_closed hO hP locallyFiniteFormSums_holds θ _ hc a hx⟩, ?_⟩
  obtain ⟨β, hβ, hβc⟩ := ArtinGalois.WhitneyFormsOnLists.htpyAlg_holds K N X.δ (V X) X.U (kern Wh φ) X.q (isIdentityLiftKernel_kern hO hP) θ
    (isCochain_of_invariant X hθ) hc hdeg
  refine ⟨β, invariant_of_isCochain X hβ, ?_⟩
  rw [hβc]
  funext s a j
  have h := integral_whitneyForm_eq_kernel_op hO hP θ (Equiv.refl X.δ) hdeg s a j
  simp only [Equiv.refl_symm, Equiv.refl_apply] at h
  simp only [Pi.sub_apply, h]

end ArtinGaloisProofs.DeRhamSurjectivity
