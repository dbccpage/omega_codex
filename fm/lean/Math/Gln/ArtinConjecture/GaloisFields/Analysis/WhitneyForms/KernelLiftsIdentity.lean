import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.KernelChainMap
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble ArtinSoluble.L.Op

theorem isIdentityLiftKernel_kern {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}
    {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
    {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ) : IsIdentityLiftKernel X.U (kern Wh φ) where
  fin s a := kern_fin hO hP s a
  len s t a h := kern_len h
  inv γ s t a := kern_inv hO hP γ s t a
  lev u hu s t a := kern_lev hP hu s t a
  aug x a := kern_aug hO hP x a
  chain δ _ _ θ h0 := kern_chain hO hP δ θ h0

theorem whitneyOf_of (hW : WhF) (hL : LocallyFiniteFormSums) : ArtinGalois.WhitneyFormsOnLists.WhitneyOf := by
  unfold ArtinGalois.WhitneyFormsOnLists.WhitneyOf
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM _ φ hP
  obtain ⟨Wh, hO⟩ := exists_isWhitneyFormSystem hW hP
  refine ⟨kern Wh φ, fun η => WhitneyFormOfCochain Wh φ η eq, isIdentityLiftKernel_kern hO hP, fun η hη hc hdeg => ⟨⟨⟨fun a => (W_smooth_d hO hP hL η eq a).1,
    fun g x hx a v => W_eqv hO hP hM hη g hx a v, fun u hu x _ a => W_lev hP η eq hη.right hu x a,
    fun r hr x hx a v => W_scale hO hP η eq r hr hx a v, fun x hx a v i hv => W_basic hO hP η eq hx a v i hv⟩,
    fun a x hx => W_closed hO hP hL η eq hc a hx⟩, fun s a j => integral_whitneyForm_eq_kernel_op hO hP η eq hdeg s a j⟩⟩

end ArtinGaloisProofs.WhitneyFormSplit
