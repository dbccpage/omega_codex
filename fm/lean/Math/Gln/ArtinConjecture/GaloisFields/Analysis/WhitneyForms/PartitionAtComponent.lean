import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WhitneyForms
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Statement
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.OnLists
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble

section gen
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Wh : ∀ n : ℕ, (Fin (n + 1) → ι) → E → E [⋀^Fin n]→L[ℝ] ℝ}
  {φ : ι → E → ℝ} {s : Set E}

theorem loc_fin (hW : ∀ n t, ∀ x ∈ s, Wh n t x ≠ 0 → ∀ i, ∀ V ∈ nhds x, ∃ y ∈ V, φ (t i) y ≠ 0) (hs : IsOpen s)
    (hl : ∀ x ∈ s, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y ≠ 0}.Finite) {x : E} (hx : x ∈ s) :
    ∃ U ∈ nhds x, ∃ S : Finset ι, ∀ n t, ∀ y ∈ U, Wh n t y ≠ 0 → ∀ i, t i ∈ S := by
  obtain ⟨V, hV, hf⟩ := hl x hx
  refine ⟨interior V ∩ s, Filter.inter_mem (interior_mem_nhds.2 hV) (hs.mem_nhds hx), hf.toFinset, ?_⟩
  intro n t y hy hne i
  rw [Set.Finite.mem_toFinset]
  exact hW n t y hy.2 hne i V (mem_interior_iff_mem_nhds.1 hy.1)

theorem cpt_fin (hW : ∀ n t, ∀ x ∈ s, Wh n t x ≠ 0 → ∀ i, ∀ V ∈ nhds x, ∃ y ∈ V, φ (t i) y ≠ 0) (hs : IsOpen s)
    (hl : ∀ x ∈ s, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y ≠ 0}.Finite) {C : Set E} (hC : IsCompact C) (hCs : C ⊆ s) :
    ∃ S : Finset ι, ∀ n t, ∀ y ∈ C, Wh n t y ≠ 0 → ∀ i, t i ∈ S := by
  choose! U hU S hS using fun x (hx : x ∈ C) => loc_fin hW hs hl (hCs hx)
  obtain ⟨T, hTC, hcov⟩ := hC.elim_nhds_subcover U hU
  refine ⟨T.biUnion S, fun n t y hy hne i => ?_⟩
  obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.1 (hcov hy)
  exact Finset.mem_biUnion.2 ⟨x, hxT, hS x (hTC x hxT) n t y hyx hne i⟩

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

def fa (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) (a : FiniteAdelicGeneralLinear₂ K N) : GL (Fin N) K → X.H → ℝ := fun g x => φ g x a

theorem good {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (h : EquivariantPartitionOfUnity₂ X φ) (a : FiniteAdelicGeneralLinear₂ K N) : Good X.cone (fa φ a) :=
  ⟨fun g => h.smooth g a, fun x hx => h.locfin x hx a, fun x hx => h.sum x hx a⟩

theorem smul_cone {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : r • x ∈ X.cone := fun σ => by
  rw [show (r • x) σ = r • x σ + (0 : ℝ) • x σ by simp, ArtinGaloisProofs.DeRhamCocycleStokes.hermitianMatrix_smul_add_smul, zero_smul, add_zero]
  exact (hx σ).smul hr

def hermitianActionCLM (X : Setup K N) (g : GL (Fin N) K) : X.H →L[ℝ] X.H := LinearMap.toContinuousLinearMap (ArtinGaloisProofs.HeckeTermCochains.hermitianActionLinearMap X g)

theorem hermitianActionCLM_apply (g : GL (Fin N) K) (x : X.H) : hermitianActionCLM X g x = X.act g x := rfl

theorem euler {f : X.H → ℝ} (hf : ContDiffOn ℝ ∞ f X.cone) (hs : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, f (r • x) = f x)
    {x : X.H} (hx : x ∈ X.cone) : fderiv ℝ f x x = 0 := by
  have hd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)
  have hx1 : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hf1 : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by rw [one_smul]; exact hd.hasFDerivAt
  have h1 := hf1.comp_hasDerivAt (1 : ℝ) hx1
  have h0 : HasDerivAt (fun r : ℝ => f (r • x)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (f x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr using hs r hr x hx
  exact h1.unique h0

structure IsWhitneyFormSystem (Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ)
    (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) : Prop where
  smooth : ∀ a n t, ContDiffOn ℝ ∞ (Wh (fa φ a) n t) X.cone
  supp : ∀ a n t, ∀ x ∈ X.cone, Wh (fa φ a) n t x ≠ 0 → ∀ i, ∀ V ∈ nhds x, ∃ y ∈ V, fa φ a (t i) y ≠ 0
  deg0 : ∀ a t, ∀ x ∈ X.cone, ∀ v, Wh (fa φ a) 0 t x v = fa φ a (t 0) x
  d : ∀ a n t, ∀ x ∈ X.cone, ∀ v, extDeriv (Wh (fa φ a) n t) x v =
    ∑ᶠ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * Wh (fa φ a) (n + 1) (Fin.insertNth k g t) x v
  basic : ∀ a n t, ∀ x ∈ X.cone, ∀ v i, v i = x → Wh (fa φ a) n t x v = 0
  nat : ∀ a a' (A : X.H →L[ℝ] X.H) (π : GL (Fin N) K → GL (Fin N) K), (∀ x ∈ X.cone, A x ∈ X.cone) →
    (∀ g, ∀ x ∈ X.cone, φ (π g) (A x) a' = φ g x a) →
    ∀ n t, ∀ x ∈ X.cone, ∀ v, Wh (fa φ a') n (π ∘ t) (A x) (fun i => A (v i)) = Wh (fa φ a) n t x v

theorem exists_isWhitneyFormSystem (hW : WhF) {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (h : EquivariantPartitionOfUnity₂ X φ) :
    ∃ Wh, IsWhitneyFormSystem Wh φ := by
  obtain ⟨Wh, h1, h2⟩ := hW X.H (GL (Fin N) K)
  have ho := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  refine ⟨Wh, fun a => (h1 _ ho _ (good h a)).1, fun a => (h1 _ ho _ (good h a)).2.1,
    fun a => (h1 _ ho _ (good h a)).2.2.1, fun a => (h1 _ ho _ (good h a)).2.2.2.1, fun a => ?_,
    fun a a' A π hA hπ => h2 _ ho _ _ (good h a) (good h a') A π hA hπ⟩
  exact (h1 _ ho _ (good h a)).2.2.2.2 fun g x hx =>
    euler (h.smooth g a) (fun r hr y hy => h.scale r hr g y hy a) hx

end ArtinGaloisProofs.WhitneyFormSplit
