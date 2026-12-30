import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.Reduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaValueEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
open ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false

section gen
variable {M M' V : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M'] [AddCommGroup V] [Module ℝ V]

def alternatingTsum {ι L : Type} [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] [T2Space V]
    (S : L → M [⋀^ι]→ₗ[ℝ] V) (hS : ∀ w, Summable fun l => S l w) : M [⋀^ι]→ₗ[ℝ] V :=
  { tsumML (fun l => (S l).toMultilinearMap) hS with
    map_eq_zero_of_eq' := fun w i j h hij => by
      show ∑' l, (S l) w = 0
      simp only [(S _).map_eq_zero_of_eq w h hij, tsum_zero] }

lemma alternatingTsum_apply {ι L : Type} [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] [T2Space V]
    (S : L → M [⋀^ι]→ₗ[ℝ] V) (hS : ∀ w, Summable fun l => S l w) (w : ι → M) : alternatingTsum S hS w = ∑' l, S l w := rfl

lemma alt_zero {ι : Type} [Fintype ι] [DecidableEq ι] (F : MultilinearMap ℝ (fun _ : ι => M) V) (r : M)
    (hF : ∀ w : ι → M, ∀ j, w j = r → F w = 0) (w : ι → M) (j : ι) (hw : w j = r) :
    MultilinearMap.alternatization F w = 0 := by
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, hF _ (σ.symm j) (by simp [hw]), smul_zero]

lemma elim_overwriteOn {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (c : ι → M) (f : M' → M) (v : κ → M') (k : κ) (a : M') :
    Sum.elim c (fun k' => f (Function.update v k a k')) = Function.update (Sum.elim c fun k' => f (v k')) (.inr k) (f a) := by
  rw [← Sum.elim_update_right]
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [h]

lemma elim_updateFactorLinear {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (c : κ → M) (f : M' → M) (v : ι → M') (k : ι) (a : M') :
    Sum.elim (fun k' => f (Function.update v k a k')) c = Function.update (Sum.elim (fun k' => f (v k')) c) (.inl k) (f a) := by
  rw [← Sum.elim_update_left]
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [h]

def insertRight {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A : M [⋀^(ι ⊕ κ)]→ₗ[ℝ] V) (c : ι → M) (f : M' →ₗ[ℝ] M) :
    M' [⋀^κ]→ₗ[ℝ] V where
  toFun v := A (Sum.elim c fun k => f (v k))
  map_update_add' v k a b := by
    simp only [elim_overwriteOn c f, map_add, A.map_update_add]
  map_update_smul' v k r a := by
    simp only [elim_overwriteOn c f, map_smul, A.map_update_smul]
  map_eq_zero_of_eq' v i j h hij :=
    A.map_eq_zero_of_eq _ (show Sum.elim c (fun k => f (v k)) (.inr i) = Sum.elim c (fun k => f (v k)) (.inr j) by
      simp [h]) (fun e => hij (Sum.inr_injective e))

lemma insertRight_apply {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A : M [⋀^(ι ⊕ κ)]→ₗ[ℝ] V) (c : ι → M) (f : M' →ₗ[ℝ] M)
    (v : κ → M') : insertRight A c f v = A (Sum.elim c fun k => f (v k)) := rfl

def insertLeft {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A : M [⋀^(ι ⊕ κ)]→ₗ[ℝ] V) (c : κ → M) (f : M' →ₗ[ℝ] M) :
    M' [⋀^ι]→ₗ[ℝ] V where
  toFun v := A (Sum.elim (fun k => f (v k)) c)
  map_update_add' v k a b := by
    simp only [elim_updateFactorLinear c f, map_add, A.map_update_add]
  map_update_smul' v k r a := by
    simp only [elim_updateFactorLinear c f, map_smul, A.map_update_smul]
  map_eq_zero_of_eq' v i j h hij :=
    A.map_eq_zero_of_eq _ (show Sum.elim (fun k => f (v k)) c (.inl i) = Sum.elim (fun k => f (v k)) c (.inl j) by
      simp [h]) (fun e => hij (Sum.inl_injective e))

lemma insertLeft_apply {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (A : M [⋀^(ι ⊕ κ)]→ₗ[ℝ] V) (c : κ → M) (f : M' →ₗ[ℝ] M)
    (v : ι → M') : insertLeft A c f v = A (Sum.elim (fun k => f (v k)) c) := rfl

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ThetaTermMultilinear (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : X.ι ⊕ Fin X.q => X.H × X.H) (X.δ → ℂ) :=
  multilinearProd (smulB X) (((Matrix.detRowAlternating (R := ℂ) (n := X.ι)).toMultilinearMap.restrictScalars ℝ).compLinearMap
      fun _ => duRowLinearMap X x y l)
    (((X.Q x y l).mulVecLin.restrictScalars ℝ).compMultilinearMap
      (β.toAlternatingMap.toMultilinearMap.compLinearMap fun _ => LinearMap.snd ℝ X.H X.H))

lemma Fl_eq_det_smul_mulVec (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    ThetaTermMultilinear X x y l β w = (Matrix.of fun i j : X.ι => X.du x y l (w (.inl i)) j.1 j.2.1 j.2.2).det •
      (X.Q x y l *ᵥ β fun i => (w (.inr i)).2) := by
  simp only [ThetaTermMultilinear, multilinearProd_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
    LinearMap.compMultilinearMap_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, LinearMap.snd_apply]
  rfl

def ThetaTermAlternation (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    (X.H × X.H) [⋀^(X.ι ⊕ Fin X.q)]→ₗ[ℝ] (X.δ → ℂ) :=
  MultilinearMap.alternatization (ThetaTermMultilinear X x y l β)

lemma Al_eq_sum_sign_smul_Fl (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : X.ι ⊕ Fin X.q → X.H × X.H) : ThetaTermAlternation X x y l β w =
      ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) • ThetaTermMultilinear X x y l β (fun j => w (τ j)) := by
  simp only [ThetaTermAlternation, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

def gv (v : Fin X.q → X.H) : X.ι ⊕ Fin X.q → X.H × X.H := Sum.elim (fun i => ((0 : X.H), X.e i)) fun i => (v i, (0 : X.H))

def sc (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (l : GL (Fin N) K) : ℂ :=
  φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace)

def cO : ℂ := (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹

lemma omI_eq (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (z : X.Z) :
    omI X φ η x a v z = cO X • ∑' l, sc X φ a z.2.out x z.1 l • ThetaTermAlternation X x z.1 l (η z.1 z.2.out) (gv X v) := by
  simp only [omI, cO, sc]
  congr 1
  refine tsum_congr fun l => ?_
  congr 1
  rw [Al_eq_sum_sign_smul_Fl]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fl_eq_det_smul_mulVec, mul_smul]
  rfl

end ArtinGaloisProofs.AlternatingMapIntegrals
