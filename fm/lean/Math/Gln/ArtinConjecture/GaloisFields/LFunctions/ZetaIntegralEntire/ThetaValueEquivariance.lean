import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.MultilinearProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ev (j : κ X) : X.H × X.H := Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (X.b₂ j)

def eqH : X.H ≃ₗ[ℝ] (X.ι → ℝ) where
  toFun x i := x i.1 i.2.1 i.2.2
  invFun f σ a b := f (σ, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def HermitianSpaceBasis : Module.Basis X.ι ℝ X.H := Module.Basis.ofEquivFun (eqH X)

lemma BH_apply_eq_e (i : X.ι) : HermitianSpaceBasis X i = X.e i := by
  funext σ a b
  simp only [HermitianSpaceBasis, Module.Basis.coe_ofEquivFun, eqH, LinearEquiv.coe_symm_mk, Setup.e]
  by_cases h : (σ, a, b) = i
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg h]

def HermitianPairBasis : Module.Basis (κ X) ℝ (X.H × X.H) := ((HermitianSpaceBasis X).prod (HermitianSpaceBasis X)).reindex X.b₂.symm

lemma Bk_apply_eq_ev (j : κ X) : HermitianPairBasis X j = ev X j := by
  simp only [HermitianPairBasis, Module.Basis.reindex_apply, Equiv.symm_symm, ev]
  rcases X.b₂ j with i | i
  · simp [Module.Basis.prod_apply, BH_apply_eq_e]
  · simp [Module.Basis.prod_apply, BH_apply_eq_e]

lemma summable_smd_of_isPol (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : κ X → X.H × X.H) : Summable fun l => dlogKernelSummand X φ a a' x x' α β l w :=
  ((((hP K N X).2 P φ a a' (α fun i => (w (.inr (.inl i))).1) (β fun i => (w (.inr (.inr (.inr i)))).2)
    hPol hφ).2 x hx x' hx').2 fun i => w (.inr (.inr (.inl i)))).summable.mul_left _

def ThetaValueTopForm (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    (X.H × X.H) [⋀^κ X]→ₗ[ℝ] ℂ :=
  MultilinearMap.alternatization (tsumML (fun l => smdMultilinear X φ a a' x x' α β l)
    fun w => by simpa only [smdMultilinear_apply] using summable_smd_of_isPol X hP hPol hφ a a' hx hx' α β w)

lemma thetaForm_apply₂ (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (w : κ X → X.H × X.H) : ThetaValueTopForm X hP hPol hφ a a' hx hx' α β w =
      ∑ τ : Equiv.Perm (κ X), ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∑' l, dlogKernelSummand X φ a a' x x' α β l (fun j => w (τ j)) := by
  simp only [ThetaValueTopForm, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, tsumML_apply, smdMultilinear_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

lemma thetaValue_eq (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    thv X P φ a a' x x' α β = ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      ThetaValueTopForm X hP hPol hφ a a' hx hx' α β (ev X) := by
  rw [thetaForm_apply₂, thv]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_assoc]
  congr 1
  exact ((((((hP K N X).2 P φ a a' _ _ hPol hφ).2 x hx x' hx').2 _).mul_left _).tsum_eq).symm

end ArtinGaloisProofs.ThetaIntegralHolomorphy

namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem thetaValue_mv2 (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) :
    thv X P φ a a' x x' α (η x' a') = ((LinearMap.det (actLinearMap₃ X g) : ℝ) : ℂ) *
      thv X P φ a (iK K N g * a' * u0) x (X.act g x') α (η (X.act g x') (iK K N g * a' * u0)) := by
  have hgx := act_cone X g hx'
  rw [thetaValue_eq X hP hPol hφ a a' hx hx', thetaValue_eq X hP hPol hφ a _ hx hgx]
  have hinv : ∀ w, ThetaValueTopForm X hP hPol hφ a (iK K N g * a' * u0) hx hgx α (η (X.act g x') (iK K N g * a' * u0))
      (fun j => LinearMap.prodMap LinearMap.id (actLinearMap₃ X g) (w j)) = ThetaValueTopForm X hP hPol hφ a a' hx hx' α (η x' a') w := fun w => by
    rw [thetaForm_apply₂, thetaForm_apply₂]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ∀ l, dlogKernelSummand X φ a (iK K N g * a' * u0) x (X.act g x') α (η (X.act g x') (iK K N g * a' * u0)) (l * g⁻¹)
        (fun j => LinearMap.prodMap LinearMap.id (actLinearMap₃ X g) (w (τ j))) = dlogKernelSummand X φ a a' x x' α (η x' a') l (fun j => w (τ j)) :=
      fun l => smd_right_equivariant X φ hφ a a' g hu0 hx hx' α hη l (fun j => w (τ j))
    rw [← (Equiv.mulRight g⁻¹).tsum_eq]
    simp only [Equiv.coe_mulRight, e]
  have hdet := alt_det (ThetaValueTopForm X hP hPol hφ a (iK K N g * a' * u0) hx hgx α (η (X.act g x') (iK K N g * a' * u0)))
    (HermitianPairBasis X) (LinearMap.prodMap LinearMap.id (actLinearMap₃ X g))
  have hB : (⇑(HermitianPairBasis X)) = ev X := funext (Bk_apply_eq_ev X)
  rw [hB, hinv] at hdet
  rw [hdet, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  ring

theorem thetaValue_mv1 (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (h : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    {η' : X.ValuedDifferentialForm X.q'} (hη' : X.Closed true η') (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    thv X P φ a a' x x' (η' x a) β = ((LinearMap.det (actLinearMap₃ X h) : ℝ) : ℂ) *
      thv X P φ (iK K N h * a * u0) a' (X.act h x) x' (η' (X.act h x) (iK K N h * a * u0)) β := by
  have hhx := act_cone X h hx
  rw [thetaValue_eq X hP hPol hφ a a' hx hx', thetaValue_eq X hP hPol hφ _ a' hhx hx']
  have hinv : ∀ w, ThetaValueTopForm X hP hPol hφ (iK K N h * a * u0) a' hhx hx' (η' (X.act h x) (iK K N h * a * u0)) β
      (fun j => LinearMap.prodMap (actLinearMap₃ X h) LinearMap.id (w j)) = ThetaValueTopForm X hP hPol hφ a a' hx hx' (η' x a) β w := fun w => by
    rw [thetaForm_apply₂, thetaForm_apply₂]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ∀ l, dlogKernelSummand X φ (iK K N h * a * u0) a' (X.act h x) x' (η' (X.act h x) (iK K N h * a * u0)) β (h * l)
        (fun j => LinearMap.prodMap (actLinearMap₃ X h) LinearMap.id (w (τ j))) = dlogKernelSummand X φ a a' x x' (η' x a) β l (fun j => w (τ j)) :=
      fun l => smd_left_equivariant X φ hφ a a' h hu0 hx hx' hη' β l (fun j => w (τ j))
    rw [← (Equiv.mulLeft h).tsum_eq]
    simp only [Equiv.coe_mulLeft, e]
  have hdet := alt_det (ThetaValueTopForm X hP hPol hφ (iK K N h * a * u0) a' hhx hx' (η' (X.act h x) (iK K N h * a * u0)) β)
    (HermitianPairBasis X) (LinearMap.prodMap (actLinearMap₃ X h) LinearMap.id)
  have hB : (⇑(HermitianPairBasis X)) = ev X := funext (Bk_apply_eq_ev X)
  rw [hB, hinv] at hdet
  rw [hdet, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  ring

end ArtinGaloisProofs.ThetaIntegralHolomorphy
