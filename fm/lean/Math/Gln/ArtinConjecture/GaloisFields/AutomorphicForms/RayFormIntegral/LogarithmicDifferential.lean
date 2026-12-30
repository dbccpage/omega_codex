import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.RayIntegrandReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.EulerPermutationSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.ShuffleSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

section alg
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hermitianMatrix_add_eq₂ (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; push_cast; ring

theorem hermitianMatrix_smul_ofReal₂ (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem hm_zero_eq_zero : hm (0 : Fin N → Fin N → ℝ) = 0 := by
  ext a b; simp [hm]

def dlogLinear (x : X.H) : X.H →ₗ[ℝ] ℂ where
  toFun := X.dlog x
  map_add' v w := by simp [Setup.dlog, hermitianMatrix_add_eq₂, Matrix.mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Setup.dlog, hermitianMatrix_smul_ofReal₂, Finset.mul_sum, Complex.real_smul]

def dd (x y : X.H) (l : GL (Fin N) K) (v : X.H × X.H) : X.ι → ℂ := fun j => X.du x y l v j.1 j.2.1 j.2.2

def duSndLinearMap (x y : X.H) (l : GL (Fin N) K) : X.H →ₗ[ℝ] (X.ι → ℂ) where
  toFun v := dd X x y l (0, v)
  map_add' v w := by
    funext j; simp [dd, Setup.du, hermitianMatrix_add_eq₂, hm_zero_eq_zero, Matrix.add_mul]
  map_smul' r v := by
    funext j; simp [dd, Setup.du, hermitianMatrix_smul_ofReal₂, hm_zero_eq_zero, Complex.real_smul]

theorem expand (x : X.H) :
    x = ∑ k : Unit ⊕ Fin X.q' ⊕ Fin X.q, (x (X.b₀ k).1 (X.b₀ k).2.1 (X.b₀ k).2.2) • X.e (X.b₀ k) := by
  rw [Equiv.sum_comp X.b₀ (fun i => (x i.1 i.2.1 i.2.2) • X.e i)]
  funext σ a c
  simp [Setup.e, Finset.sum_apply]

theorem dlog_self {x : X.H} (hx : x ∈ X.cone) : X.dlog x x = kk X := by
  unfold Setup.dlog kk
  have h : ∀ σ : X.Φ, ((hm (x σ))⁻¹ * hm (x σ)).trace = N := by
    intro σ
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hx σ).isUnit), Matrix.trace_one, Fintype.card_fin]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast; ring

theorem det_lin {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] (M : ι → ι → ℂ) (i₀ : ι) (c : T → ℂ)
    (r : T → ι → ℂ) :
    (Matrix.of (update M i₀ (∑ k, c k • r k))).det = ∑ k, c k * (Matrix.of (update M i₀ (r k))).det := by
  let Lm : (ι → ℂ) →ₗ[ℂ] ℂ := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap.toLinearMap M i₀
  have e : ∀ v, (Matrix.of (update M i₀ v)).det = Lm v := fun v => rfl
  simp only [e, map_sum, map_smul, smul_eq_mul]

def wS (e' : Fin X.q → X.H) (y₀ : X.H) (yU : Fin X.q' → X.H) : Fin X.q ⊕ Fin X.q' ⊕ Unit → X.H × X.H :=
  Sum.elim (fun j => (e' j, 0)) (Sum.elim (fun u => (0, yU u)) fun _ => (0, y₀))

def DifferentialDeterminant (x y : X.H) (l : GL (Fin N) K) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H)
    (y₀ : X.H) (yU : Fin X.q' → X.H) : ℂ :=
  (Matrix.of fun i j => dd X x y l (wS X e' y₀ yU (b i)) j).det

def PairedFormValue (η : X.ValuedDifferentialForm X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (l : GL (Fin N) K) (v' : X.δ → ℂ)
    (g : Fin X.q → X.H) : ℂ := v' ⬝ᵥ X.Q x y l *ᵥ η x' a' g

def fb (t : Unit ⊕ Fin X.q' ⊕ Fin X.q) : X.H := X.e (X.b₀ t)

def CombinedFrameVectors (e' : Fin X.q → X.H) : X.ι ⊕ Fin X.q → X.H × X.H := Sum.elim (fun i => (0, X.e i)) (fun i => (e' i, 0))

variable (x y : X.H) (l : GL (Fin N) K) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H)

theorem Bk_sum_smul_radial (yU : Fin X.q' → X.H) (T : Type) [Fintype T] (c : T → ℝ) (g : T → X.H) :
    DifferentialDeterminant X x y l b e' (∑ k, c k • g k) yU = ∑ k, (c k : ℂ) * DifferentialDeterminant X x y l b e' (g k) yU := by
  set i₀ := b.symm (.inr (.inr ())) with hi₀
  have hrow : ∀ y₀ : X.H, (fun i => dd X x y l (wS X e' y₀ yU (b i))) =
      update (fun i => dd X x y l (wS X e' 0 yU (b i))) i₀ (duSndLinearMap X x y l y₀) := by
    intro y₀
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [i₀, wS, duSndLinearMap]
    · rw [update_of_ne hi]
      rcases hb : b i with j | u | u₀
      · rfl
      · rfl
      · exact absurd (by rw [hi₀, ← hb, Equiv.symm_apply_apply]) hi
  have hrow' : ∀ v, (Matrix.of fun i j => dd X x y l (wS X e' v yU (b i)) j) = Matrix.of (update (fun i => dd X x y l (wS X e' 0 yU (b i))) i₀ (duSndLinearMap X x y l v)) :=
    fun v => by rw [← hrow v]
  unfold DifferentialDeterminant
  simp only [hrow', map_sum, map_smul]
  have : ∑ k, c k • duSndLinearMap X x y l (g k) = ∑ k, (c k : ℂ) • duSndLinearMap X x y l (g k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j; simp [Complex.real_smul]
  rw [this]
  exact det_lin _ _ _ _

theorem Bk_update_sum_smul (y₀ : X.H) (yU : Fin X.q' → X.H) (u : Fin X.q') (T : Type) [Fintype T] (c : T → ℝ) (g : T → X.H) :
    DifferentialDeterminant X x y l b e' y₀ (update yU u (∑ k, c k • g k)) = ∑ k, (c k : ℂ) * DifferentialDeterminant X x y l b e' y₀ (update yU u (g k)) := by
  set i₁ := b.symm (.inr (.inl u)) with hi₁
  have hrow : ∀ v : X.H, (fun i => dd X x y l (wS X e' y₀ (update yU u v) (b i))) =
      update (fun i => dd X x y l (wS X e' y₀ (update yU u 0) (b i))) i₁ (duSndLinearMap X x y l v) := by
    intro v
    funext i
    by_cases hi : i = i₁
    · subst hi; simp [i₁, wS, duSndLinearMap]
    · rw [update_of_ne hi]
      rcases hb : b i with j | u' | u₀
      · rfl
      · have hu : u' ≠ u := fun h => hi (by rw [hi₁, ← h, ← hb, Equiv.symm_apply_apply])
        simp [wS, update_of_ne hu]
      · rfl
  have hrow' : ∀ v, (Matrix.of fun i j => dd X x y l (wS X e' y₀ (update yU u v) (b i)) j) = Matrix.of (update (fun i => dd X x y l (wS X e' y₀ (update yU u 0) (b i))) i₁ (duSndLinearMap X x y l v)) :=
    fun v => by rw [← hrow v]
  unfold DifferentialDeterminant
  simp only [hrow', map_sum, map_smul]
  have : ∑ k, c k • duSndLinearMap X x y l (g k) = ∑ k, (c k : ℂ) • duSndLinearMap X x y l (g k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j; simp [Complex.real_smul]
  rw [this]
  exact det_lin _ _ _ _

theorem Bk_swap_eq_neg (y₀ y₁ : X.H) (yU : Fin X.q' → X.H) (u : Fin X.q') :
    DifferentialDeterminant X x y l b e' y₀ (update yU u y₁) = -DifferentialDeterminant X x y l b e' y₁ (update yU u y₀) := by
  set sw : Equiv.Perm (Fin X.q ⊕ Fin X.q' ⊕ Unit) := Equiv.swap (.inr (.inr ())) (.inr (.inl u))
  set p : Equiv.Perm X.ι := (b.trans sw).trans b.symm
  have hs : Equiv.Perm.sign p = -1 := by
    rw [show p = (b.symm.symm.trans sw).trans b.symm from rfl, Equiv.Perm.sign_symm_trans_trans]
    exact Equiv.Perm.sign_swap (by simp)
  have hw : ∀ s, wS X e' y₀ (update yU u y₁) s = wS X e' y₁ (update yU u y₀) (sw s) := by
    intro s
    rcases s with j | u' | u₀
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
    · by_cases hu : u' = u
      · subst hu; rw [Equiv.swap_apply_right]; simp [wS]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hu)]
        simp [wS, update_of_ne hu]
    · cases u₀; rw [Equiv.swap_apply_left]; simp [wS]
  unfold DifferentialDeterminant
  have hM : (Matrix.of fun i j => dd X x y l (wS X e' y₀ (update yU u y₁) (b i)) j) =
      (Matrix.of fun i j => dd X x y l (wS X e' y₁ (update yU u y₀) (b i)) j).submatrix p id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, hw, p, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hM, Matrix.det_permute, hs]
  simp

end alg
end ArtinGaloisProofs.RayFormEdgeVectors
