import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.KernelFormSmooth
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.SummandLeftEquivariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def KernelSummand₂ (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (x y : X.H) (w : X.ι → X.H × X.H)
    (l : GL (Fin N) K) : ℂ :=
  φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x y l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x y l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x y l *ᵥ v)

variable (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)

def wr (W : Fin (X.q + X.q') → X.H × X.H) (y : X.H) (r : ℝ) : X.ι → X.H × X.H := fun i =>
  if h : i = radialIndex X b then ((0 : X.H), y) else ((W ((eb X b).symm ⟨i, h⟩)).1, r • (W ((eb X b).symm ⟨i, h⟩)).2)

lemma dform_scale (x y : X.H) (r : ℝ) (w : X.H × X.H) : X.formDerivative x (r • y) (w.1, r • w.2) = r • X.formDerivative x y w := by
  funext i j
  simp only [Setup.formDerivative, hmR_smul, Pi.smul_apply]
  split_ifs
  · simp [Matrix.smul_mul, Matrix.mul_smul, Complex.real_smul]; ring
  · simp

lemma dform_radialFrame_eq_update (x y : X.H) (W : Fin (X.q + X.q') → X.H × X.H) (r : ℝ) :
    (fun i => X.formDerivative x (r • y) (wr X b W y r i)) =
      Function.update (r • Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative x y (W k))) (radialIndex X b) (formOnPairs X (x, y)) := by
  funext i
  by_cases h : i = radialIndex X b
  · subst h
    simp only [wr, dif_pos, Function.update_self]
    rw [ArtinGaloisProofs.ThetaIntegralHolomorphy.dform_snd, dform_rad]
    rfl
  · simp only [wr, h, dif_neg, not_false_eq_true, Function.update_of_ne h, Pi.smul_apply, Aof]
    exact dform_scale X x y r _

section ker
variable (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
  {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
  {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)

include hP hPol hφ in
lemma hasSum_Kt_theta (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (w : X.ι → X.H × X.H) :
    HasSum (KernelSummand₂ X φ a a' v' v x y w) ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      theta (X.frac P φ a a' v' v) (X.form x y) fun i => X.formDerivative x y (w i)) :=
  (((hP K N X).2 P φ a a' v' v hPol hφ).2 x hx y hy).2 w

include hP hPol hφ in
lemma tsum_kernelTerm_eq (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (W : Fin (X.q + X.q') → X.H × X.H) {r : ℝ} (hr : 0 < r) :
    ∑' l, KernelSummand₂ X φ a a' v' v x (r • y) (wr X b W y r) l = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      theta (X.frac P φ a a' v' v) (r • formOnPairs X (x, y))
        (Function.update (r • Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative x y (W k))) (radialIndex X b) (formOnPairs X (x, y))) := by
  rw [(hasSum_Kt_theta X hP hPol hφ a a' v' v hx (ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hy) (wr X b W y r)).tsum_eq, dform_radialFrame_eq_update,
    ArtinGaloisProofs.ThetaIntegralHolomorphy.form_smul]
  rfl

lemma C_sq : ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))) * (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) = 1 := by
  rw [← mul_pow]; simp

include hP hPol hφ in
lemma Om_eq_integral_tsum_Kt (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (W : Fin (X.q + X.q') → X.H × X.H) :
    PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v (x, y) W = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
      ∫ r in Set.Ioi (0 : ℝ), ∑' l, KernelSummand₂ X φ a a' v' v x (r • y) (wr X b W y r) l := by
  rw [pulledBackRayForm_apply X b h1a h1b hP hPol hφ a a' v' v (p := (x, y)) ⟨hx, hy⟩]
  unfold ray
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [tsum_kernelTerm_eq X b hP hPol hφ a a' v' v hx hy W hr, ← mul_assoc, C_sq, one_mul]

include hP hPol hφ h1a h1b in
lemma integrableOn_tsum_Kt (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (W : Fin (X.q + X.q') → X.H × X.H) :
    IntegrableOn (fun r => ∑' l, KernelSummand₂ X φ a a' v' v x (r • y) (wr X b W y r) l) (Set.Ioi 0) := by
  have hg := ((hP K N X).2 P φ a a' v' v hPol hφ).1
  haveI : Nonempty X.ι := ⟨radialIndex X b⟩
  have hD := formOnPairs_mem_domain X hP hPol hφ a a' v' v (p := (x, y)) ⟨hx, hy⟩
  have := (ray_int h1a h1b hg (radialIndex X b) hD (Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative x y (W k)))).const_mul
    ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2)))
  exact IntegrableOn.congr_fun this (fun r hr => (tsum_kernelTerm_eq X b hP hPol hφ a a' v' v hx hy W hr).symm) measurableSet_Ioi

include hP hPol hφ h1a h1b in
lemma Om_add_vector (a a' : FiniteAdelicGeneralLinear₂ K N) (v₁ v₂ v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (W : Fin (X.q + X.q') → X.H × X.H) :
    PulledBackRayForm X b h1a h1b hP hPol hφ a a' (v₁ + v₂) v (x, y) W =
      PulledBackRayForm X b h1a h1b hP hPol hφ a a' v₁ v (x, y) W + PulledBackRayForm X b h1a h1b hP hPol hφ a a' v₂ v (x, y) W := by
  rw [Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx hy, Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx hy,
    Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx hy, ← mul_add,
    ← integral_add (integrableOn_tsum_Kt X b h1a h1b hP hPol hφ a a' v₁ v hx hy W) (integrableOn_tsum_Kt X b h1a h1b hP hPol hφ a a' v₂ v hx hy W)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hry := ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hy
  rw [← (hasSum_Kt_theta X hP hPol hφ a a' v₁ v hx hry _).summable.tsum_add
    (hasSum_Kt_theta X hP hPol hφ a a' v₂ v hx hry _).summable]
  congr 1; funext l
  simp only [KernelSummand₂, add_dotProduct]; ring

include hP hPol hφ in
lemma Om_smul_vector (a a' : FiniteAdelicGeneralLinear₂ K N) (c : ℂ) (v₁ v : X.δ → ℂ) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone)
    (W : Fin (X.q + X.q') → X.H × X.H) :
    PulledBackRayForm X b h1a h1b hP hPol hφ a a' (c • v₁) v (x, y) W = c * PulledBackRayForm X b h1a h1b hP hPol hφ a a' v₁ v (x, y) W := by
  rw [Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx hy, Om_eq_integral_tsum_Kt X b h1a h1b hP hPol hφ a a' _ v hx hy,
    mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← tsum_mul_left]
  congr 1; funext l
  simp only [KernelSummand₂, smul_dotProduct, smul_eq_mul]; ring

end ker
end ArtinGaloisProofs.RayFormClosedness
