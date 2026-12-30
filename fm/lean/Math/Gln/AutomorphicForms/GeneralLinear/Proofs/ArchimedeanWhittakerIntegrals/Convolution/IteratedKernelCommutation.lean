import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedConvolutionKernels
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜)

def K (A : CharacterEntry → 𝕜ˣ → ℂ) (k₀ : 𝕜ˣ → ℂ) : List CharacterEntry → 𝕜ˣ → ℂ
  | [] => k₀
  | x :: L => cvU μ (A x) (K A k₀ L)

theorem kLl_eq (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (L : List CharacterEntry) :
    leftListKernel μ i k₀ L = K μ (fun x t => leftFactorKernel (i + x.1) t / ch x t) k₀ L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [leftListKernel, K, ih]

theorem kRl_eq (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (L : List CharacterEntry) :
    rightListKernel μ i k₀ L = K μ (fun x t => rightFactorKernel (i + x.1) t / ch x t) k₀ L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [rightListKernel, K, ih]

variable {μ}
variable (h1 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
  (h2 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → cvU μ k k' = cvU μ k' k)
  (h3 : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → ∀ x, UnitsMellinTransform μ (cvU μ k k') x = UnitsMellinTransform μ k x * UnitsMellinTransform μ k' x)
  (h4 : ∀ k k' k'' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IsRapidDecayAtZeroAndInfinity k'' → cvU μ (cvU μ k k') k'' = cvU μ k (cvU μ k' k''))
  (A : CharacterEntry → 𝕜ˣ → ℂ) (hA : ∀ x, IsRapidDecayAtZeroAndInfinity (A x))
include h1 hA

theorem decayKernel_iteratedKernel (k₀ : 𝕜ˣ → ℂ) (h0 : IsRapidDecayAtZeroAndInfinity k₀) (L : List CharacterEntry) : IsRapidDecayAtZeroAndInfinity (K μ A k₀ L) := by
  induction L with
  | nil => exact h0
  | cons x L ih => exact h1 _ _ (hA x) ih

include h3 in
theorem Mel_K_eq_pow_mul_prod (k₀ : 𝕜ˣ → ℂ) (h0 : IsRapidDecayAtZeroAndInfinity k₀) (y : CharacterEntry) (c : ℂ) (E : CharacterEntry → ℂ) (hE : ∀ x, UnitsMellinTransform μ (A x) y = c * E x)
    (L : List CharacterEntry) : UnitsMellinTransform μ (K μ A k₀ L) y = c ^ L.length * (L.map E).prod * UnitsMellinTransform μ k₀ y := by
  induction L with
  | nil => simp [K]
  | cons x L ih =>
    simp only [K, List.length_cons, List.map_cons, List.prod_cons]
    rw [h3 _ _ (hA x) (decayKernel_iteratedKernel h1 A hA k₀ h0 L), ih, hE]; ring

include h2 h4 in
theorem swp (a b k : 𝕜ˣ → ℂ) (ha : IsRapidDecayAtZeroAndInfinity a) (hb : IsRapidDecayAtZeroAndInfinity b) (hk : IsRapidDecayAtZeroAndInfinity k) :
    cvU μ a (cvU μ b k) = cvU μ b (cvU μ a k) := by
  rw [← h4 _ _ _ ha hb hk, h2 _ _ ha hb, h4 _ _ _ hb ha hk]

include h2 h4 in
theorem K_perm (k₀ : 𝕜ˣ → ℂ) (h0 : IsRapidDecayAtZeroAndInfinity k₀) (L L' : List CharacterEntry) (h : L.Perm L') : K μ A k₀ L = K μ A k₀ L' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [K, ih]
  | swap x y l => exact swp h1 h2 h4 A hA _ _ _ (hA _) (hA _) (decayKernel_iteratedKernel h1 A hA k₀ h0 l)
  | trans _ _ i1 i2 => exact i1.trans i2

omit h1 hA in
theorem K_app (k₀ : 𝕜ˣ → ℂ) (L L' : List CharacterEntry) : K μ A k₀ (L ++ L') = K μ A (K μ A k₀ L') L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.cons_append, K, ih]

include h2 h4 in
theorem iteratedKernel_convolution_comm (k₀ : 𝕜ˣ → ℂ) (h0 : IsRapidDecayAtZeroAndInfinity k₀) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k) (L : List CharacterEntry) :
    K μ A (cvU μ k k₀) L = cvU μ k (K μ A k₀ L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [K, ih]
    exact swp h1 h2 h4 A hA _ _ _ (hA _) hk (decayKernel_iteratedKernel h1 A hA k₀ h0 L)

end GeneralLinearForms.Proofs₂.IteratedConvolutionKernels
