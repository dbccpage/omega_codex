import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.CoefficientRings
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]

def CoeffwiseMap₂ (L : Lr r S K) (φ : S →+ S) (x : K) : K := L.of fun j n => φ (L.co x j n)

theorem coeff_coeffwiseMap (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) (x : K) :
    L.co (CoeffwiseMap₂ L φ x) = fun j n => φ (L.co x j n) := by
  refine boundedLaurentRing_coeff_of L _ ⟨‖x‖, fun j i => (hφ _).trans (((L.nr x ‖x‖ (norm_nonneg _)).mp le_rfl) j i)⟩ fun j => ?_
  have ht := ((L.rg (L.co x)).mp ⟨x, rfl⟩).2 j
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => hφ _) ht

theorem coeffwiseMap_add (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) (x y : K) :
    CoeffwiseMap₂ L φ (x + y) = CoeffwiseMap₂ L φ x + CoeffwiseMap₂ L φ y := by
  apply boundedLaurentRing_ext L
  rw [map_add, coeff_coeffwiseMap L φ hφ, coeff_coeffwiseMap L φ hφ, coeff_coeffwiseMap L φ hφ]
  funext j n; simp [map_add]

theorem norm_coeffwiseMap_le (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) (x : K) : ‖CoeffwiseMap₂ L φ x‖ ≤ ‖x‖ :=
  (L.nr _ ‖x‖ (norm_nonneg _)).mpr fun j i => by
    rw [coeff_coeffwiseMap L φ hφ]; exact (hφ _).trans (((L.nr x ‖x‖ (norm_nonneg _)).mp le_rfl) j i)

def CoeffwiseAddHom (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) : K →+ K where
  toFun := CoeffwiseMap₂ L φ
  map_zero' := by
    apply boundedLaurentRing_ext L; rw [coeff_coeffwiseMap L φ hφ]; funext j n; simp
  map_add' := coeffwiseMap_add L φ hφ

theorem continuous_coeffwiseAddHom (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) : Continuous (CoeffwiseAddHom L φ hφ) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
    show ‖CoeffwiseMap₂ L φ x‖ ≤ 1 * ‖x‖
    rw [one_mul]; exact norm_coeffwiseMap_le L φ hφ x

theorem coeffwiseMap_leibniz (L : Lr r S K) (φ : S →+ S) (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) (hc : Continuous φ)
    (hL : ∀ s t, φ (s * t) = s * φ t + t * φ s) (x y : K) :
    CoeffwiseMap₂ L φ (x * y) = x * CoeffwiseMap₂ L φ y + y * CoeffwiseMap₂ L φ x := by
  apply boundedLaurentRing_ext L
  funext j n
  rw [coeff_coeffwiseMap L φ hφ, map_add, Pi.add_apply, Pi.add_apply]
  have h1 := (L.mu x y j n).map φ hc
  have h2 := L.mu x (CoeffwiseMap₂ L φ y) j n
  have h3 := L.mu y (CoeffwiseMap₂ L φ x) j n
  rw [coeff_coeffwiseMap L φ hφ] at h2 h3
  have h3' : HasSum (fun i => L.co y j (n - i) * φ (L.co x j i)) (L.co (y * CoeffwiseMap₂ L φ x) j n) := by
    have := (Equiv.subLeft n).hasSum_iff.mpr h3
    refine this.congr_fun fun i => ?_
    simp [Equiv.subLeft_apply]
  refine h1.unique ((h2.add h3').congr_fun fun i => ?_)
  simp [hL]
end
end PadicSections.G.LocalCurveModels
