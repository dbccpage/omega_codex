import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.CoefficientwiseMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section FrC
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}
variable (φ : B →+* B) (q : ℕ) (C : PolarGapLaurentChart D B K) (hc : Continuous φ) (hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q)
include hc hn

theorem coefficientwiseRingHom_mem_A (hι : ∀ p j n, φ (C.ι (D.a p j n)) = C.ι (D.a p j n)) {x : K} (hx : x ∈ C.A) :
    CoefficientwiseRingHom φ q C hc hn x ∈ C.A := by
  have hco : C.co (CoefficientwiseRingHom φ q C hc hn x) = fun j i => φ (C.co x j i) := coeff_coefficientwiseMap₂ φ q C hc hn x
  refine (C.ft _).1.2 fun j n => ?_
  have h := ((C.ft x).1.1 hx j n).map φ hc
  rw [hco]
  convert h using 1
  · funext p; simp [po, map_mul, hι]
  · split_ifs <;> simp [map_sub]

theorem coefficientwiseRingHom_mem_B {x : K} (hx : x ∈ C.B) : CoefficientwiseRingHom φ q C hc hn x ∈ C.B := by
  have hco := coeff_coefficientwiseMap₂ φ q C hc hn x
  have h0 := (C.ft x).2.1.1 hx
  refine (C.ft _).2.1.2 ?_
  show po (C.co (CoefficientwiseMap φ C x)) = 0
  rw [hco]; funext p
  have := congrFun h0 p
  simp only [po, Pi.zero_apply] at this ⊢
  rw [this, map_zero]

theorem principalUnit_coefficientwiseRingHom (hq : 0 < q) {u : K} (hu : U1 u) :
    U1 (CoefficientwiseRingHom φ q C hc hn u) ∧ ‖CoefficientwiseRingHom φ q C hc hn u - 1‖ ≤ ‖u - 1‖ := by
  have h : CoefficientwiseRingHom φ q C hc hn u - 1 = CoefficientwiseRingHom φ q C hc hn (u - 1) := by rw [map_sub, map_one]
  have h2 : ‖CoefficientwiseRingHom φ q C hc hn u - 1‖ ≤ ‖u - 1‖ ^ q := by
    rw [h]; exact norm_coefficientwiseMap_le_pow φ q C hc hn (u - 1)
  have h3 : ‖u - 1‖ ^ q ≤ ‖u - 1‖ := pow_le_of_le_one (norm_nonneg _) hu.le hq.ne'
  exact ⟨lt_of_le_of_lt (h2.trans h3) hu, h2.trans h3⟩
end FrC
end PadicSections.G.LocalCurveModels
