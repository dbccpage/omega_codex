import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PatchDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic

namespace FormsAsCovers.Summit.Exact.Steady
open Filter FormsAsCovers.Infinity.Norm
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P]

structure Twin (F : Setup (whole P)) (U : Ultrafilter Y) (ρ σ : Y → P) where
  z (y) : F.z (σ y) = F.z (ρ y)
  pos : ∀ᶠ y in U, 0 < F.z (ρ y)
  Close : Tests.Poly P → Tests.Poly P → ℝ → Prop
  add {θ θ' ξ ξ' a b c} : Close θ θ' a → Close ξ ξ' b → a + b ≤ c → Close (θ + ξ) (θ' + ξ') c
  smul {θ ξ a} (c : ℝ) : Close θ ξ a → Close (c • θ) (c • ξ) (|c| * a)
  left {θ} : θ ∈ F.polys → Close θ 0 ‖F.cls (F.near F.z (U.map ρ)) θ‖
  right {θ} : θ ∈ F.polys → Close 0 θ ‖F.cls (F.near F.z (U.map σ)) θ‖
  mul {θ ξ a c u} : 0 < c → F.Dom c u → u ∘ σ = u ∘ ρ → Close θ ξ a → Close (X u * θ) (X u * ξ) (c * F.K * a)
  same {ι : Type} [Finite ι] {u v : ι → P → ℝ} {S S'} (q : MvPolynomial ι ℝ) : S ∈ F.near F.z (U.map ρ) → S' ∈ F.near F.z (U.map σ) →
    (∀ i, u i ∈ (whole P).Div ∧ v i ∈ (whole P).Div ∧ ∃ a ∈ units P, ∃ b ∈ units P, ∀ y, ρ y ∈ S → σ y ∈ S' → (u i + a) (ρ y) = (v i + b) (σ y)) →
    Close (rename u q) (rename v q) 0

namespace Twin
variable {F : Setup (whole P)} {U : Ultrafilter Y} {ρ σ : Y → P} (B : Twin F U ρ σ) {θ θ' ξ ξ' : Tests.Poly P} {a b c d : ℝ}

include B in
theorem pos_two : ∀ᶠ p in (U.map σ), 0 < F.z p := B.pos.mono fun y h => h.trans_eq (B.z y).symm

theorem of_norm (i : θ ∈ F.polys) (j : ξ ∈ F.polys) (le : ‖F.cls (F.near F.z (U.map ρ)) θ‖ + ‖F.cls (F.near F.z (U.map σ)) ξ‖ ≤ a) : B.Close θ ξ a := by
  simpa using B.add (B.left i) (B.right j) le

theorem near (h : B.Close θ ξ a) (i : θ' - θ ∈ F.polys) (j : ξ' - ξ ∈ F.polys) (x : ‖F.cls (F.near F.z (U.map ρ)) (θ' - θ)‖ ≤ b) (y : ‖F.cls (F.near F.z (U.map σ)) (ξ' - ξ)‖ ≤ c)
    (le : a + (b + c) ≤ d) : B.Close θ' ξ' d := by simpa using B.add h (B.of_norm i j (add_le_add x y)) le

theorem norm_self {l} : ‖F.cls l (θ - θ)‖ ≤ 0 := by simp

theorem mono (h : B.Close θ ξ a) (le : a ≤ b) : B.Close θ ξ b := B.near h (by simp) (by simp) norm_self norm_self (by simpa)

end Twin
end FormsAsCovers.Summit.Exact.Steady
