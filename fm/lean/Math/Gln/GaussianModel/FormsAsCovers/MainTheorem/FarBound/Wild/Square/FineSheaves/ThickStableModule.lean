import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.LargeFunctionAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers.Setting

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

local notation "𝐀" => Far.Halves.aside

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {𝔠 : Blur.ModuleRanks.Setup Ω n} [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}
  (A : Setting E H c T k 𝓣 ε)

variable {A} (γ : 𝔖) {𝒪 : ∀ q, Set (A.Y' q).flat.Fn}

set_option maxHeartbeats 800000 in
theorem isThin {a j ϑ} {b : E.window} {α τ : ℚ} {θ : ℝ} {r x s : NNReal} {W : E.I × ℕ → P → ℝ} (thin : ∀ q, (A.S q).IsThin) (units : E.HasUnits ϑ) (α0 : 0 ≤ α) (τ0 : 0 ≤ τ)
    (inside : Level.Good c τ (A.level b)) (flat : Far.Fine.slack (A.input γ) ϑ j b.1 α τ ((τ : ℝ) • E.Q A.j₀) ≤ x)
    (good : ∀ᶠ q in E.T.𝒰, W q ≤ ↑(A.fixed τ b q - A.fixed τ a q) ∧ A.IsStout a b j τ θ r s q) :
    Far.Fine.IsThin (A.input γ) (fun q => (A.Y' q).flat.C) (A.all γ) (fun q => ((A.Y' q).wideSec (W q)).toAddSubmonoid) a b.1 j α τ (x + (2 * r + 3 * c.η.toNNReal)) s := by
  refine Far.Fine.isThin_of _ _ _ (fun q ψ x => ?_) (fun q x y ψ m => ?_) (fun a b ψ l => ?_) ⟨units.1, units.2⟩ α0 (fun q => ?_) flat
    ((good.and A.eventually_isLargeIndexLevel).mono fun q ⟨k, late⟩ ψ m => ⟨fun t _ i => ?_, fun δ large => ?_⟩)
  · exact commute_values (A := A) γ q ψ x
  · simpa using mul_mem_wideSec (mul_mem_wideSec (const_wide _ x) m) (const_wide _ y)
  · have key := thick_image (A := A) γ a b ψ fun t q => l t q
    dsimp only [Middle.Input.ambient, Middle.Input.row, input]
    exact key
  · exact (site γ).monotone (fixed_le τ0 b.1 q)
  · exact into_row (wideSec_mono k.1 m) t i
  have key := k.2.coker_le (thin q) τ0 inside late (wideSec_mono k.1 m) large
  rw [← Rk_site γ, OrderIso.map_sup] at key
  exact key

set_option maxHeartbeats 300000 in
theorem isStable {S : (A.input γ).Sheet} (built : S.IsBuilt) (alone : 𝓣 = ∅) (narrow : ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, 𝒪 (i, m) ⊆ (A.Y' (i, m)).wideSec ↑(θ • (A.r (i, m)).Z))
    (J : Type) [Fintype J] (b) : letI good {J} := Far.Fine.IsStable (ι := J) (V := A.V γ) (fun q => (A.Y' q).flat.C) A.scene.T (A.all γ) 𝒪
    (∀ i, good (S.U b i)) ∧ good (fun q => .pi .univ fun _ : J => (A.input γ).row S.ω b q) ∧ good fun q => .pi .univ fun _ : J => S.nil b q :=
  Far.Fine.isStable_sheet (D := A.input γ) (K := fun q => (A.Y' q).flat.C) (ρ := A.all γ) built
    (fun q ψ x => commute_values (A := A) γ q ψ x) (fun t J _ => ⟨isStable_piece γ (A.wholeAt b) t b narrow,
      fun q _ m => (show A.rel (A.stretch * t) (A.level b) q = ⊥ from ite_eq_right (by simp [alone])).le m.1,
      fun j => isStable_pieces γ (A.pieceAt j · b) (fun i => t - (A.piece j i).s) b narrow⟩) J

end FormsAsCovers.Summit.Robustness.Covers.Setting
