import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Bundle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LocalSkoda

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit

variable {K F P Q : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors Q] {d : ℕ}

variable (S) in
structure Link (X : Model Q d) where
  pull : (P → ℝ) →ₗ[ℝ] Q → ℝ
  sup (D E) : pull (D ⊔ E) = pull D ⊔ pull E
  convex {D} : D ∈ S.cone → IsConvex (pull D)
  j : F →+* X.self.flat.Fn
  sec {D s} : D ∈ S.cone → s ∈ S.sec D → j s ∈ X.self.wideSec (pull D)

theorem Link.mono {X : Model Q d} (π : Link S X) : Monotone π.pull := Monotone.of_map_sup π.sup

theorem Link.inf {X : Model Q d} (π : Link S X) (D E) : π.pull (D ⊓ E) = π.pull D ⊓ π.pull E :=
  neg_injective (by rw [← map_neg, neg_inf, π.sup, map_neg, map_neg, neg_inf])

namespace Surface.Offset
variable {D₀ : S.Offset} {v : (P → ℝ) → ℝ} {u : ℝ}

variable (D₀ v u) in
def Fits : Prop := 0 < u ∧ ∀ D ∈ S.cone, v D ∈ Set.Icc (u * S.dot D D / 2) (u * D₀.square D / 2)

theorem Fits.mul (h : D₀.Fits v u) {c : ℝ} (p : 0 < c) {w : _ → ℝ} (e : ∀ D ∈ S.cone, w D = c * v D) : D₀.Fits w (c * u) := ⟨mul_pos p h.1, fun D m => by
  simpa only [e D m, Set.mem_Icc, mul_assoc, mul_div_assoc, mul_le_mul_iff_right₀ p] using h.2 D m⟩

theorem exists_fits {J : Type} [Finite J] {v : J → _} (h : ∀ j, ∃ (D₀ : S.Offset) (u : ℝ), D₀.Fits (v j) u) : ∃ (D₀ : S.Offset) (u : J → ℝ), ∀ j, D₀.Fits (v j) (u j) := by
  have := Fintype.ofFinite J
  choose O u pos h using h
  refine ⟨⟨∑ j, (O j).lin, ∑ j, (O j).c, fun m => by simpa using Finset.sum_nonneg fun j _ => (O j).nonneg m⟩, u, fun j => ⟨pos j, fun D m => ⟨(h j D m).1, (h j D m).2.trans ?_⟩⟩⟩
  have := pos j
  simp only [square, LinearMap.sum_apply]; gcongr
  exacts [Finset.single_le_sum (fun j _ => (O j).nonneg m) (Finset.mem_univ j), Finset.single_le_sum_of_canonicallyOrdered (f := (O · |>.c)) (Finset.mem_univ j)]

end Surface.Offset
end FormsAsCovers.Summit.Far.Boxes
