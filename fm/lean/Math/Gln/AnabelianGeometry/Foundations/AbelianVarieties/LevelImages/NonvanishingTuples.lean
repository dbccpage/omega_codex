import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.AvoidingZeros

noncomputable section

open Classical

namespace PadicSections.G.TupleNonvanishing

variable {M Ω : Type} [AddCommGroup M] [Field Ω] {f : M → Ω}

theorem tuple_nz (hA : PadicSections.G.AvoidingZeros.TranslatesAvoidZeros f) (X : M) :
    ∀ n : ℕ, ∃ B : Fin (n + 2) → M, ∑ i, B i = 0 ∧ ∀ i, f (X + B i) ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      obtain ⟨Z, hZ⟩ := hA {X}
      obtain ⟨h1, h2⟩ := hZ X (by simp)
      refine ⟨![Z, -Z], by simp, fun i => ?_⟩
      fin_cases i
      · simpa [add_comm] using h1
      · simpa [sub_eq_add_neg] using h2
    | 1, _ =>
      obtain ⟨Z₁, hZ₁⟩ := hA {X}
      obtain ⟨Z₂, hZ₂⟩ := hA {X, X - Z₁}
      have a1 := (hZ₁ X (by simp)).1
      have a2 := (hZ₂ X (by simp)).1
      have a3 := (hZ₂ (X - Z₁) (by simp)).2
      refine ⟨![Z₁, Z₂, -(Z₁ + Z₂)], by simp [Fin.sum_univ_three], fun i => ?_⟩
      fin_cases i
      · simpa [add_comm] using a1
      · simpa [add_comm] using a2
      · have e : X + ![Z₁, Z₂, -(Z₁ + Z₂)] 2 = X - Z₁ - Z₂ := by
          show X + -(Z₁ + Z₂) = X - Z₁ - Z₂
          abel
        exact e ▸ a3
    | n + 2, ih =>
      obtain ⟨B₁, hs₁, hn₁⟩ := ih n (by omega)
      obtain ⟨B₂, hs₂, hn₂⟩ := ih 0 (by omega)
      refine ⟨Fin.append B₁ B₂, ?_, fun i => ?_⟩
      · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hs₁, hs₂]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [Fin.append_left] using hn₁ j
        · simpa [Fin.append_right] using hn₂ j

end PadicSections.G.TupleNonvanishing
