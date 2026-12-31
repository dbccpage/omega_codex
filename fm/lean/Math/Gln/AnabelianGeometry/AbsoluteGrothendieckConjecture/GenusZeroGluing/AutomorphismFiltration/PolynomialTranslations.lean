import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.PolynomialFunctions

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

section
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem polynomialFun_const (m : ℕ) (c : ℤ_[l]) : Pol l (m + 1) (fun _ : F => c) := by
  refine polynomialFun_of_le (Nat.le_add_left 1 m) (pol_succ_iff_rightDiff.2 ⟨continuous_const, fun g => ?_⟩)
  have e : rightDiff g (fun _ : F => c) = 0 := by funext y; simp [rightDiff]
  rw [e]; exact polynomialFun_zero 0

theorem eq_apply_one_of_pol_one {f : F → ℤ_[l]} (h : Pol l 1 f) (y : F) : f y = f 1 := by
  have := congrFun (pol_zero_iff.1 ((pol_succ_iff_rightDiff.1 h).2 y)) 1
  simp only [rightDiff, one_mul, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem polynomialFun_comp_hom (β : F → F) (hm : ∀ a b : F, β (a * b) = β a * β b) (hc : Continuous β) :
    ∀ {m : ℕ} {f : F → ℤ_[l]}, Pol l m f → Pol l m (fun y => f (β y))
  | 0, f, h => pol_zero_iff.2 (by rw [pol_zero_iff.1 h]; rfl)
  | _ + 1, f, h => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1.comp hc, fun g => by
      have e : rightDiff g (fun y => f (β y)) = fun y => rightDiff (β g) f (β y) := by
        funext y; simp only [rightDiff, hm]
      rw [e]; exact polynomialFun_comp_hom β hm hc ((pol_succ_iff_rightDiff.1 h).2 (β g))⟩

theorem pol_right_translate : ∀ {m : ℕ} {f : F → ℤ_[l]} (x : F), Pol l m f → Pol l m (fun y => f (y * x))
  | 0, f, x, h => pol_zero_iff.2 (by rw [pol_zero_iff.1 h]; rfl)
  | _ + 1, f, x, h => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1.comp (continuous_mul_const x), fun g => by
      have e : rightDiff g (fun y => f (y * x)) = fun y => rightDiff (x⁻¹ * g * x) f (y * x) := by
        funext y; simp only [rightDiff]; rw [show y * x * (x⁻¹ * g * x) = y * g * x by group]
      rw [e]; exact pol_right_translate x ((pol_succ_iff_rightDiff.1 h).2 _)⟩

theorem pol_left_translate_sub : ∀ {m : ℕ} {f : F → ℤ_[l]} (x : F), Pol l (m + 1) f →
    Pol l m (fun y => f (x * y) - f y)
  | 0, f, x, h => pol_zero_iff.2 (by
      funext y; simp only [Pi.zero_apply]; rw [eq_apply_one_of_pol_one h (x * y), eq_apply_one_of_pol_one h y, sub_self])
  | _ + 1, f, x, h => pol_succ_iff_rightDiff.2 ⟨((pol_succ_iff_rightDiff.1 h).1.comp (continuous_const_mul x)).sub
      (pol_succ_iff_rightDiff.1 h).1, fun g => by
      have e : rightDiff g (fun y => f (x * y) - f y) = fun y => rightDiff g f (x * y) - rightDiff g f y := by
        funext y; simp only [rightDiff, mul_assoc]; ring
      rw [e]; exact pol_left_translate_sub x ((pol_succ_iff_rightDiff.1 h).2 g)⟩

theorem isHom_sub_of_pol_two {f : F → ℤ_[l]} (h : Pol l 2 f) : IsHom l ⊤ (fun y => f y - f 1) := by
  refine ⟨((pol_succ_iff_rightDiff.1 h).1.sub continuous_const).continuousOn, fun x _ y _ => ?_⟩
  have := eq_apply_one_of_pol_one ((pol_succ_iff_rightDiff.1 h).2 y) x
  simp only [rightDiff, one_mul] at this
  linear_combination this

theorem hom_pol {lam : F → ℤ_[l]} (h : IsHom l ⊤ lam) : Pol l 2 lam := by
  have hc : Continuous lam := by
    have := h.1; rw [Subgroup.coe_top] at this; exact continuousOn_univ.1 this
  refine pol_succ_iff_rightDiff.2 ⟨hc, fun g => ?_⟩
  have e : rightDiff g lam = fun _ => lam g := by
    funext y; simp only [rightDiff]; rw [h.2 y (Subgroup.mem_top y) g (Subgroup.mem_top g)]; ring
  rw [e]; exact polynomialFun_const 0 (lam g)

end
end AbsoluteGrothendieck.GenusZeroProLGluing
