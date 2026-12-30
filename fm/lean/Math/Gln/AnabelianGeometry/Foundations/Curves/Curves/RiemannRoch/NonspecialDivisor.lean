import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree

namespace PadicSections
namespace K

open B V

section D0

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem riemannRochSpace_mono₈ {X Y : HDiv k F} (h : X ≤ Y) : LSp X ≤ LSp Y := by
  rw [riemannRochSpace_eq_riemannRochSubspace₂, riemannRochSpace_eq_riemannRochSubspace₂]
  exact PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono h

theorem exists_ne_zero_mem_of_finrank_pos (D : HDiv k F) (h : 0 < Module.finrank k (LSp D)) :
    ∃ b : F, b ≠ 0 ∧ InL D b := by
  by_contra hne
  push Not at hne
  have hbot : LSp D = ⊥ := by
    unfold LSp
    rw [Submodule.span_eq_bot]
    intro x hx
    by_contra hx0
    exact hne x hx0 hx
  rw [hbot, finrank_bot] at h
  exact lt_irrefl _ h

theorem exists_place_finrank_sub_lt {g : ℤ} (hg : IsGenus k F g) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hinf : Infinite (HPlace k F))
    (D : HDiv k F) (hpos : 0 < Module.finrank k (LSp D)) :
    ∃ P : HPlace k F,
      Module.finrank k (LSp (D - Finsupp.single P 1)) < Module.finrank k (LSp D) := by
  classical
  obtain ⟨h, hh0, hhD⟩ := exists_ne_zero_mem_of_finrank_pos D hpos
  obtain ⟨Dh, hDh⟩ := hdiv h hh0
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (Dh.support ∪ D.support)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hP
  refine ⟨P, ?_⟩
  have _ := (hg.1 D).1
  apply Submodule.finrank_lt_finrank_of_lt
  have hle : D - Finsupp.single P 1 ≤ D := fun V => by
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  refine lt_of_le_of_ne (riemannRochSpace_mono₈ hle) ?_
  intro heq
  have hmem : h ∈ LSp (D - Finsupp.single P 1) := by rw [heq]; exact (CPMove_mem _ _).2 hhD
  rw [CPMove_mem] at hmem
  obtain ⟨t, ht⟩ := hU P
  have h1 := hmem P t ht
  rw [hDh P t ht, hP.1, zpow_zero, Finsupp.sub_apply, hP.2, Finsupp.single_eq_same] at h1
  have e : (-(0 - 1 : ℤ)) = 1 := by norm_num
  rw [e, zpow_one] at h1
  exact absurd ht.1 (not_lt.2 h1)

theorem exists_riemannRochSpace_bot_deg_add_one_eq_genus {g : ℤ} (hg : IsGenus k F g) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hinf : Infinite (HPlace k F))
    (hD1 : ∀ V : HPlace k F, V.deg = 1) :
    ∀ (m : ℕ) (D : HDiv k F), Module.finrank k (LSp D) = m → D.deg + 1 - g = m →
      ∃ D' : HDiv k F, LSp D' = ⊥ ∧ D'.deg + 1 = g := by
  intro m
  induction m with
  | zero =>
    intro D hl hd
    have _ := (hg.1 D).1
    exact ⟨D, Submodule.finrank_eq_zero.1 hl, by push_cast at hd; omega⟩
  | succ m ih =>
    intro D hl hd
    obtain ⟨P, hP⟩ := exists_place_finrank_sub_lt hg hU hdiv hinf D (by omega)
    have hdeg : (D - Finsupp.single P 1).deg = D.deg - 1 := by
      rw [CPMove_deg_sub, CPMove_deg_single, hD1]; simp
    have hineq := (hg.1 (D - Finsupp.single P 1)).2
    rw [hdeg] at hineq
    have hlt : Module.finrank k (LSp (D - Finsupp.single P 1)) < m + 1 := hl ▸ hP
    refine ih (D - Finsupp.single P 1) ?_ ?_
    · push_cast at hd; omega
    · rw [hdeg]; push_cast at hd ⊢; omega


theorem finrank_add_single_le_of_isAlgClosed (hS : RiemannRochDimAddPlaceLe.{0}) {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunField k F) (P : HPlace k F) :
    ∀ (n : ℕ) (X : HDiv k F), Module.finrank k (LSp (X + Finsupp.single P (n : ℤ))) ≤
      Module.finrank k (LSp X) + n := by
  intro n
  induction n with
  | zero => intro X; rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; omega
  | succ n ih =>
    intro X
    have e : X + Finsupp.single P ((n + 1 : ℕ) : ℤ) = (X + Finsupp.single P (n : ℤ)) + Finsupp.single P 1 := by
      rw [Nat.cast_succ, Finsupp.single_add, add_assoc]
    rw [e]
    have h1 := hS k F hF (X + Finsupp.single P (n : ℤ)) P
    have h2 := ih X
    omega

theorem finrank_add_effective_le_of_isAlgClosed (hS : RiemannRochDimAddPlaceLe.{0}) {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunField k F) (hD1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) :
    0 ≤ E → ∀ X : HDiv k F, (Module.finrank k (LSp (X + E)) : ℤ) ≤
      Module.finrank k (LSp X) + E.deg := by
  induction E using Finsupp.induction with
  | zero => intro _ X; rw [add_zero, CPMove_deg_zero, add_zero]
  | single_add a b f ha hb ih =>
    intro hE X
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 ha
    have hb0 : 0 ≤ b := by
      have := hE a
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hfa, Finsupp.coe_zero,
        Pi.zero_apply] at this
      omega
    have hf0 : 0 ≤ f := fun V => by
      have := hE V
      by_cases hV : V = a
      · subst hV; simp [hfa]
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hV, zero_add, Finsupp.coe_zero,
          Pi.zero_apply] at this ⊢
        exact this
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    have h1 := finrank_add_single_le_of_isAlgClosed hS hF a n (X + f)
    have h2 := ih hf0 X
    have e : X + (Finsupp.single a (n : ℤ) + f) = X + f + Finsupp.single a (n : ℤ) := by abel
    rw [e, CPMove_deg_add, CPMove_deg_single, hD1]
    push_cast at h1 ⊢
    omega

end D0

theorem existsNonspecialDegreeGenusSubOne_holds : ExistsNonspecialDegreeGenusSubOne.{0} := by
  intro k F _ _ _ _ hF
  obtain ⟨⟨g, hg⟩, hU, hdiv, -, hinf, hD1, -⟩ := CBaseT_base k F hF
  obtain ⟨D0, hD0⟩ := hg.2
  obtain ⟨D, hD, hdeg⟩ := exists_riemannRochSpace_bot_deg_add_one_eq_genus hg hU hdiv hinf hD1 _ D0 rfl hD0
  exact ⟨g, D, hg, hD, hdeg⟩

theorem exists_nonspecial_divisor_of_one_point_step (hS : RiemannRochDimAddPlaceLe.{0}) : ExistsDivisorDimAddEqDegree.{0} := by
  intro k F _ _ _ _ hF
  obtain ⟨-, -, -, -, -, hD1, -⟩ := CBaseT_base k F hF
  obtain ⟨g, D, hg, hD, hdeg⟩ := existsNonspecialDegreeGenusSubOne_holds k F hF
  refine ⟨D, fun E hE => ?_⟩
  have hlow := (hg.1 (D + E)).2
  rw [CPMove_deg_add] at hlow
  have hup := finrank_add_effective_le_of_isAlgClosed hS hF hD1 E hE D
  rw [hD, finrank_bot] at hup
  push_cast at hup
  omega

theorem exists_nonspecial_divisor : ExistsDivisorDimAddEqDegree.{0} := exists_nonspecial_divisor_of_one_point_step riemann_roch_one_point_step

end K
end PadicSections
