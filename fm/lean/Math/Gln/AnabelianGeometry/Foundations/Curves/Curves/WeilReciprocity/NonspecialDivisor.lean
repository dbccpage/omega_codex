import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace K

open B V

section D0

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem LSp_mono_of_le {X Y : HDiv k F} (h : X ≤ Y) : LSp X ≤ LSp Y := by
  rw [riemannRochSpace_eq_riemannRochSubspace₂, riemannRochSpace_eq_riemannRochSubspace₂]
  exact PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono h

theorem exists_ne_zero_inL_of_finrank_pos (D : HDiv k F) (h : 0 < Module.finrank k (LSp D)) :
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

theorem exists_place_finrank_sub_single_lt {g : ℤ} (hg : IsGenus k F g) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (hinf : Infinite (HPlace k F))
    (D : HDiv k F) (hpos : 0 < Module.finrank k (LSp D)) :
    ∃ P : HPlace k F,
      Module.finrank k (LSp (D - Finsupp.single P 1)) < Module.finrank k (LSp D) := by
  classical
  obtain ⟨h, hh0, hhD⟩ := exists_ne_zero_inL_of_finrank_pos D hpos
  obtain ⟨Dh, hDh⟩ := hdiv h hh0
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (Dh.support ∪ D.support)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hP
  refine ⟨P, ?_⟩
  have _ := (hg.1 D).1
  apply Submodule.finrank_lt_finrank_of_lt
  have hle : D - Finsupp.single P 1 ≤ D := fun V => by
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  refine lt_of_le_of_ne (LSp_mono_of_le hle) ?_
  intro heq
  have hmem : h ∈ LSp (D - Finsupp.single P 1) := by rw [heq]; exact (CPMove_mem _ _).2 hhD
  rw [CPMove_mem] at hmem
  obtain ⟨t, ht⟩ := hU P
  have h1 := hmem P t ht
  rw [hDh P t ht, hP.1, zpow_zero, Finsupp.sub_apply, hP.2, Finsupp.single_eq_same] at h1
  have e : (-(0 - 1 : ℤ)) = 1 := by norm_num
  rw [e, zpow_one] at h1
  exact absurd ht.1 (not_lt.2 h1)

theorem exists_LSp_eq_bot_deg_add_one_eq_genus {g : ℤ} (hg : IsGenus k F g) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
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
    obtain ⟨P, hP⟩ := exists_place_finrank_sub_single_lt hg hU hdiv hinf D (by omega)
    have hdeg : (D - Finsupp.single P 1).deg = D.deg - 1 := by
      rw [CPMove_deg_sub, CPMove_deg_single, hD1]; simp
    have hineq := (hg.1 (D - Finsupp.single P 1)).2
    rw [hdeg] at hineq
    have hlt : Module.finrank k (LSp (D - Finsupp.single P 1)) < m + 1 := hl ▸ hP
    refine ih (D - Finsupp.single P 1) ?_ ?_
    · push_cast at hd; omega
    · rw [hdeg]; push_cast at hd ⊢; omega

end D0

theorem riemannRochSpaceFiniteDim_holds : RiemannRochSpaceFiniteDim.{0} := by
  intro k F _ _ _ _ hF X
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base k F hF
  exact (hg.1 X).1

theorem existsNonspecialDegreeGenusSubOne_holds₂ : ExistsNonspecialDegreeGenusSubOne.{0} := by
  intro k F _ _ _ _ hF
  obtain ⟨⟨g, hg⟩, hU, hdiv, -, hinf, hD1, -⟩ := CBaseT_base k F hF
  obtain ⟨D0, hD0⟩ := hg.2
  obtain ⟨D, hD, hdeg⟩ := exists_LSp_eq_bot_deg_add_one_eq_genus hg hU hdiv hinf hD1 _ D0 rfl hD0
  exact ⟨g, D, hg, hD, hdeg⟩

theorem exists_divisor_dim_add_eq_degree : ExistsDivisorDimAddEqDegree.{0} := by
  intro k F _ _ _ _ hF
  obtain ⟨g, D, hg, hD, hdeg⟩ := existsNonspecialDegreeGenusSubOne_holds₂ k F hF
  obtain ⟨K, hK⟩ := riemannRoch_algClosed k F hF g hg
  have hKD : Module.finrank k (LSp (K - D)) = 0 := by
    have h := hK D
    rw [hD, finrank_bot] at h
    push_cast at h; omega
  refine ⟨D, fun E hE => ?_⟩
  have _ := (hg.1 (K - D)).1
  have hle : Module.finrank k (LSp (K - (D + E))) ≤ Module.finrank k (LSp (K - D)) := by
    refine Submodule.finrank_mono (LSp_mono_of_le fun V => ?_)
    have h0 := hE V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h0 ⊢
    omega
  have h := hK (D + E)
  rw [CPMove_deg_add] at h
  omega

end K
end PadicSections
