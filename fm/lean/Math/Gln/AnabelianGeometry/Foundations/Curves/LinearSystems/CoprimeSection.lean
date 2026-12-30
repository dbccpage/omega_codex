import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMemberStatements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.InfiniteFields.AvoidingProperSubspaces
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_coprime_section_holds (p : ℕ) : ExistsCoprimeSection p := by
  classical
  intro k F _ _ _ hS g hg G hG s₀ E₀ hs₀ hs₀0 hE₀
  obtain ⟨hk, -, -, -, hF⟩ := hS
  have := hk
  obtain ⟨-, hunif, hdiv, hL0, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have := hinf
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [hL0] at this
    simp [HDiv.deg] at this
    omega
  have hgN : IsGenus k F ((g.toNat : ℕ) : ℤ) := by rwa [Int.toNat_of_nonneg hg0]
  have hRR : ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg →
      (Module.finrank k (LSp D) : ℤ) = D.deg + 1 - g := by
    intro D hD
    have := PadicSections.K.riemann_roch_large_degree k F hF g.toNat hgN D (by rw [Int.toNat_of_nonneg hg0]; exact hD)
    rwa [Int.toNat_of_nonneg hg0] at this
  have hdsub : ∀ A B : HDiv k F, (A - B).deg = A.deg - B.deg := fun A B =>
    (degHom k F).map_sub A B
  have hdegS : ∀ V : HPlace k F, HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = 1 := by
    intro V
    simp [HDiv.deg, Finsupp.sum_single_index, hdeg1 V]
  have hiff : ∀ {f : F} {H : HDiv k F}, IsDivOf k F f H → ∀ D : HDiv k F,
      (f ∈ LSp D ↔ ∀ V, -D V ≤ H V) := by
    intro f H hH D
    exact (⟨PadicSections.K.inL_of_mem_LSp, fun h => Submodule.subset_span h⟩ : f ∈ LSp D ↔ InL D f).trans
      (inL_iff_neg_le_divisor hunif hH)
  set S := (E₀ + G).support with hSdef
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset S
  have hP0 : (E₀ + G) P = 0 := by
    rw [hSdef, Finsupp.mem_support_iff] at hP
    push Not at hP
    exact hP
  set W : Submodule k F := LSp (G - Finsupp.single P 1) with hWdef
  set U : HPlace k F → Submodule k F :=
    fun j => LSp (G - Finsupp.single P 1 - Finsupp.single j 1) with hUdef
  have hWU : ∀ j ∈ insert P S, ¬ W ≤ U j := by
    intro j _ hle
    have h1 : (Module.finrank k (LSp (G - Finsupp.single P 1)) : ℤ) =
        (G - Finsupp.single P 1).deg + 1 - g :=
      hRR (G - Finsupp.single P 1) (by rw [hdsub, hdegS]; omega)
    have h2 : (Module.finrank k (LSp (G - Finsupp.single P 1 - Finsupp.single j 1)) : ℤ) =
        (G - Finsupp.single P 1 - Finsupp.single j 1).deg + 1 - g :=
      hRR (G - Finsupp.single P 1 - Finsupp.single j 1)
        (by rw [hdsub, hdsub, hdegS, hdegS]; omega)
    have := (hg.1 (G - Finsupp.single P 1 - Finsupp.single j 1)).1
    have h3 := Submodule.finrank_mono hle
    rw [hdsub, hdsub, hdegS, hdegS] at h2
    rw [hdsub, hdegS] at h1
    have h3' : (Module.finrank k (LSp (G - Finsupp.single P 1)) : ℤ) ≤
        Module.finrank k (LSp (G - Finsupp.single P 1 - Finsupp.single j 1)) := by
      exact_mod_cast h3
    omega
  obtain ⟨w, hwW, hwU⟩ := subspace_not_finite_union_holds k F W (HPlace k F) (insert P S) U hWU
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hwU P (Finset.mem_insert_self _ _) (U P).zero_mem
  obtain ⟨E₁, hE₁⟩ := hdiv w hw0
  have hlow : ∀ V, -G V + (if V = P then 1 else 0) ≤ E₁ V := by
    intro V
    have := ((hiff hE₁ _).1 hwW) V
    simp only [Finsupp.sub_apply, Finsupp.single_apply] at this
    by_cases h : V = P
    · subst h; simp at this ⊢; omega
    · rw [if_neg (Ne.symm h)] at this; rw [if_neg h]; omega
  have hbad : ∀ j ∈ insert P S, E₁ j + G j < (if j = P then 1 else 0) + 1 := by
    intro j hj
    have hn := hwU j hj
    rw [hUdef] at hn
    simp only at hn
    rw [hiff hE₁] at hn
    push Not at hn
    obtain ⟨V, hV⟩ := hn
    simp only [Finsupp.sub_apply, Finsupp.single_apply] at hV
    by_cases hVj : V = j
    · subst hVj
      by_cases hVP : V = P
      · subst hVP; simp at hV ⊢; omega
      · rw [if_neg (Ne.symm hVP)] at hV; rw [if_neg hVP]; simp at hV; omega
    · exfalso
      have := hlow V
      rw [if_neg (Ne.symm hVj)] at hV
      by_cases hVP : V = P
      · subst hVP; simp at hV this; omega
      · rw [if_neg (Ne.symm hVP)] at hV; rw [if_neg hVP] at this; omega
  refine ⟨w, E₁, ?_, hw0, hE₁, ?_, P, ?_⟩
  · rw [hiff hE₁]
    intro V
    have := hlow V
    split_ifs at this <;> omega
  · intro V
    by_cases hV : V ∈ S
    · right
      have hVP : V ≠ P := fun h => hP (h ▸ hV)
      have h1 := hbad V (Finset.mem_insert_of_mem hV)
      have h2 := hlow V
      rw [if_neg hVP] at h1 h2
      rw [Finsupp.add_apply]
      omega
    · left
      rw [hSdef, Finsupp.mem_support_iff] at hV
      push Not at hV
      exact hV
  · have h1 := hbad P (Finset.mem_insert_self _ _)
    have h2 := hlow P
    rw [if_pos rfl] at h1 h2
    rw [Finsupp.add_apply]
    omega

end G
end PadicSections
