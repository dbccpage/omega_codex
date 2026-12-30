import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.StandardBrackets
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.MagnusWitt
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeMagnus

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open NrLE

theorem lwF_mem {d j : ℕ} {w : List (Fin d)} (hL : LyndonWordBrackets.IsLyndon w) (hl : w.length = j) :
    w ∈ lyndonWordsFinset d j := by
  classical
  unfold lyndonWordsFinset
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨fun i => w.get (Fin.cast hl.symm i), Finset.mem_univ _, ?_⟩, hL⟩
  subst hl
  simp

section
variable {E : Type} [Group E]

theorem lcsClass_list_prod_zpow_eq_sum {d : ℕ} (k : ℕ) (s : List (Fin d) → E) (a : List (Fin d) → ℤ) :
    ∀ ws : List (List (Fin d)), (∀ w ∈ ws, s w ∈ lcsTerm E k) →
      (ws.map fun w => s w ^ a w).prod ∈ lcsTerm E k ∧
        lcsClass E k (ws.map fun w => s w ^ a w).prod =
          (ws.map fun w => a w • lcsClass E k (s w)).sum
  | [], _ => ⟨one_mem _, by simp [lcsClass_one]⟩
  | w :: ws, h => by
    obtain ⟨m, e⟩ := lcsClass_list_prod_zpow_eq_sum k s a ws (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hw := h w List.mem_cons_self
    refine ⟨by simp only [List.map_cons, List.prod_cons]; exact mul_mem (zpow_mem hw _) m, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [lcsClass_mul E k (zpow_mem hw _) m, lcsClass_zpow E k hw, e]

variable (E) in
def gradedLieInclusion (k : ℕ) : lcsQuotientAdd E k →+ lcsGradedLieRing E :=
  DFinsupp.singleAddHom (fun i => lcsQuotientAdd E i) k

theorem exists_lyndon_standardCommutator_prod_mul {d : ℕ} (x : Fin d → E) (hx : Subgroup.closure (Set.range x) = ⊤) (k : ℕ)
    (y : E) (hy : y ∈ lcsTerm E k) :
    ∃ a : List (Fin d) → ℤ, ∃ r ∈ lcsTerm E (k + 1),
      y = ((lyndonWordsList d (k + 1)).map fun w => standardCommutator x w ^ a w).prod * r := by
  classical
  have hD : lcsGradedClass k y ∈ LyndonWordBrackets.D ℤ (lcsLetter x) (k + 1) := single_lcsClass_mem_degree_span_of_generates x hx k y hy
  have hS : lcsGradedClass k y ∈ Submodule.span ℤ (LyndonWordBrackets.std (lcsLetter x) '' {w | LyndonWordBrackets.IsLyndon w ∧ w.length = k + 1}) :=
    LyndonWordBrackets.leaves.span ℤ (Fin d) (lcsGradedLieRing E) (lcsLetter x) (k + 1) hD
  rw [Finsupp.mem_span_image_iff_linearCombination] at hS
  obtain ⟨l, hl, hlc⟩ := hS
  have hmem : ∀ w ∈ lyndonWordsList d (k + 1), standardCommutator x w ∈ lcsTerm E k := by
    intro w hw
    rw [lyndonWordsList_eq_toList, Finset.mem_toList] at hw
    obtain ⟨hL, hlen⟩ := isLyndon_and_length_eq_of_mem_lyndonWordsFinset hw
    have := (standardBracket_eq_single_lcsClass_standardCommutator x w hL.1).1
    rwa [hlen, Nat.add_sub_cancel] at this
  have hstd : ∀ w ∈ lyndonWordsFinset d (k + 1),
      LyndonWordBrackets.std (lcsLetter x) w = lcsGradedClass k (standardCommutator x w) := by
    intro w hw
    obtain ⟨hL, hlen⟩ := isLyndon_and_length_eq_of_mem_lyndonWordsFinset hw
    have := (standardBracket_eq_single_lcsClass_standardCommutator x w hL.1).2
    rw [hlen, Nat.add_sub_cancel] at this
    exact this
  obtain ⟨hPm, hPc⟩ := lcsClass_list_prod_zpow_eq_sum k (standardCommutator x) (fun w => l w) _ hmem
  set P := ((lyndonWordsList d (k + 1)).map fun w => standardCommutator x w ^ l w).prod with hP
  have e1 : lcsGradedClass k y = ∑ w ∈ l.support, l w • LyndonWordBrackets.std (lcsLetter x) w := by
    rw [← hlc, Finsupp.linearCombination_apply]; rfl
  have e2 : ∑ w ∈ l.support, l w • LyndonWordBrackets.std (lcsLetter x) w =
      ∑ w ∈ lyndonWordsFinset d (k + 1), l w • LyndonWordBrackets.std (lcsLetter x) w := by
    apply Finset.sum_subset
    · intro w hw
      have h := (Finsupp.mem_supported ℤ l).mp hl hw
      exact lwF_mem h.1 h.2
    · intro w _ hw
      rw [Finsupp.notMem_support_iff.mp hw, zero_smul]
  have e3 : ∑ w ∈ lyndonWordsFinset d (k + 1), l w • LyndonWordBrackets.std (lcsLetter x) w =
      ∑ w ∈ lyndonWordsFinset d (k + 1), l w • lcsGradedClass k (standardCommutator x w) :=
    Finset.sum_congr rfl (fun w hw => by rw [hstd w hw])
  have e4 : ∑ w ∈ lyndonWordsFinset d (k + 1), l w • lcsGradedClass k (standardCommutator x w) =
      lcsGradedClass k P := by
    have hψ : ∀ g, lcsGradedClass k g = gradedLieInclusion E k (lcsClass E k g) := fun _ => rfl
    rw [hψ P, hPc, lyndonWordsList_eq_toList, Finset.sum_map_toList, map_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [map_zsmul, hψ]
  have key : lcsClass E k P = lcsClass E k y := by
    have h := (e4.symm.trans (e3.symm.trans (e2.symm.trans e1.symm)))
    exact DFinsupp.single_injective h
  refine ⟨fun w => l w, P⁻¹ * y, inv_mul_mem_lcsTerm_succ_of_lcsClass_eq E k hPm hy key, ?_⟩
  show y = P * (P⁻¹ * y)
  rw [mul_inv_cancel_left]

end

theorem map_standardCommutatorAux {G Q : Type} [Group G] [Group Q] (φ : G →* Q) {X : Type} [LinearOrder X]
    (x : X → G) : ∀ (n : ℕ) (w : List X), φ (standardCommutatorAux x n w) = standardCommutatorAux (fun i => φ (x i)) n w
  | 0, _ => by simp [standardCommutatorAux]
  | _ + 1, [] => by simp [standardCommutatorAux]
  | _ + 1, [a] => by simp [standardCommutatorAux]
  | n + 1, w@(_ :: _ :: _) => by
    simp only [standardCommutatorAux, map_mul, map_inv]
    rw [map_standardCommutatorAux φ x n, map_standardCommutatorAux φ x n]

theorem lcs_surj {G Q : Type} [Group G] [Group Q] (φ : G →* Q)
    (hφ : Function.Surjective φ) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map φ = (⊤ : Subgroup Q).lowerCentralSeries n := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective φ hφ]

theorem standardCommutatorsSpanGraded_holds : StandardCommutatorsSpanGraded := by
  intro l _ G _ _ _ _ _ _ d x hfree _ j hj y hy U hU hUn
  set φ : G →* G ⧸ U := QuotientGroup.mk' U with hφdef
  have hsurj : Function.Surjective φ := QuotientGroup.mk'_surjective U
  have hclosed : ∀ K : Subgroup (G ⧸ U), IsClosed ((K.comap φ : Subgroup G) : Set G) := by
    intro K
    refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun u hu => ?_) hU)
    show φ u ∈ K
    rw [hφdef, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu]
    exact one_mem K
  have hK : Subgroup.closure (Set.range x) ≤
      (Subgroup.closure (Set.range fun i => φ (x i))).comap φ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have hall : ∀ g : G, g ∈ (Subgroup.closure (Set.range fun i => φ (x i))).comap φ := by
    intro g
    have hsub := closure_minimal hK (hclosed _)
    rw [hfree.1.closure_eq] at hsub
    exact hsub (Set.mem_univ g)
  have hx : Subgroup.closure (Set.range fun i => φ (x i)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := hsurj q
    exact hall g
  have hy' : φ y ∈ lcsTerm (G ⧸ U) (j - 1) := by
    have h1 : (⊤ : Subgroup G).lowerCentralSeries (j - 1) ≤
        (lcsTerm (G ⧸ U) (j - 1)).comap φ := lowerCentralSeries_le_comap φ (j - 1)
    have h2 : (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j - 1)).topologicalClosure ≤
        (lcsTerm (G ⧸ U) (j - 1)).comap φ :=
      Subgroup.topologicalClosure_minimal _ h1 (hclosed _)
    exact h2 hy
  obtain ⟨a, r, hr, hyr⟩ := exists_lyndon_standardCommutator_prod_mul (fun i => φ (x i)) hx (j - 1) (φ y) hy'
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1] at hr hyr
  have hr' : r ∈ ((⊤ : Subgroup G).lowerCentralSeries j).map φ := by
    rw [lcs_surj φ hsurj]; exact hr
  obtain ⟨r0, hr0, rfl⟩ := hr'
  set P := ((lyndonWordsList d j).map fun w => standardCommutator x w ^ a w).prod with hPdef
  have hP : φ P = ((lyndonWordsList d j).map fun w => standardCommutator (fun i => φ (x i)) w ^ a w).prod := by
    rw [hPdef, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, map_zpow]
    unfold standardCommutator
    rw [map_standardCommutatorAux]
  have hu : φ ((P * r0)⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, map_mul, hP, hyr]
    group
  refine ⟨a, r0, ?_, (P * r0)⁻¹ * y, (QuotientGroup.eq_one_iff _).mp hu,
    (mul_inv_cancel_left _ _).symm⟩
  show r0 ∈ (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j + 1 - 1)).topologicalClosure
  rw [Nat.add_sub_cancel]
  exact Subgroup.le_topologicalClosure _ hr0

end GenusZeroPrimeToP
end G
end PadicSections
