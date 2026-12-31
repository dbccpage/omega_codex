import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.PointMultisets

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace PointExtensionValues

open SupportedGroupRingBracket BracketAtFixedPoints UnitMultisetProductFrobeniusPow PointwiseUnitMultisets

theorem sum_getD {α β : Type*} [AddCommMonoid β] (f : α → β) (d : α) :
    ∀ L : List α, ∑ i ∈ Finset.range L.length, f (L.getD i d) = (L.map f).sum
  | [] => by simp
  | x :: L => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD f d L]
    simp [add_comm]

theorem prod_getD {α β : Type*} [CommMonoid β] (f : α → β) (d : α) :
    ∀ L : List α, ∏ i ∈ Finset.range L.length, f (L.getD i d) = (L.map f).prod
  | [] => by simp
  | x :: L => by
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ← prod_getD f d L]
    simp [mul_comm]

theorem sum_fin {α β : Type*} [AddCommMonoid β] (f : α → β) (d : α) (M : Multiset α) (c : ℕ)
    (h : Multiset.card M = c) : ∑ a : Fin c, f (M.toList.getD a d) = (M.map f).sum := by
  have hl : M.toList.length = c := by rw [Multiset.length_toList, h]
  subst hl
  rw [← Finset.sum_range (fun i => f (M.toList.getD i d)), sum_getD]
  conv_rhs => rw [← Multiset.coe_toList M]
  rw [Multiset.map_coe, Multiset.sum_coe]

theorem prod_fin {α β : Type*} [CommMonoid β] (f : α → β) (d : α) (M : Multiset α) (c : ℕ)
    (h : Multiset.card M = c) : ∏ a : Fin c, f (M.toList.getD a d) = (M.map f).prod := by
  have hl : M.toList.length = c := by rw [Multiset.length_toList, h]
  subst hl
  rw [← Finset.prod_range (fun i => f (M.toList.getD i d)), prod_getD]
  conv_rhs => rw [← Multiset.coe_toList M]
  rw [Multiset.map_coe, Multiset.prod_coe]

theorem geo (x j : ℕ) (hx : 1 ≤ x) : (x - 1) * ∑ i ∈ Finset.range j, x ^ i = x ^ j - 1 := by
  have h := geom_sum_mul (x : ℤ) j
  have h1 : 1 ≤ x ^ j := Nat.one_le_pow _ _ hx
  zify [hx, h1]
  linear_combination h

variable (X : ExponentCalculusContext p l n π)

theorem typeFamilyOnPlaces_fHyp_of_HB (hB : ExponentCalculusHypotheses X) : GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces X.C X.PL X.ze X.m X.b) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB; exact h

theorem place_deg_eq_one_of_isAlgClosed {k F : Type} [Field k] [hk : IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (V : HPlace k F) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 V

theorem deg1 (hB : ExponentCalculusHypotheses X) (s : {s // s ∈ X.PL}) (V : HPlace (kF (K := K) p) (X.C.L s.1)) : V.deg = 1 := by
  have hF := typeFamilyOnPlaces_fHyp_of_HB X hB
  have hac : IsAlgClosed (kF (K := K) p) := hF.1.1
  have hfun : IsFunField (kF (K := K) p) (X.C.L s.1) := (hF.1.2.2.2.2.2 s).1
  exact place_deg_eq_one_of_isAlgClosed (hk := hac) hfun V

theorem valAt_spec (hB : ExponentCalculusHypotheses X) (s : {s // s ∈ X.PL}) (V : HPlace (kF (K := K) p) (X.C.L s.1)) (y : X.C.L s.1) :
    ValAt V y (valAt V y) := by
  unfold valAt
  rw [dif_pos (PadicSections.G.DefinableFunctionsPart1.valAt_exists (deg1 X hB s V) y)]
  exact (PadicSections.G.DefinableFunctionsPart1.valAt_exists (deg1 X hB s V) y).choose_spec

theorem degree_mul_mem_fixedPointsWithPlaces {r N : ℕ} (hH : (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).HasPeriodicPoints) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n r N)
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n r N) (j : ℕ) (hj : 1 ≤ j) :
    (⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, t.2⟩ : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n r N) ∈
      FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n r N := by
  refine ⟨⟨hH.1.2.1 _ _ _ ht.1.1 hj, ht.1.2.1, fun i => ?_⟩, fun i => ?_⟩
  · show (CurveFamilyPointData X.C X.PL X.Gla X.m X.b).fr t.1.1 (t.1.2.1 * j) (t.1.2.2 i) = t.1.2.2 i
    rw [hH.1.2.2.1 _ _ _ ht.1.1 hj]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (ht.1.2.2 i) j
  · show Equiv.sumCongr 1 ((CurveFamilyPointData X.C X.PL X.Gla X.m X.b).fr t.1.1 (t.1.2.1 * j)) (t.2 i) = t.2 i
    rw [hH.1.2.2.1 _ _ _ ht.1.1 hj, ← sumCongr_pow]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (ht.2 i) j

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)

open Classical in
def stepPlaceValue (i : ι) {N : ℕ}
    (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) :
    (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p :=
  fun s x => be s (fun j => x (Fin.castSucc j)) *
    (if x (Fin.last (X.r₀ + N)) = Sum.elim (X.C.S s.1) (fun j => x (Fin.castAdd (N + 1) j)) X.c then 0 else
      valAt (x (Fin.last (X.r₀ + N))) (H i s (fun j => x (Fin.castAdd (N + 1) j))))

open Classical in
theorem extendedValue_mem (hB : ExponentCalculusHypotheses X) (hHi : ∀ i, H i ∈ LXf X.C X.PL X.ze X.m X.b X.r₀) (i : ι) {N : ℕ}
    (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (hbe : be ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + N)) :
    stepPlaceValue X H i be ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1)) := by
  obtain ⟨hpull, hpullL, -, -, hval, -, -, -, hring, hone, -, -, -, -, hco, hcu, -⟩ := X5_of_HB X hB
  have h0 : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
      be s (fun j => x (Fin.castSucc j))) ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1)) :=
    hpull (X.r₀ + N) (X.r₀ + (N + 1)) Fin.castSucc be hbe
  have hf : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
      H i s (fun j => x (Fin.castAdd (N + 1) j))) ∈ LXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1)) :=
    hpullL X.r₀ (X.r₀ + (N + 1)) (Fin.castAdd (N + 1)) (H i) (hHi i)
  have hv : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
      valAt (x (Fin.last (X.r₀ + N))) (H i s (fun j => x (Fin.castAdd (N + 1) j)))) ∈
        DXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1)) :=
    hval _ _ hf (Fin.last (X.r₀ + N)) _ (fun s x => valAt_spec X hB s _ _)
  have hind : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
      if x (Fin.last (X.r₀ + N)) = Sum.elim (X.C.S s.1) (fun j => x (Fin.castAdd (N + 1) j)) X.c then
        (1 : kF (K := K) p) else 0) ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1)) := by
    rcases hc : X.c with c0 | a
    · have e : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
          if x (Fin.last (X.r₀ + N)) = Sum.elim (X.C.S s.1) (fun j => x (Fin.castAdd (N + 1) j)) (Sum.inl c0) then
            (1 : kF (K := K) p) else 0) =
          fun s x => if x (Fin.last (X.r₀ + N)) = X.C.S s.1 c0 then (1 : kF (K := K) p) else 0 := by
        funext s x
        by_cases h : x (Fin.last (X.r₀ + N)) = X.C.S s.1 c0 <;> simp [h]
      rw [e]; exact hcu _ _ c0
    · have e : (fun (s : {s // s ∈ X.PL}) (x : Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) =>
          if x (Fin.last (X.r₀ + N)) = Sum.elim (X.C.S s.1) (fun j => x (Fin.castAdd (N + 1) j)) (Sum.inr a) then
            (1 : kF (K := K) p) else 0) =
          fun s x => if x (Fin.last (X.r₀ + N)) = x (Fin.castAdd (N + 1) a) then (1 : kF (K := K) p) else 0 := by
        funext s x
        by_cases h : x (Fin.last (X.r₀ + N)) = x (Fin.castAdd (N + 1) a) <;> simp [h]
      rw [e]; exact hco _ _ _
  have e : stepPlaceValue X H i be = fun s x => be s (fun j => x (Fin.castSucc j)) *
      ((1 + -(if x (Fin.last (X.r₀ + N)) = Sum.elim (X.C.S s.1) (fun j => x (Fin.castAdd (N + 1) j)) X.c then
        (1 : kF (K := K) p) else 0)) * valAt (x (Fin.last (X.r₀ + N))) (H i s (fun j => x (Fin.castAdd (N + 1) j)))) := by
    funext s x
    simp only [stepPlaceValue]
    split_ifs <;> simp
  rw [e]
  exact (hring _ _ h0 _ (hring _ _ (hring _ _ (hone _) _ (hring _ _ hind _ hind).2.2.1).1 _ hv).2.1).2.1

end PointExtensionValues
end HR
end G
end PadicSections
