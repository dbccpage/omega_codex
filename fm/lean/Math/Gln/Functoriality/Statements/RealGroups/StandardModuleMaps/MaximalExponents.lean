import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.BlockConversion
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.StandardModuleInvariants
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
open Classical in
def cls (w : ℂ) (d : ℕ) (z : ℂ) : ℕ := if ∃ m : ℤ, w + d = z + 2 * m then 1 else 0
theorem class_eq_of_add_eq_add_even {w w' : ℂ} {d d' : ℕ} (j : ℤ) (h : w + d = w' + d' + 2 * j) (z : ℂ) : cls w d z = cls w' d' z := by
  unfold cls
  by_cases c : ∃ m : ℤ, w + d = z + 2 * m
  · obtain ⟨m, hm⟩ := c
    rw [if_pos ⟨m, hm⟩, if_pos ⟨m - j, by push_cast; linear_combination hm - h⟩]
  · rw [if_neg c, if_neg fun ⟨m, hm⟩ => c ⟨m + j, by push_cast; linear_combination hm + h⟩]
def Inv (n : ℕ) (u₀ : Fin n → ℂ) (e₀ : Fin n → ℕ) (u : ℕ → ℂ) (e : ℕ → ℕ) : Prop :=
  Finset.univ.val.map (fun i : Fin n => u i) = Finset.univ.val.map u₀ ∧
    ∀ z, ∑ i : Fin n, cls (u i) (e i) z = ∑ i, cls (u₀ i) (e₀ i) z
variable {n : ℕ}
def tau (a : ℕ) (h : a + 1 < n) : Equiv.Perm (Fin n) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩
theorem sw_eq_apply_tau {α : Type} {a : ℕ} (h : a + 1 < n) (F : ℕ → α) (i : Fin n) : sw a F i = F (tau a h i) := by
  simp only [sw, tau, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
theorem cls_fl_eq_cls_tau {a : ℕ} (h : a + 1 < n) (u : ℕ → ℂ) (e : ℕ → ℕ) {k : ℕ} (b : u a - u (a + 1) = -(k : ℂ))
    (c : Odd (k + (e a + e (a + 1)))) (z : ℂ) (i : Fin n) : cls (u i) (fl a e i) z = cls (u (tau a h i)) (e (tau a h i)) z := by
  obtain ⟨t, ht⟩ := c
  simp only [fl, tau, Equiv.swap_apply_def, Fin.ext_iff]
  have ea : (e a : ℂ) = 2 * t + 1 - k - e (a + 1) := by exact_mod_cast (by omega : (e a : ℤ) = 2 * t + 1 - k - e (a + 1))
  split_ifs <;> first | omega | rfl | (rw [show (i : ℕ) = a by omega]; exact class_eq_of_add_eq_add_even (t + 1 - k - (e (a + 1) : ℤ)) (by push_cast; rw [ea]; linear_combination b) z) |
    (rw [show (i : ℕ) = a + 1 by omega]; exact class_eq_of_add_eq_add_even ((e (a + 1) : ℤ) + k - t) (by push_cast; rw [ea]; linear_combination -b) z)
variable {u₀ : Fin n → ℂ} {e₀ : Fin n → ℕ}
theorem inv_sw_of_inv {u : ℕ → ℂ} {e : ℕ → ℕ} {a : ℕ} (h : a + 1 < n) (s : Inv n u₀ e₀ u e) : Inv n u₀ e₀ (sw a u) (sw a e) := by
  refine ⟨?_, fun z => ?_⟩
  · rw [← s.1, show (fun i : Fin n => sw a u i) = (fun i : Fin n => u i) ∘ tau a h from funext (sw_eq_apply_tau h u),
      ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · rw [← s.2 z]
    exact (Finset.sum_congr rfl fun i _ => by rw [sw_eq_apply_tau h u, sw_eq_apply_tau h e]).trans
      (Equiv.sum_comp (tau a h) fun i : Fin n => cls (u i) (e i) z)
theorem inv_fl_of_odd {u : ℕ → ℂ} {e : ℕ → ℕ} {a k : ℕ} (h : a + 1 < n) (b : u a - u (a + 1) = -(k : ℂ))
    (c : Odd (k + (e a + e (a + 1)))) (s : Inv n u₀ e₀ u e) : Inv n u₀ e₀ u (fl a e) := by
  refine ⟨s.1, fun z => ?_⟩
  rw [← s.2 z]
  exact (Finset.sum_congr rfl fun i _ => cls_fl_eq_cls_tau h u e b c z i).trans
    (Equiv.sum_comp (tau a h) fun i : Fin n => cls (u i) (e i) z)
theorem invariant_initial : Inv n u₀ e₀ (fun i => if h : i < n then u₀ ⟨i, h⟩ else 0) (fun i => if h : i < n then e₀ ⟨i, h⟩ else 0) :=
  ⟨by simp, fun z => by simp⟩
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : G ℝ n → V →ₗ[ℂ] V} {dρ : MM n → V →ₗ[ℂ] V}
theorem exMax (X : Ext ℝ) {e₀ : Fin n → ℕ} {u₀ : Fin n → ℂ} (H : AMs ρ dρ (PrincipalSeriesSubmodule₂ (ch e₀ u₀))) :
    ∃ (u : ℕ → ℂ) (e : ℕ → ℕ) (κ : ℕ → ℕ+) (T : Fn n →ₗ[ℂ] V), Inv n u₀ e₀ u e ∧ IsGKMapToModule ρ dρ (RealPrincipalSeriesOfSeq n u e) T ∧ (∃ f ∈ RealPrincipalSeriesOfSeq n u e, T f ≠ 0) ∧
      (∀ a, Asc n u a → ¬ Asc n u (a + 1)) ∧ (∀ i j, i ≤ j → j < n → cen n u j ≤ cen n u i) ∧
      ∀ a (h : Asc n u a), u a - u (a + 1) = -(κ a : ℕ) ∧ Odd (κ a + (e a + e (a + 1))) ∧
        KillsBoundedWeights (adj a h.1) (κ a) (RealPrincipalSeriesOfSeq n u e) T := by
  let S (u : ℕ → ℂ) (e : ℕ → ℕ) := AMs ρ dρ (RealPrincipalSeriesOfSeq n u e) ∧ (∀ i < n, u i ∈ Set.range u₀) ∧ Inv n u₀ e₀ u e
  have o {u : ℕ → ℂ} {a} (h : a + 1 < n) (s : ∀ i < n, u i ∈ Set.range u₀) : ∀ i < n, sw a u i ∈ Set.range u₀ :=
    fun i l => by unfold sw; split_ifs <;> exact s _ (by omega)
  have r1 (u e a) (h : a + 1 < n) (s : S u e) (l : ¬ IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))) : S (sw a u) (sw a e) :=
    ⟨r1A X (isAdjacentSwap_swap h e) (isAdjacentSwap_swap h u) l s.1, o h s.2.1, inv_sw_of_inv h s.2.2⟩
  have Gm : Game n S := ⟨r1, fun u e a h s l => by
    by_cases c : IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))
    swap; · exact .inl (r1 u e a h s c)
    obtain ⟨k, b, c⟩ := exists_sub_eq_neg_of_isLinkedParameterPair c l
    obtain ⟨T, t, f, hf, f0⟩ := s.1
    exact (r2A X (isAdjacentSwap_swap h e) (isAdjacentSwap_swap h u) b c t).imp (⟨·, o h s.2.1, inv_sw_of_inv h s.2.2⟩) fun K => ⟨abstractMap_flip (p := adj a h) X
      (fun c x y => (fl_apply_of_ne _ (fun z => x (Fin.ext z)) fun z => y (Fin.ext z)).symm) (fl_apply_of_eq _ (.inl rfl)) (fl_apply_of_eq _ (.inr rfl))
      b c t K hf f0, s.2.1, inv_fl_of_odd h b c s.2.2⟩⟩
  have fin : (pot n '' {u | ∃ e, S u e}).Finite :=
    ((Set.Finite.pi' fun _ : Fin n => Set.finite_range u₀).image fun v => -∑ i : Fin n, ((i : ℕ) : ℝ) * (v i).re).subset (by
      rintro _ ⟨u, ⟨e, s⟩, rfl⟩
      exact ⟨fun i => u i, fun i => s.2.1 i i.2, by rw [pot, Finset.sum_range]⟩)
  obtain ⟨_, ⟨u, s, rfl⟩, mx⟩ := fin.exists_maximal ⟨_, fun i => if h : i < n then u₀ ⟨i, h⟩ else 0,
    ⟨fun i => if h : i < n then e₀ ⟨i, h⟩ else 0, by simpa [RealPrincipalSeriesOfSeq] using H, fun i l => by simp [l], invariant_initial⟩, rfl⟩
  replace mx (v) (h : ∃ e, S v e) : pot n v ≤ pot n u := (le_total _ _).elim id (mx ⟨v, h, rfl⟩)
  have na (a) (h : Asc n u a) (h' : Asc n u (a + 1)) : False := (Gm.two s mx h'.1 h.2).not_gt h'.2
  obtain ⟨e, s'⟩ := id s
  obtain ⟨T, t, z⟩ := s'.1
  have nw (a) (h : Asc n u a) (e) : ¬ S (sw a u) e := fun c => by
    have := mx _ ⟨_, c⟩; rw [pot_sw_eq_add_sub h.1] at this; linarith [h.2]
  have (a : ℕ) : ∃ k : ℕ+, ∀ h : Asc n u a, u a - u (a + 1) = -(k : ℕ) ∧ Odd (k + (e a + e (a + 1))) ∧
      KillsBoundedWeights (adj a h.1) k (RealPrincipalSeriesOfSeq n u e) T := by
    by_cases h : Asc n u a
    swap; · exact ⟨1, fun x => absurd x h⟩
    obtain ⟨k, b, c⟩ := exists_sub_eq_neg_of_isLinkedParameterPair (by_contra fun c => nw a h _ (r1 u e a h.1 s' c)) h.2.le
    exact ⟨k, fun _ => ⟨b, c, (r2A X (isAdjacentSwap_swap h.1 e) (isAdjacentSwap_swap h.1 u) b c t).resolve_left fun m => nw a h _ ⟨m, o h.1 s'.2.1, inv_sw_of_inv h.1 s'.2.2⟩⟩⟩
  choose κ hκ using this
  refine ⟨u, e, κ, T, s'.2.2, t, z, na, fun i j l => ?_, hκ⟩
  induction j, l using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    refine fun l => le_trans ?_ (ih (by omega))
    have w : (∃ a, j + 1 = a + 1 ∧ Asc n u a) ↔ Asc n u j := by simp
    simp only [cen, Nat.add_sub_cancel]
    by_cases a : Asc n u j
    · rw [if_neg (na j a), if_pos a, if_pos (w.2 a)]
    have a' : (u (j + 1)).re ≤ (u j).re := by by_contra! c; exact a ⟨l, c⟩
    rw [if_neg a, if_neg (mt w.1 a)]
    split_ifs with b c c
    · obtain ⟨j, rfl, c⟩ := c
      have := Gm.c22 s mx b.1 c.2 b.2
      simp only [Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]; linarith
    · have := Gm.c12 s mx b.1 b.2
      simp only [add_assoc, Nat.reduceAdd]; linarith
    · obtain ⟨j, rfl, c⟩ := c
      have := Gm.c21 s mx l c.2
      simp only [Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]; linarith
    · exact a'
end InducedModule.StandardModuleInvariants
