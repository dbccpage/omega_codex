import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.Sorting

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetParameterOrder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

open GeneralLinearForms.Proofs₂.Sorting₂

theorem exists_pos_int_pair_of_lt {x y : CharacterEntry} (h : IsLinkedBelow ℂ x y) : ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ y.1 = x.1 + p - q ∧ y.2 = x.2 + ((p : ℂ) + q) / 2 := by
  obtain ⟨m, hm⟩ := (lt_iff x y).1 h
  rcases le_total 0 (x.1 - y.1) with hd | hd
  · have e : (((x.1 - y.1).natAbs : ℕ) : ℂ) = (x.1 : ℂ) - y.1 := by
      have : (((x.1 - y.1).natAbs : ℕ) : ℤ) = x.1 - y.1 := Int.natAbs_of_nonneg hd
      have t := congrArg (Int.cast : ℤ → ℂ) this
      rw [Int.cast_natCast] at t
      rw [t]; push_cast; ring
    rw [e] at hm
    refine ⟨1 + m, 1 + m + (x.1 - y.1), by omega, by omega, by omega, ?_⟩
    push_cast; linear_combination -hm
  · have e : (((x.1 - y.1).natAbs : ℕ) : ℂ) = -((x.1 : ℂ) - y.1) := by
      have : (((x.1 - y.1).natAbs : ℕ) : ℤ) = -(x.1 - y.1) := Int.ofNat_natAbs_of_nonpos hd
      have t := congrArg (Int.cast : ℤ → ℂ) this
      rw [Int.cast_natCast] at t
      rw [t]; push_cast; ring
    rw [e] at hm
    refine ⟨1 + m - (x.1 - y.1), 1 + m, by omega, by omega, by omega, ?_⟩
    push_cast; linear_combination -hm

theorem lt_asymm {x y : CharacterEntry} (h : IsLinkedBelow ℂ x y) : ¬ IsLinkedBelow ℂ y x := by
  intro h'
  obtain ⟨p, q, hp, hq, -, e⟩ := exists_pos_int_pair_of_lt h
  obtain ⟨p', q', hp', hq', -, e'⟩ := exists_pos_int_pair_of_lt h'
  have : ((p + q + p' + q' : ℤ) : ℂ) = 0 := by
    push_cast; linear_combination (-2 : ℂ) * e - 2 * e'
  have := Int.cast_eq_zero.1 this
  omega

def G (μ : Measure ℂ) (c : ℂ) (L : List CharacterEntry) : Prop := ∃ L₃ : List CharacterEntry, L₃.length = L.length ∧ Sub μ L.length c L₃ L ∧
  (L₃ : Multiset CharacterEntry).map (rA ℂ) = (L : Multiset CharacterEntry).map (rA ℂ) ∧ (L₃ : Multiset CharacterEntry).map (rB ℂ) = (L : Multiset CharacterEntry).map (rB ℂ) ∧ (L.map fun x => x.1 ^ 2).sum < (L₃.map fun x => x.1 ^ 2).sum

theorem G_trans {μ : Measure ℂ} {c : ℂ} {L L' : List CharacterEntry} (hp : L'.Perm L) (hs : Sub μ L.length c L' L) (h : G μ c L') : G μ c L := by
  obtain ⟨L₃, h1, h2, h3, h4, h5⟩ := h
  have e : (L' : Multiset CharacterEntry) = L := Multiset.coe_eq_coe.2 hp
  rw [hp.length_eq] at h1 h2
  refine ⟨L₃, h1, ?_, by rw [h3, e], by rw [h4, e], ?_⟩
  · intro f hf
    obtain ⟨f1, hf1, e1⟩ := h2 f hf
    obtain ⟨f2, hf2, e2⟩ := hs f1 hf1
    exact ⟨f2, hf2, e1.trans e2⟩
  · rw [← (hp.map fun x => x.1 ^ 2).sum_eq]; exact h5

theorem len2 (A B : List CharacterEntry) (x y : CharacterEntry) : A.length + B.length + 2 = (A ++ x :: y :: B).length := by simp; omega

theorem base (rep : ExponentRepairing) {μ : Measure ℂ} {c : ℂ} (hμ : IsSelfDualMeasure μ) (hc : c ≠ 0) (A B : List CharacterEntry) {u v : CharacterEntry} (h : IsLinkedBelow ℂ u v) : G μ c (A ++ u :: v :: B) := by
  obtain ⟨p, q, hp, hq, e1, e2⟩ := exists_pos_int_pair_of_lt h
  have a1 : rA ℂ ((u.1 + p, u.2 + (p : ℂ) / 2) : CharacterEntry) = rA ℂ v := by simp only [rA_eq_snd_add_half_fst, e1, e2]; push_cast; ring
  have a2 : rB ℂ ((u.1 + p, u.2 + (p : ℂ) / 2) : CharacterEntry) = rB ℂ u := by simp only [rB_eq_snd_sub_half_fst]; push_cast; ring
  have a3 : rA ℂ ((u.1 - q, u.2 + (q : ℂ) / 2) : CharacterEntry) = rA ℂ u := by simp only [rA_eq_snd_add_half_fst]; push_cast; ring
  have a4 : rB ℂ ((u.1 - q, u.2 + (q : ℂ) / 2) : CharacterEntry) = rB ℂ v := by simp only [rB_eq_snd_sub_half_fst, e1, e2]; push_cast; ring
  have s := rep μ c hμ hc A B u v _ _ h a1 a2 a3 a4
  rw [len2 A B u v] at s
  refine ⟨_, by simp, s, ?_, ?_, ?_⟩
  · simp only [Multiset.map_coe, List.map_append, List.map_cons, a1, a3]
    exact Multiset.coe_eq_coe.2 (List.Perm.append_left _ (List.Perm.swap _ _ _))
  · simp only [Multiset.map_coe, List.map_append, List.map_cons, a2, a4]
  · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, e1]
    nlinarith [mul_pos hp hq]

theorem adj (swap : ArchimedeanWhittaker.St_swap) (rep : ExponentRepairing) {μ : Measure ℂ} {c : ℂ} (hμ : IsSelfDualMeasure μ) (hc : c ≠ 0) (A B : List CharacterEntry) {u v : CharacterEntry} (h : IsLinkedBelow ℂ u v ∨ IsLinkedBelow ℂ v u) :
    G μ c (A ++ u :: v :: B) := by
  rcases h with h | h
  · exact base rep hμ hc A B h
  · have s := swap ℂ μ c hμ hc A B u v (lt_asymm h)
    rw [len2 A B u v] at s
    exact G_trans (List.Perm.append_left _ (List.Perm.swap _ _ _)) s (base rep hμ hc A B h)

theorem far (swap : ArchimedeanWhittaker.St_swap) (rep : ExponentRepairing) {μ : Measure ℂ} {c : ℂ} (hμ : IsSelfDualMeasure μ) (hc : c ≠ 0) (B : List CharacterEntry) {u v : CharacterEntry} (h : IsLinkedBelow ℂ u v ∨ IsLinkedBelow ℂ v u) (C : List CharacterEntry) :
    ∀ A, G μ c (A ++ u :: (C ++ v :: B)) := by
  induction C with
  | nil => intro A; exact adj swap rep hμ hc A B h
  | cons m C ih =>
    intro A
    by_cases hm : IsLinkedBelow ℂ u m ∨ IsLinkedBelow ℂ m u
    · exact adj swap rep hμ hc A (C ++ v :: B) hm
    · push Not at hm
      have s := swap ℂ μ c hμ hc A (C ++ v :: B) u m hm.1
      rw [len2 A _ u m] at s
      refine G_trans (List.Perm.append_left _ (List.Perm.swap _ _ _)) s ?_
      have := ih (A ++ [m])
      simpa using this

theorem main : ArchimedeanWhittaker.St_swap → ExponentRepairing → ExponentSortingStep := by
  intro swap rep μ c hμ hc L ⟨x, hx, y, hy, h⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have hne : y ≠ x := by rintro rfl; exact lt_asymm h h
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hy
    have := far swap rep hμ hc t (Or.inr h) s2 s1
    simpa [G] using this
  · rcases List.mem_cons.1 hy with hy | hy
    · exact absurd hy hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hy
      exact far swap rep hμ hc t2 (Or.inl h) t1 s

end GeneralLinearForms.Proofs₂.JacquetParameterOrder
