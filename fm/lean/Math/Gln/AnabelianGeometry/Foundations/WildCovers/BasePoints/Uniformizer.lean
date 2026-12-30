import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RationalValues

universe u

namespace PadicSections
namespace Y

theorem Unif_sep {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q γ δ : Γ}
    (hq0 : 0 < q) (hq1 : q < 1) (hγ : q ≤ γ) (hδ1 : δ < 1) (hδ : q ≤ δ) (hγ1 : γ < 1)
    {m n : ℤ} (h : q ^ m * γ = q ^ n * δ) : γ = δ := by
  have hq0' : q ≠ 0 := hq0.ne'
  have key : ∀ {m n : ℤ} {γ δ : Γ}, δ < 1 → q ≤ γ → q ^ m * γ = q ^ n * δ → ¬ m < n := by
    intro m n γ δ hδ1 hγ h hmn
    have e : γ = q ^ (n - m) * δ := by
      rw [zpow_sub₀ hq0', div_eq_mul_inv, mul_comm (q ^ n), mul_assoc, ← h, ← mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero _ hq0'), one_mul]
    have h1 : q ^ (n - m) ≤ q ^ (1 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    rw [zpow_one] at h1
    have h2 : q ^ (n - m) * δ ≤ q * δ := mul_le_mul_left h1 δ
    have h3 : q * δ < q := mul_lt_of_lt_one_right hq0 hδ1
    have h4 : γ < q := by rw [e]; exact h2.trans_lt h3
    exact absurd hγ (not_le.2 h4)
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd hmn (key hδ1 hγ h)
  · exact mul_left_cancel₀ (zpow_ne_zero _ hq0') h
  · exact absurd hmn (key hγ1 hδ h.symm)

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_isUnif_of_isFunField₆ (hF : PadicSections.B.IsFunField k F) (V : PadicSections.B.HPlace k F) :
    ∃ t : F, PadicSections.B.IsUnif V t := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun y _ => h y)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have ha1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  set x := a⁻¹ with hxdef
  have hx0 : x ≠ 0 := inv_ne_zero ha0
  have hx1 : V.1.valuation x < 1 := by
    rw [hxdef, map_inv₀]; exact inv_lt_one_of_one_lt₀ ha1
  have hv0 : 0 < V.1.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx0
  have htr : Transcendental k x := by
    intro halg
    obtain ⟨c, hc⟩ := hF.2.2 x halg
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by rw [← hc, map_zero])
    have := place_valuation_algebraMap_eq_one₂₇ V hc0
    rw [hc] at this
    exact (ne_of_lt hx1) this
  set K := IntermediateField.adjoin k ({x} : Set F)
  have : FiniteDimensional K F := Fin_fd hF htr
  set S : Set V.1.ValueGroup :=
    {γ | ∃ b : F, V.1.valuation b = γ ∧ V.1.valuation x ≤ γ ∧ γ < 1} with hSdef
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K F + 1)
    have hmem : ∀ γ : T, γ.1 ∈ S := fun γ => hTS γ.2
    let r : T → F := fun γ => (hmem γ).choose
    have hr : ∀ γ : T, V.1.valuation (r γ) = γ.1 ∧ V.1.valuation x ≤ γ.1 ∧ γ.1 < 1 :=
      fun γ => (hmem γ).choose_spec
    have hli : LinearIndependent K r := by
      rw [linearIndependent_iff']
      intro s g hsum i0 hi0
      by_contra hg0
      set s' := s.filter (fun i => g i ≠ 0)
      have hsum' : ∑ i ∈ s', g i • r i = 0 := by
        rw [Finset.sum_filter_of_ne (fun i _ h => by intro hgi; exact h (by rw [hgi, zero_smul]))]
        exact hsum
      have hne : s'.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, hg0⟩⟩
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s' (fun i => V.1.valuation (g i • r i)) hne
      have hval : ∀ i ∈ s', ∃ n : ℤ, V.1.valuation (g i • r i) = V.1.valuation x ^ n * i.1 := by
        intro i hi
        have hgi : (g i : F) ≠ 0 := by
          intro h; exact (Finset.mem_filter.1 hi).2 (by exact_mod_cast h)
        obtain ⟨n, hn⟩ := Val_adj V hx0 hx1 (g i).2 hgi
        refine ⟨n, ?_⟩
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, hn, (hr i).1]
      have hlt : ∀ i ∈ s' \ {j}, V.1.valuation (g i • r i) < V.1.valuation (g j • r j) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
        refine lt_of_le_of_ne (hjmax i hi.1) ?_
        intro heq
        obtain ⟨n, hn⟩ := hval i hi.1
        obtain ⟨m, hm⟩ := hval j hj
        rw [hn, hm] at heq
        have := Unif_sep hv0 hx1 (hr i).2.1 (hr j).2.2 (hr j).2.1 (hr i).2.2 heq
        exact hi.2 (Subtype.ext this)
      have hv := Valuation.map_sum_eq_of_lt V.1.valuation hj hlt
      rw [hsum', map_zero] at hv
      obtain ⟨m, hm⟩ := hval j hj
      rw [hm] at hv
      have hj1 : (0 : V.1.ValueGroup) < j.1 := hv0.trans_le (hr j).2.1
      exact (mul_ne_zero (zpow_ne_zero _ hv0.ne') hj1.ne') hv.symm
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hTc] at hcard
    omega
  have hSne : S.Nonempty := ⟨V.1.valuation x, x, rfl, le_rfl, hx1⟩
  obtain ⟨γ, hγS, hγmax⟩ := Set.exists_max_image S id hSfin hSne
  obtain ⟨t, ht, hxt, ht1⟩ := hγS
  refine ⟨t, ht ▸ ht1, fun b hb => ?_⟩
  rw [ht]
  by_cases hxb : V.1.valuation x ≤ V.1.valuation b
  · exact hγmax _ ⟨b, rfl, hxb, hb⟩
  · exact (lt_of_not_ge hxb).le.trans hxt

end Y
end PadicSections
