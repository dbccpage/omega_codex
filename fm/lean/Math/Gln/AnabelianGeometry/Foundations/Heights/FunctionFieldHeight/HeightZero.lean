import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Invariance
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.FieldOfDefinition

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem height_zero_of (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hPs : ThetaFunctionFourthStatement) : HtZ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y hy hx0
  set L := k0 K k Ω with hLdef
  have hC := hC0 p K k Ω hp hU
  have hCl : IsAlgClosedFiniteTrdeg L := hC.1
  obtain ⟨E, hE, hτE, hfl⟩ := exists_isFunField_containing_fieldOfDefinition hU T hT τ hτ y hy
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p ∣ 2
    · refine ⟨3, by simp, fun h3 => ?_⟩
      have : p ∣ 1 := by
        have := Nat.dvd_sub h3 h2
        simpa using this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · exact ⟨2, by simp, h2⟩
  have hm2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  obtain ⟨N, ψ, hsec, hbpf, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hA0 : T.IsFixedOverSubfield L 0 := fun σ _ => smul_zero σ
  have hn : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  have hB : IsBasePointFreeFamily k T (m ^ 2) 0 ψ := ⟨hn, hA0, hsec, hbpf⟩
  obtain ⟨c, a, hψ, ha⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hB y E hfl
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨D, ⟨hD, -⟩, -, hdeg0, -⟩ := hPj k Ω E E le_rfl (Fin N) a hE hE ha
  have h2D := hx0 E hE hτE hfl (m ^ 2) 0 N ψ c a D hB hψ hD
  have hD0 : D.deg = 0 := by
    have : (2 * D.deg : ℚ) = 0 := by rw [h2D]; ring
    exact_mod_cast (by linarith : (D.deg : ℚ) = 0)
  have hrat := hdeg0 hD0
  obtain ⟨j0, hj0⟩ : ∃ j, a j ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact ha (funext hne)
  have hψ0 : ψ j0 y ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hbpf y
    have hc : c = 0 := by
      rw [hψ j0] at h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exact absurd (Subtype.ext h1) hj0
    exact hj (by rw [hψ j, hc, zero_mul])
  have hr : ∀ i, ∃ d : k, ψ i y = algebraMap k Ω d * ψ j0 y := by
    intro i
    obtain ⟨d, hd⟩ := hrat i j0
    refine ⟨d, ?_⟩
    have h1 : ((a i : Ω) / (a j0 : Ω)) = algebraMap k Ω d := by
      have := congrArg (fun z : E => (z : Ω)) hd
      simp only [IntermediateField.coe_div] at this
      rw [← this]
      rfl
    have hj0' : (a j0 : Ω) ≠ 0 := fun h => hj0 (Subtype.ext h)
    rw [hψ i, hψ j0, ← h1]
    field_simp
  intro b hb
  refine (hC.2.1 L hCl).2 b fun σ hσ => ?_
  have hS := hS0a p K k Ω hp hU h T hT L hCl
  obtain ⟨B, hBfx, hsum, hne⟩ := hS.2.2.2 (m ^ 2) 0 {y, σ • y} hn hA0
  have hny : T.ThetaTranslateProduct B y ≠ 0 := hne y (by simp)
  have hnσ : T.ThetaTranslateProduct B (σ • y) ≠ 0 := hne (σ • y) (by simp)
  set α := T.ThetaTranslateProduct B (σ • y) * σ (ψ j0 y / T.ThetaTranslateProduct B y) / ψ j0 y with hα
  have hall : ∀ i, ψ i (σ • y) = α * ψ i y := by
    intro i
    obtain ⟨d, hd⟩ := hr i
    have hR := ((hsec i B hBfx hsum).1 y hny).2.2 σ hσ
    have hdL : σ (algebraMap k Ω d) = algebraMap k Ω d := hσ _ ⟨d, rfl⟩
    simp only at hR
    have e1 : ψ i (σ • y) = T.ThetaTranslateProduct B (σ • y) * σ (ψ i y / T.ThetaTranslateProduct B y) := by
      rw [← hR]; field_simp
    rw [e1, hd, mul_div_assoc, map_mul, hdL, hα]
    field_simp
  have hmem := hsep y (σ • y) α hall
  exact hT.o5f y σ hmem b hb

end PadicSections.G.ZarhinThetaJacobians
