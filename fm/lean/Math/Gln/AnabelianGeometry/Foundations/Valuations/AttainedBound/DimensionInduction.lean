import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

theorem zero_mem_gaussIntegralFunctions (O : ValuationSubring k₁) (z : L) : (0 : L) ∈ gaussIntegralFunctions O z :=
  fun W _ => W.zero_mem

theorem sub_mem_gaussIntegralFunctions {O : ValuationSubring k₁} {z x y : L} (hx : x ∈ gaussIntegralFunctions O z)
    (hy : y ∈ gaussIntegralFunctions O z) : x - y ∈ gaussIntegralFunctions O z :=
  fun W hW => W.sub_mem (hx W hW) (hy W hW)

theorem smul_mem_gaussIntegralFunctions {O : ValuationSubring k₁} {z x : L} {c : k₁} (hc : c ∈ O)
    (hx : x ∈ gaussIntegralFunctions O z) : c • x ∈ gaussIntegralFunctions O z := by
  intro W hW
  have h1 : c ∈ W.comap (algebraMap k₁ L) := hW.1 ▸ hc
  rw [ValuationSubring.mem_comap] at h1
  rw [Algebra.smul_def]
  exact W.mul_mem _ _ h1 (hx W hW)

theorem GrdNineAGlue_of_attain (hA : LinearFormBoundAttained) : IntegralLatticeFree := by
  intro k₁ L _ _ _ p O z hS
  suffices H : ∀ d : ℕ, ∀ U : Submodule k₁ L, FiniteDimensional k₁ U → Module.finrank k₁ U = d →
      (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      ∃ (n : ℕ) (y : Fin n → L), (∀ i, y i ∈ U ∧ y i ∈ gaussIntegralFunctions O z) ∧ LinearIndependent k₁ y ∧
        ∀ x ∈ U, x ∈ gaussIntegralFunctions O z → ∃ c : Fin n → k₁, (∀ i, c i ∈ O) ∧ x = ∑ i, c i • y i by
    intro U hU hUA
    exact H _ U hU rfl hUA
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro U hU hd hUA
  by_cases h0 : U = ⊥
  · refine ⟨0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, ?_⟩
    intro x hx _
    rw [h0, Submodule.mem_bot] at hx
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hx]⟩
  obtain ⟨x0, hx0U, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨δ, hδ⟩ : ∃ δ : Module.Dual k₁ L, δ x0 ≠ 0 := by
    by_contra hc
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff k₁ x0).1
      (fun φ => by_contra fun h => hc ⟨φ, h⟩))
  obtain ⟨y, hyU, hyL, hy⟩ := hA k₁ L p O z hS U hU hUA δ
  have hU₁ : FiniteDimensional k₁ ↥(U ⊓ LinearMap.ker δ) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hlt : Module.finrank k₁ ↥(U ⊓ LinearMap.ker δ) < d := by
    rw [← hd]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left (fun h => hδ ?_)
    have : x0 ∈ U ⊓ LinearMap.ker δ := by rw [h]; exact hx0U
    exact this.2
  obtain ⟨n, y', hy'1, hy'li, hy'sp⟩ :=
    ih _ hlt (U ⊓ LinearMap.ker δ) hU₁ rfl (fun x hx => hUA x hx.1)
  by_cases hδy : δ y = 0
  · refine ⟨n, y', fun i => ⟨(hy'1 i).1.1, (hy'1 i).2⟩, hy'li, ?_⟩
    intro x hx hxL
    obtain ⟨c, _, hc⟩ := hy x hx hxL
    refine hy'sp x ⟨hx, ?_⟩ hxL
    show δ x = 0
    rw [hc, hδy, mul_zero]
  refine ⟨n + 1, Fin.cons y y', ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ⟨hyU, hyL⟩ (fun j => ?_) i
    simp only [Fin.cons_succ]
    exact ⟨(hy'1 j).1.1, (hy'1 j).2⟩
  · rw [linearIndependent_finCons]
    refine ⟨hy'li, fun hmem => hδy ?_⟩
    have hle : Submodule.span k₁ (Set.range y') ≤ LinearMap.ker δ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (hy'1 j).1.2
    exact hle hmem
  · intro x hx hxL
    obtain ⟨c, hcO, hc⟩ := hy x hx hxL
    have hx'U : x - c • y ∈ U ⊓ LinearMap.ker δ := by
      refine ⟨U.sub_mem hx (U.smul_mem c hyU), ?_⟩
      show δ (x - c • y) = 0
      rw [map_sub, map_smul, smul_eq_mul, hc, sub_self]
    have hx'L : x - c • y ∈ gaussIntegralFunctions O z := sub_mem_gaussIntegralFunctions hxL (smul_mem_gaussIntegralFunctions hcO hyL)
    obtain ⟨c', hc'O, hc'⟩ := hy'sp _ hx'U hx'L
    refine ⟨Fin.cons c c', fun i => Fin.cases hcO (fun j => by simpa using hc'O j) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hc']
    abel

end G
end PadicSections
