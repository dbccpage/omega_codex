import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InducedIrreducible
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.IsobaricSums
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
section
namespace InducedModule
open AutomorphicRepComparison (AutomorphicHypotheses Models CuspidalModelLifting FormalSumModelLifting)
def BrI : Prop := AutomorphicHypotheses → Models → CuspidalModelLifting → FormalSumModelLifting → UnitaryInducedIrreducible → LanglandsQuotient.IrrComplex ∧ (PeelableUniqueMaximalSubmodule → LanglandsQuotient.IrrRegular) ∧
  (UniqueIrreducibleQuotients NoRep → LanglandsQuotient.IrrMultFree) ∧ (UniqueIrreducibleQuotients (fun _ => True) → LanglandsQuotient.IrrAll)
end InducedModule
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ModelComparison₃
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
theorem res_add (a b : Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (a + b) = restrictRealParameterToComplex a + restrictRealParameterToComplex b := by
  simp [restrictRealParameterToComplex, Multiset.add_bind]
theorem mem_right {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a : SymmetricPowerDeduction.RI × ℝ} {c : ℕ+ × ℝ} (ha : a.1 = .inr c) (h : a ∈ φ) :
    ((((c.1 : ℕ) : ℤ), (a.2 : ℂ) + c.2 * Complex.I) : ℤ × ℂ) ∈ restrictRealParameterToComplex φ :=
  Multiset.mem_bind.2 ⟨a, h, by simp [ha]⟩
theorem count_le {a : SymmetricPowerDeduction.RI × ℝ} {c : ℕ+ × ℝ} (ha : a.1 = .inr c) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    φ.count a ≤ (restrictRealParameterToComplex φ).count ((((c.1 : ℕ) : ℤ), (a.2 : ℂ) + c.2 * Complex.I) : ℤ × ℂ) := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons b φ ih =>
    rw [← Multiset.singleton_add, res_add, Multiset.count_add, Multiset.count_add]
    refine Nat.add_le_add ?_ ih
    rw [Multiset.count_singleton]
    split_ifs with e
    · subst e
      exact Multiset.one_le_count_iff_mem.2 (mem_right ha (Multiset.mem_singleton_self _))
    · exact Nat.zero_le _
theorem re_of_mem {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a : SymmetricPowerDeduction.RI × ℝ} (h : a ∈ φ) : ∃ p ∈ restrictRealParameterToComplex φ, p.2.re = a.2 := by
  obtain ⟨b, y⟩ := a
  rcases b with c | c
  · exact ⟨(0, (y : ℂ) + c.2 * Complex.I), Multiset.mem_bind.2 ⟨_, h, by simp⟩, by simp⟩
  · exact ⟨_, mem_right rfl h, by simp⟩
theorem noRep {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {N : ℕ} {g : Fin N → ℤ × ℂ} (h : restrictRealParameterToComplex φ = Finset.univ.val.map g)
    (hi : ∀ i j, (g i).1 ≠ 0 → g i = g j → i = j) : NoRep φ := by
  intro a ha hr
  obtain ⟨c, hc⟩ : ∃ c, a.1 = .inr c := by
    rcases e : a.1 with b | c
    · simp [e] at hr
    · exact ⟨c, rfl⟩
  refine (count_le hc φ).trans ?_
  rw [h, Multiset.count_map]
  show (Finset.filter _ Finset.univ).card ≤ 1
  refine Finset.card_le_one.2 fun i hi' j hj => ?_
  have e1 := (Finset.mem_filter.1 hi').2
  have e2 := (Finset.mem_filter.1 hj).2
  refine hi i j ?_ (e1.symm.trans e2)
  rw [← e1]
  simp
theorem umax_reg (hR : PeelableUniqueMaximalSubmodule) (n : ℕ) {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {N : ℕ} {g : Fin N → ℤ × ℂ}
    (h : restrictRealParameterToComplex φ = Finset.univ.val.map g) (he : ∀ i j, (g i).2.re = (g j).2.re)
    (ho : (Function.Injective fun i => (g i).2 + ((g i).1 : ℂ) / 2) ∨ ∀ i, (g i).1 = 0) : RealUniqueMaximalSubmodule n φ := by
  have same : ∀ a ∈ φ, ∀ b ∈ φ, a.2 = b.2 := fun a ha b hb => by
    obtain ⟨p, hp, e1⟩ := re_of_mem ha
    obtain ⟨q, hq, e2⟩ := re_of_mem hb
    rw [h] at hp hq
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hq
    rw [← e1, ← e2, he]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ a ∈ φ, a.2 = x := by
    rcases φ.empty_or_exists_mem with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    · exact ⟨a.2, fun b hb => same b hb a ha⟩
  refine hR.2 n φ x hx ?_
  rcases ho with ho | ho
  · left
    rw [h, pz, Multiset.map_map]
    exact Multiset.Nodup.map ho Finset.univ.nodup
  · right
    intro a ha
    rcases e : a.1 with b | c
    · rfl
    · have hp := mem_right e ha
      rw [h] at hp
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hp
      have := ho i
      rw [hi] at this
      exact absurd this (by simp)
theorem umax_all {H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop} (hU : UniqueIrreducibleQuotients H) (n : ℕ) {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (x : ℝ)
    (hφ : ∀ a ∈ φ, |a.2 - x| < 1 / 2) (hH : H φ) : RealUniqueMaximalSubmodule n φ := by
  intro β a ε hc e
  refine hU n β a ε hc (e ▸ hH) (.inr fun s t => ?_)
  have m : ∀ t, a t ∈ φ := fun t => e ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val t)
  have h1 := abs_lt.1 (hφ _ (m s))
  have h2 := abs_lt.1 (hφ _ (m t))
  linarith [h1.2, h2.1]
end InducedModule.ModelComparison₃
end
end
