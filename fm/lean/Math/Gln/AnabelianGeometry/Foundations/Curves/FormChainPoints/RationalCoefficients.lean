import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.CoefficientMembership₂

open PadicSections.G.ThetaVarieties

theorem coeff_mem (hLD : PlaceDivisorFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) {n : ℕ} (x : Fin n → C.F)
    (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (hli : LinearIndependent Ω x) (a : Fin n → Ω)
    (ha : ∑ i, a i • x i ∈ C.FunctionSubfieldOver L) : ∀ i, a i ∈ L := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L Ω).injective)
  have hπ1 : ∀ c : L, π (algebraMap L Ω c) = c := fun c => LinearMap.congr_fun hπ c
  set y := ∑ i, a i • x i with hy
  let a' : Fin (n + 1) → Ω := Fin.cons (-1) a
  let x' : Fin (n + 1) → C.F := Fin.cons y x
  have hx' : ∀ i, x' i ∈ C.FunctionSubfieldOver L := fun i => Fin.cases ha hx i
  have h0 : ∑ i, a' i • x' i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [a', x', hy]
  have h1 := hLD p K k Ω hp hU C hC L π (n + 1) a' x' hx' h0
  rw [Fin.sum_univ_succ] at h1
  have hm1 : ((π (-1 : Ω) : L) : Ω) = -1 := by
    have : (-1 : Ω) = algebraMap L Ω (-1) := by simp
    rw [this, hπ1]; simp
  simp only [a', x', Fin.cons_zero, Fin.cons_succ, hm1, neg_one_smul] at h1
  have h2 : ∑ i, (a i - ((π (a i) : L) : Ω)) • x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hy]
    linear_combination (exp := 1) -h1
  intro i
  have := Fintype.linearIndependent_iff.1 hli _ h2 i
  rw [sub_eq_zero] at this
  rw [this]
  exact (π (a i)).2

end PadicSections.G.CoefficientMembership₂
