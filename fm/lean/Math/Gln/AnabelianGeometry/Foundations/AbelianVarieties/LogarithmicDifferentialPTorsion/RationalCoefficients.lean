import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.DerivativePoleBound

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ProjectionCoefficientMembership

theorem proj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, π 1 = 1 := by
  have h1 : (1 : Ω) ∉ (⊥ : Submodule L Ω) := by simp
  obtain ⟨g, -, hg⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule L Ω) →ₗ[L] L) h1 1
  exact ⟨g, hg⟩

theorem uniq (hLD : PlaceDivisorFirstStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) {n n' : ℕ} (a : Fin n → Ω) (x : Fin n → C.F)
    (a' : Fin n' → Ω) (x' : Fin n' → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (hx' : ∀ i, x' i ∈ C.FunctionSubfieldOver L)
    (he : ∑ i, a i • x i = ∑ i, a' i • x' i) :
    ∑ i, ((π (a i) : L) : Ω) • x i = ∑ i, ((π (a' i) : L) : Ω) • x' i := by
  have h0 : ∑ i, (Fin.append a (-a')) i • (Fin.append x x') i = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [he, add_neg_cancel]
  have hxa : ∀ i, (Fin.append x x') i ∈ C.FunctionSubfieldOver L := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hx j
    · simpa using hx' j
  have h1 := hLD p K k Ω hp hU C hC L π _ _ _ hxa h0
  rw [Fin.sum_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, map_neg, IntermediateField.coe_neg,
    neg_smul, Finset.sum_neg_distrib] at h1
  exact eq_of_add_neg_eq_zero h1 |>.trans rfl

theorem coef_mem (hLD : PlaceDivisorFirstStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) {n : ℕ} (h : Fin n → C.F) (hli : LinearIndependent Ω h)
    (hh : ∀ q, h q ∈ C.FunctionSubfieldOver L) (η : Fin n → Ω) (x : C.F) (hx : x ∈ C.FunctionSubfieldOver L) (he : ∑ q, η q • h q = x) :
    ∀ q, η q ∈ L := by
  obtain ⟨π, hπ⟩ := proj L
  have h1 := uniq hLD p K k Ω hp hU C hC L π η h ![1] ![x] hh (fun i => by fin_cases i; simpa using hx)
    (by simpa using he)
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hπ, IntermediateField.coe_one, one_smul] at h1
  rw [← he] at h1
  have h2 : ∑ q, (((π (η q) : L) : Ω) - η q) • h q = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [h1, sub_self]
  intro q
  have := Fintype.linearIndependent_iff.1 hli _ h2 q
  have e : η q = ((π (η q) : L) : Ω) := (sub_eq_zero.1 this).symm
  rw [e]; exact (π (η q)).2

end ProjectionCoefficientMembership

end PadicSections.G.Mv
