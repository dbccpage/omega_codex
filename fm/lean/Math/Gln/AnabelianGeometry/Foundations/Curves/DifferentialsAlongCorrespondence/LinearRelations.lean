import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ValuesOfForms
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RationalFormExtension

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem phi_zero {C C' : Cv K Ω} {M : Submodule Ω C.F} {φ : C.F → C'.F}
    (hadd : ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∀ h' ∈ M, h' ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      φ (h + h') = φ h + φ h') : φ 0 = 0 := by
  have := hadd 0 (zero_mem _) (zero_mem _) 0 (zero_mem _) (zero_mem _)
  rw [add_zero] at this
  linear_combination (-1 : C'.F) * this

theorem phi_sum {C C' : Cv K Ω} {M : Submodule Ω C.F} {φ : C.F → C'.F}
    (hadd : ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∀ h' ∈ M, h' ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      φ (h + h') = φ h + φ h')
    (hsm : ∀ c ∈ k0 K k Ω, ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → φ (c • h) = c • φ h) :
    ∀ (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F), (∀ i, a i ∈ k0 K k Ω) →
      (∀ i, x i ∈ M ∧ x i ∈ C.FunctionSubfieldOver (k0 K k Ω)) → φ (∑ i, a i • x i) = ∑ i, a i • φ (x i) := by
  intro n
  induction n with
  | zero => intro a x _ _; simp [phi_zero hadd]
  | succ n ih =>
    intro a x ha hx
    have hm : ∀ i, a i • x i ∈ M ∧ a i • x i ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i =>
      ⟨Submodule.smul_mem _ _ (hx i).1, by
        rw [Algebra.smul_def]; exact mul_mem (FormValueLinearity.alg_mem (ha i)) (hx i).2⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      hadd _ (hm 0).1 (hm 0).2 _ (sum_mem fun i _ => (hm i.succ).1)
        (sum_mem fun i _ => (hm i.succ).2),
      hsm _ (ha 0) _ (hx 0).1 (hx 0).2,
      ih (fun i => a i.succ) (fun i => x i.succ) (fun i => ha i.succ) (fun i => hx i.succ)]

theorem key {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C C' : Cv K Ω} (hC : C.IsCurveModel)
    {M : Submodule Ω C.F} {φ : C.F → C'.F}
    (hadd : ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → ∀ h' ∈ M, h' ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      φ (h + h') = φ h + φ h')
    (hsm : ∀ c ∈ k0 K k Ω, ∀ h ∈ M, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → φ (c • h) = c • φ h)
    (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F) (hx : ∀ i, x i ∈ M ∧ x i ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (h0 : ∑ i, a i • x i = 0) : ∑ i, a i • φ (x i) = 0 := by
  have hπ : ∀ π : Ω →ₗ[↥(k0 K k Ω)] ↥(k0 K k Ω),
      ∑ i, ((π (a i) : ↥(k0 K k Ω)) : Ω) • φ (x i) = 0 := by
    intro π
    have h1 := placeDivisorFirstStatement_holds p K k Ω hp hU C hC (k0 K k Ω) π n a x (fun i => (hx i).2) h0
    rw [← phi_sum hadd hsm n _ x (fun i => (π (a i)).2) hx, h1, phi_zero hadd]
  let V := Submodule.span (↥(k0 K k Ω)) (Set.range a)
  have : FiniteDimensional (↥(k0 K k Ω)) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range a)
  have : Module.Free (↥(k0 K k Ω)) V := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (↥(k0 K k Ω)) V
  have hext : ∀ j, ∃ π : Ω →ₗ[↥(k0 K k Ω)] ↥(k0 K k Ω), π ∘ₗ V.subtype = b.coord j :=
    fun j => LinearMap.exists_extend (b.coord j)
  choose π hπe using hext
  have hrep : ∀ i, a i = ∑ j, ((π j (a i) : ↥(k0 K k Ω)) : Ω) * ((b j : V) : Ω) := by
    intro i
    have hai : a i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have hs := b.sum_repr ⟨a i, hai⟩
    have e : ∀ j, π j (a i) = b.repr ⟨a i, hai⟩ j := fun j => by
      have := LinearMap.congr_fun (hπe j) ⟨a i, hai⟩
      simpa using this
    have hs' := congrArg (fun v : V => (v : Ω)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hs'
    refine hs'.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [e j, Algebra.smul_def]
    rfl
  calc ∑ i, a i • φ (x i)
      = ∑ i, ∑ j, (((π j (a i) : ↥(k0 K k Ω)) : Ω) * ((b j : V) : Ω)) • φ (x i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ← hrep i]
    _ = ∑ j, ((b j : V) : Ω) • ∑ i, ((π j (a i) : ↥(k0 K k Ω)) : Ω) • φ (x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm]
    _ = 0 := by simp [hπ]

end RationalFormExtension

end PadicSections.G.Mv
