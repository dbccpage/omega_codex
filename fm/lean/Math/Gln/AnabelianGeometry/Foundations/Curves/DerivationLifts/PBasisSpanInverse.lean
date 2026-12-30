import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisSpanBaseField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ} {t : C.F}

def MonomialProductExponent {ι ι' : Type} (j : ι → Fin p) (j' : ι' → Fin p) (q : ι × ι') : Fin p :=
  ⟨if (j q.1 : ℕ) + j' q.2 < p then (j q.1 : ℕ) + j' q.2 else (j q.1 : ℕ) + j' q.2 - p, by
    have h1 := (j q.1).2
    have h2 := (j' q.2).2
    split_ifs <;> omega⟩

def MonomialProductFunction {ι ι' : Type} (t : C.F) (y : ι → C.F) (y' : ι' → C.F) (j : ι → Fin p)
    (j' : ι' → Fin p) (q : ι × ι') : C.F :=
  if (j q.1 : ℕ) + j' q.2 < p then y q.1 * y' q.2 else y q.1 * y' q.2 * t

theorem pBasisCombinationValue_mul {ι ι' : Type} [Fintype ι] [Fintype ι'] (α : ι → Ω)
    (β : ι' → Ω) (y : ι → C.F) (y' : ι' → C.F) (j : ι → Fin p) (j' : ι' → Fin p) :
    PBasisCombinationValue p t (fun q : ι × ι' => α q.1 * β q.2) (MonomialProductFunction t y y' j j')
      (MonomialProductExponent j j') = PBasisCombinationValue p t α y j * PBasisCombinationValue p t β y' j' := by
  unfold PBasisCombinationValue
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
  simp only [MonomialProductFunction, MonomialProductExponent]
  split_ifs with h
  · rw [map_mul, mul_pow, pow_add]; ring
  · have e : (j i : ℕ) + j' i' = ((j i : ℕ) + j' i' - p) + p := by omega
    have e2 : t ^ (j i : ℕ) * t ^ (j' i' : ℕ) = t ^ ((j i : ℕ) + j' i' - p) * t ^ p := by
      rw [← pow_add, ← pow_add, ← e]
    rw [map_mul, mul_pow, mul_pow]
    linear_combination (-(algebraMap Ω C.F (α i) * algebraMap Ω C.F (β i') * y i ^ p *
      y' i' ^ p)) * e2

theorem isPBasisCombination_inv (hp : p.Prime) {L : IntermediateField K Ω} (ht : t ∈ C.FunctionSubfieldOver L) {x : C.F}
    (hx : IsPBasisCombination C p t L x) : IsPBasisCombination C p t L x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact isPBasisCombination_zero
  have hxL := mem_FL_of_isPBasisCombination ht hx
  have e : x⁻¹ = x⁻¹ ^ p * x ^ (p - 1) := by
    have hpc : x ^ (p - 1) * x = x ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    rw [inv_pow]
    field_simp
    rw [← hpc]
    ring
  rw [e]
  exact isPBasisCombination_pow_char_mul (Subfield.inv_mem _ hxL) (isPBasisCombination_pow hp.pos ht hx _)

end

end PadicSections.G.Mv
