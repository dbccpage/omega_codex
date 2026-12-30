import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.InducedMatrix

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace DescInd2

open Matrix PadicSections.G.GreenBrauerCharacters.DescInd

variable {G : Type} [Group G] (H : Subgroup G)

theorem trace_reindex' {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

theorem tr_conj {n : Type} [Fintype n] [DecidableEq n] (U : (Matrix n n ℂ)ˣ) (N : Matrix n n ℂ) :
    (((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * N * (U : Matrix n n ℂ)).trace = N.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

noncomputable def IR [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] {a : ℕ}
    (ρ : H →* GeneralLinearGroup (Fin a) ℂ) :
    G →* GeneralLinearGroup (Fin (Fintype.card ((G ⧸ H) × Fin a))) ℂ :=
  (Units.map (reindexRingEquiv ℂ (Fintype.equivFin ((G ⧸ H) × Fin a))).toMonoidHom).comp
    (IMh H ρ).toHomUnits

theorem inducedRep_trace_eq_inducedMatrix_trace [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] {a : ℕ}
    (ρ : H →* GeneralLinearGroup (Fin a) ℂ) (g : G) :
    (IR H ρ g).val.trace = (InducedRepresentationMatrix H ρ g).trace := by
  simp only [IR, IMh, MonoidHom.comp_apply]
  simp
  exact trace_reindex' (Fintype.equivFin ((G ⧸ H) × Fin a)) (InducedRepresentationMatrix H ρ g)

open scoped Classical in
theorem inducedClassFunction_eq_sum_quotient [Finite G] [Fintype (G ⧸ H)] (φ : H → ℂ)
    (hφ : ∀ h y : H, φ (y⁻¹ * h * y) = φ h) (g : G) :
    inducedClassFunction₂ H φ g = ∑ c : G ⧸ H, if h : c.out⁻¹ * g * c.out ∈ H then φ ⟨_, h⟩ else 0 := by
  let _ := Fintype.ofFinite G
  simp only [inducedClassFunction₂]
  set F : G → ℂ := fun x => if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0 with hF
  have key : ∀ (c : G ⧸ H) (y : H), F (c.out * y) = F c.out := by
    intro c y
    have e1 : (c.out * y)⁻¹ * g * (c.out * y) = (y : G)⁻¹ * (c.out⁻¹ * g * c.out) * y := by group
    by_cases h : c.out⁻¹ * g * c.out ∈ H
    · have h' : (c.out * y)⁻¹ * g * (c.out * y) ∈ H := by
        rw [e1]; exact H.mul_mem (H.mul_mem (H.inv_mem y.2) h) y.2
      simp only [hF, dif_pos h, dif_pos h']
      rw [← hφ ⟨_, h⟩ y]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact e1
    · have h' : (c.out * y)⁻¹ * g * (c.out * y) ∉ H := by
        rw [e1]; intro hh; apply h
        have e2 : c.out⁻¹ * g * c.out = (y : G) * ((y : G)⁻¹ * (c.out⁻¹ * g * c.out) * y) * (y : G)⁻¹ := by
          group
        rw [e2]; exact H.mul_mem (H.mul_mem y.2 hh) (H.inv_mem y.2)
      simp only [hF, dif_neg h, dif_neg h']
  have hbij : Function.Bijective (fun p : (G ⧸ H) × H => p.1.out * (p.2 : G)) := by
    constructor
    · rintro ⟨c, y⟩ ⟨c', y'⟩ hxy
      simp only at hxy
      have hc : c = c' := by
        have h1 : ((c.out * y : G) : G ⧸ H) = c := by
          conv_rhs => rw [← QuotientGroup.out_eq' c]
          rw [QuotientGroup.eq]; simpa using (H.inv_mem y.2)
        have h2 : ((c'.out * y' : G) : G ⧸ H) = c' := by
          conv_rhs => rw [← QuotientGroup.out_eq' c']
          rw [QuotientGroup.eq]; simpa using (H.inv_mem y'.2)
        rw [← h1, ← h2, hxy]
      subst hc
      have : (y : G) = y' := mul_left_cancel hxy
      exact Prod.ext rfl (Subtype.ext this)
    · intro x
      refine ⟨((x : G ⧸ H), ⟨((x : G ⧸ H).out)⁻¹ * x, ?_⟩), ?_⟩
      · exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      · simp
  have hsum : ∑ x : G, F x = ∑ p : (G ⧸ H) × H, F (p.1.out * p.2) :=
    (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
  rw [hsum, Fintype.sum_prod_type]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, Nat.card_eq_fintype_card]
  have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hH, one_mul]

theorem virtualCharacter_inducedClassFunction [Finite G] (φ : H → ℂ) (hφ : IsVirtualCharacter₂ φ) : IsVirtualCharacter₂ (inducedClassFunction₂ H φ) := by
  classical
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨a, b, ρ₁, ρ₂, hρ⟩ := hφ
  have hcl : ∀ h y : H, φ (y⁻¹ * h * y) = φ h := by
    intro h y
    rw [hρ, hρ]
    simp only [map_mul, map_inv, Units.val_mul, tr_conj]
  refine ⟨_, _, IR H ρ₁, IR H ρ₂, fun g => ?_⟩
  rw [inducedRep_trace_eq_inducedMatrix_trace, inducedRep_trace_eq_inducedMatrix_trace, IM_trace, IM_trace, inducedClassFunction_eq_sum_quotient H φ hcl g, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · exact hρ _
  · simp

end DescInd2
end GreenBrauerCharacters
end G
end PadicSections
