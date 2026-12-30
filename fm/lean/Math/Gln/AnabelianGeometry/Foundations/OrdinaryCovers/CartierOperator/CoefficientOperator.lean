import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SumIdentity

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

noncomputable def CartierAtUniformizer {k F : Type u} [Field k] [Field F] [Algebra k F] (q : ℕ)
    (hq1 : q - 1 < q) (t : F)
    (hFr : ∀ h : F, ∃ g : Fin q → F, h = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ))
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (ω : KaehlerDifferential k F) : KaehlerDifferential k F :=
  (Classical.choose (hFr (Classical.choose (hS ω)))) ⟨q - 1, hq1⟩ • dd (k := k) t

theorem cartierAtUniformizer_eq {k F : Type u} [Field k] [Field F] [Algebra k F] (q : ℕ) (hq1 : q - 1 < q)
    (t : F) (hFr : ∀ h : F, ∃ g : Fin q → F, h = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ))
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hU : ∀ g g' : Fin q → F, ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) =
      ∑ j : Fin q, g' j ^ q * t ^ (j : ℕ) → g = g')
    (hdt : dd (k := k) t ≠ 0) (ω : KaehlerDifferential k F) (h : F) (g : Fin q → F)
    (hω : ω = h • dd (k := k) t) (hh : h = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) :
    CartierAtUniformizer q hq1 t hFr hS ω = g ⟨q - 1, hq1⟩ • dd (k := k) t := by
  unfold CartierAtUniformizer
  have e1 := Classical.choose_spec (hS ω)
  have h1 : Classical.choose (hS ω) = h := smul_differential_left_cancel hdt (e1.symm.trans hω)
  have e2 := Classical.choose_spec (hFr (Classical.choose (hS ω)))
  rw [hU _ _ (e2.symm.trans (h1.trans hh))]

theorem sum_pow_mul_deriv_pow_eq_sum_snoc {F : Type u} [Field F] (p : ℕ) [CharP F (p + 1)] [Fact (p + 1).Prime] (t : F)
    (g : Fin (p + 1) → F) :
    ∑ j : Fin (p + 1), g j ^ (p + 1) * (((j : ℕ) : F) * t ^ ((j : ℕ) - 1)) =
      ∑ j : Fin (p + 1), (Fin.snoc (α := fun _ => F)
        (fun i : Fin p => (((i : ℕ) + 1 : ℕ) : F) * g i.succ) 0 j) ^ (p + 1) * t ^ (j : ℕ) := by
  have hnat : ∀ m : ℕ, ((m : F)) ^ (p + 1) = m := fun m => by rw [← frobenius_def, map_natCast]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_succ, Fin.val_castSucc]
  rw [zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, hnat, Nat.add_sub_cancel]
  ring

theorem exists_primitive_coefficients {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ} (hq : q.Prime)
    [CharP F q] (t : F) (g : Fin q → F) (hq1 : q - 1 < q) :
    ∃ G : Fin q → F, dd (k := k) (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) =
      (∑ j : Fin q, G j ^ q * t ^ (j : ℕ)) • dd (k := k) t ∧ G ⟨q - 1, hq1⟩ = 0 := by
  have hdf : dd (k := k) (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) =
      (∑ j : Fin q, g j ^ q * (((j : ℕ) : F) * t ^ ((j : ℕ) - 1))) • dd (k := k) t := by
    show KaehlerDifferential.D k F _ = _
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := differential_pow_char₃ (k := k) (q := q) (g j)
    simp only [dd] at h0
    rw [Derivation.leibniz, h0, smul_zero, add_zero, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, mul_assoc]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have : Fact (p + 1).Prime := ⟨hq⟩
  refine ⟨Fin.snoc (α := fun _ => F) (fun i : Fin p => (((i : ℕ) + 1 : ℕ) : F) * g i.succ) 0, ?_, ?_⟩
  · rw [hdf, sum_pow_mul_deriv_pow_eq_sum_snoc]
  · have e : (⟨p + 1 - 1, hq1⟩ : Fin (p + 1)) = Fin.last p := Fin.ext (by simp)
    rw [e, Fin.snoc_last]

end Z
end PadicSections
