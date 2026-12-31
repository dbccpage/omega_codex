import Gln.AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.ReductionNonzero

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ReductionResidueOne

open FrobeniusLevelData Polynomial ThetaIterateSubring ReductionOfUnits

variable {X : FrobeniusLevelData}

theorem red_rho (u u' : List (Fin X.t → ℕ)) :
    X.red ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) =
      (∏ j, (X.hb j ^ (X.q ^ (X.κ - 1))) ^ PsiSemilinearData.xw X.q u j) *
        (∏ j, ((X.hb j)⁻¹ ^ (X.q ^ (X.κ - 1))) ^ PsiSemilinearData.xw X.q u' j) := by
  rw [map_mul, map_prod, map_prod]
  simp only [map_pow, red_H, red_Hi]

theorem res_one (V : ValuationSubring X.K) (hV : ∀ j, X.hb j ∈ V ∧ (X.hb j)⁻¹ ∈ V)
    (hcard : Nat.card (IsLocalRing.ResidueField V) = X.q) (u u' : List (Fin X.t → ℕ))
    (hp : u.Perm u') :
    ∃ z : V, (z : X.K) = X.red ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j))
      ∧ IsLocalRing.residue V z = 1 := by
  have hfin : Finite (IsLocalRing.ResidueField V) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact NeZero.ne _)
  let _ : Fintype (IsLocalRing.ResidueField V) := Fintype.ofFinite _
  have hpc : ∀ e : IsLocalRing.ResidueField V, e ^ X.q = e := by
    intro e
    have := FiniteField.pow_card e
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  let b : Fin X.t → V := fun j => ⟨X.hb j, (hV j).1⟩
  let bi : Fin X.t → V := fun j => ⟨(X.hb j)⁻¹, (hV j).2⟩
  have hbb : ∀ j, b j * bi j = 1 := fun j => Subtype.ext (by
    show X.hb j * (X.hb j)⁻¹ = 1; exact mul_inv_cancel₀ (hb_ne j))
  refine ⟨(∏ j, (b j ^ (X.q ^ (X.κ - 1))) ^ PsiSemilinearData.xw X.q u j) *
      (∏ j, (bi j ^ (X.q ^ (X.κ - 1))) ^ PsiSemilinearData.xw X.q u' j), ?_, ?_⟩
  · rw [red_rho]
    simp [b, bi]
  · rw [map_mul, map_prod, map_prod]
    simp only [map_pow]
    have e1 : ∀ (e : IsLocalRing.ResidueField V) (w : List (Fin X.t → ℕ)) (j : Fin X.t),
        (e ^ (X.q ^ (X.κ - 1))) ^ PsiSemilinearData.xw X.q w j =
          (e ^ (X.q ^ (X.κ - 1))) ^ ((w.map (fun d => d j)).sum) :=
      fun e w j => pow_xw_eq_pow_sum_of_pow_eq_self X.q _ (hpc _) j w
    simp only [e1]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [(hp.map (fun d => d j)).sum_eq, ← mul_pow, ← mul_pow, ← map_mul, hbb, map_one, one_pow,
      one_pow]

end ReductionResidueOne
end Hzk
end G
end PadicSections
