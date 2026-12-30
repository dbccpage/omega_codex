import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Value

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightF

open B HR CcGEightB

theorem u_one (PP : ValuationSubring Qb) : ∃ c, uMap PP 1 = MonoidAlgebra.single c (1 : ℤ) := by
  refine ⟨unitResidue₂ PP 1 (by simp), ?_⟩
  unfold uMap
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp
  · split_ifs <;> simp

theorem rk_single {M : Type} [Monoid M] (c : M) (a : ℤ) : rk (MonoidAlgebra.single c a) = a := by
  unfold rk
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]

theorem rk_pos {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) (h0 : ∀ y, 0 ≤ e.coeff y) (he : e ≠ 0) :
    0 < rk e := by
  classical
  have : ∃ y, e.coeff y ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he (by ext y; simpa using hc y)
  obtain ⟨y, hy⟩ := this
  have hy' : y ∈ e.coeff.support := Finsupp.mem_support_iff.2 hy
  unfold rk
  rw [Finsupp.sum]
  calc (0 : ℤ) < e.coeff y := lt_of_le_of_ne (h0 y) (Ne.symm hy)
    _ ≤ ∑ z ∈ e.coeff.support, e.coeff z :=
      Finset.single_le_sum (f := fun z => e.coeff z) (fun z _ => h0 z) hy'

theorem ne_of_rk_pos {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) (h : 0 < rk e) : e ≠ 0 := by
  rintro rfl
  simp [rk] at h

def uHom (PP : ValuationSubring Qb) : UnitsGroupRing₂ →+ MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ where
  toFun := uMap PP
  map_zero' := u_zero PP
  map_add' := u_add PP

theorem u_wF (PP : ValuationSubring Qb) {p : ℕ} (hpP : PP.valuation (p : Qb) < 1) (d : ℕ) (hd : 1 ≤ d)
    (hp : p ≠ 0) (A : Multiset Qbˣ) (m : ℕ) :
    uMap PP (CcGEightE.wF p d hp A m) = -(uMap PP (ofUnitsMultiset A) + ((m : ℤ) - 1) • uMap PP 1) := by
  have hv : PP.valuation ((CcGEightE.primePowerUnit p d hp : Qbˣ) : Qb) ≠ 1 := by
    simp only [CcGEightE.primePowerUnit, Units.val_mk0, map_pow]
    exact ne_of_lt (pow_lt_one₀ zero_le' hpP (by omega))
  have hm : uMap PP (m : UnitsGroupRing₂) = (m : ℤ) • uMap PP 1 := by
    rw [← nsmul_one, natCast_zsmul]
    exact map_nsmul (uHom PP) m 1
  unfold CcGEightE.wF
  rw [u_sub, u_sub, u_add, u_single_nonunit PP _ hv, hm, sub_smul, one_smul]
  abel

theorem eff_wF (PP : ValuationSubring Qb) (A : Multiset Qbˣ) (m : ℕ) (hm : 1 ≤ m) :
    (∀ y, 0 ≤ (uMap PP (ofUnitsMultiset A) + ((m : ℤ) - 1) • uMap PP 1).coeff y) ∧
    rk (uMap PP (ofUnitsMultiset A) + ((m : ℤ) - 1) • uMap PP 1) ≤ A.card + m - 1 ∧
    (m - 1 : ℤ) ≤ rk (uMap PP (ofUnitsMultiset A) + ((m : ℤ) - 1) • uMap PP 1) := by
  obtain ⟨c, hc⟩ := u_one PP
  obtain ⟨h1, h2⟩ := u_ofUnitsMultiset_eff PP A
  have hs : ((m : ℤ) - 1) • MonoidAlgebra.single c (1 : ℤ) = MonoidAlgebra.single c ((m : ℤ) - 1) := by
    simp
  have hr0 : 0 ≤ rk (uMap PP (ofUnitsMultiset A)) := by
    unfold rk; rw [Finsupp.sum]; exact Finset.sum_nonneg (fun z _ => h1 z)
  rw [hc, hs]
  refine ⟨fun y => ?_, ?_, ?_⟩
  · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single]
    refine add_nonneg (h1 y) ?_
    by_cases hy : c = y
    · subst hy; simp; omega
    · simp [Finsupp.single_apply, hy]
  · rw [rk_add, rk_single]; push_cast; linarith
  · rw [rk_add, rk_single]; linarith

end CcGEightF
end G
end PadicSections

end
