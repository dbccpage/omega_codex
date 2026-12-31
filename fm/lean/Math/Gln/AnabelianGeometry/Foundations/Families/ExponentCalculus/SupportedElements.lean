import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace SupportedGroupRingBracket

theorem uMap_single (PP : ValuationSubring Qb) (x : Qbˣ) (k : ℤ) :
    uMap PP (MonoidAlgebra.single x k) =
      if h : PP.valuation (x : Qb) = 1 then MonoidAlgebra.single (unitResidue₂ PP x h) k else 0 := by
  unfold uMap
  rw [MonoidAlgebra.single, Finsupp.sum_single_index]
  split_ifs <;> simp

theorem uMap_add (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x + y) = uMap PP x + uMap PP y := by
  classical
  unfold uMap
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
  · intro a _; split_ifs <;> simp
  · intro a _ m1 m2; split_ifs <;> simp [MonoidAlgebra.single_add]

theorem uMap_zero (PP : ValuationSubring Qb) : uMap PP 0 = 0 := by
  unfold uMap; simp

def uHom (PP : ValuationSubring Qb) : UnitsGroupRing₂ →+ MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ where
  toFun := uMap PP
  map_zero' := uMap_zero PP
  map_add' := uMap_add PP

theorem uHom_apply (PP : ValuationSubring Qb) (x : UnitsGroupRing₂) : uHom PP x = uMap PP x := rfl

theorem uMap_neg (PP : ValuationSubring Qb) (x : UnitsGroupRing₂) : uMap PP (-x) = -uMap PP x := by
  rw [← uHom_apply, map_neg, uHom_apply]

def ppS (PP : ValuationSubring Qb) : Subring UnitsGroupRing₂ where
  carrier := {e | ∀ y ∈ e.coeff.support, (y : Qb) ∈ PP}
  mul_mem' := by
    classical
    intro a b ha hb y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset a b hy)
    simpa using PP.mul_mem _ _ (ha u hu) (hb v hv)
  one_mem' := by
    intro y hy
    have h1 := MonoidAlgebra.support_coeff_one_subset hy
    rw [Finset.mem_one] at h1
    subst h1; simp
  add_mem' := by
    classical
    intro a b ha hb y hy
    rw [MonoidAlgebra.coeff_add] at hy
    rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
    exacts [ha y h, hb y h]
  zero_mem' := by intro y hy; simp at hy
  neg_mem' := by
    intro a ha y hy
    rw [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hy
    exact ha y hy

theorem mem_supportedSubring_iff {PP : ValuationSubring Qb} {e : UnitsGroupRing₂} : e ∈ ppS PP ↔ ∀ y ∈ e.coeff.support, (y : Qb) ∈ PP :=
  Iff.rfl

theorem single_mem_supportedSubring {PP : ValuationSubring Qb} (x : Qbˣ) (k : ℤ) (hx : (x : Qb) ∈ PP) :
    MonoidAlgebra.single x k ∈ ppS PP := by
  intro y hy
  rw [MonoidAlgebra.coeff_single] at hy
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]; exact hx

variable (X : ExponentCalculusContext p l n π)

theorem valuation_teichmuller_eq_one (hB : ExponentCalculusHypotheses X) (a : (IsLocalRing.ResidueField X.PP)ˣ) :
    X.PP.valuation ((X.te a : Qbˣ) : Qb) = 1 := by
  have h := hB.2.2.2.2.2.2.2.2.2.2.1 a
  rw [uMap_single] at h
  split_ifs at h with hv
  · exact hv
  · exact absurd h.symm (by simp)

theorem teichmuller_mem (hB : ExponentCalculusHypotheses X) (a : (IsLocalRing.ResidueField X.PP)ˣ) : ((X.te a : Qbˣ) : Qb) ∈ X.PP :=
  (ValuationSubring.valuation_le_one_iff _ _).1 (le_of_eq (valuation_teichmuller_eq_one X hB a))

theorem single_teichmuller_mem_supportedSubring (hB : ExponentCalculusHypotheses X) (a : (IsLocalRing.ResidueField X.PP)ˣ) (k : ℤ) :
    MonoidAlgebra.single (X.te a) k ∈ ppS X.PP :=
  single_mem_supportedSubring _ _ (teichmuller_mem X hB a)

theorem uMap_single_teichmuller (hB : ExponentCalculusHypotheses X) (a : (IsLocalRing.ResidueField X.PP)ˣ) :
    uMap X.PP (MonoidAlgebra.single (X.te a) 1) = MonoidAlgebra.single a 1 :=
  hB.2.2.2.2.2.2.2.2.2.2.1 a

def chR {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) : (IsLocalRing.ResidueField X.PP)ˣ :=
  open Classical in
  if h : X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
      ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 then Units.mk0 _ h else 1

theorem bracket_pow {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (k : ℕ)
    (hne : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ≠ 0) :
    teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' (fun s x => be s x ^ k) t =
      MonoidAlgebra.single (X.te (chR X be t ^ k)) 1 := by
  have h1 : X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
      ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hne)
  have h2 : X.io t.1.1.s ((be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^ k) ^
      ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ (pow_ne_zero _ hne))
  simp only [teichmullerBracket, chR]
  rw [dif_pos h2, dif_pos h1]
  have e : Units.mk0 _ h2 = (Units.mk0 _ h1) ^ k := by
    ext
    rw [Units.val_mk0, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [e]

theorem bracket_zero₃ {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (k : ℕ) (hk : 1 ≤ k) (hex : 1 ≤ (p ^ t.1.2.1 - 1) / X.q')
    (h0 : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) = 0) :
    teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' (fun s x => be s x ^ k) t = 0 := by
  simp only [teichmullerBracket]
  rw [dif_neg]
  rw [h0, zero_pow (by omega), zero_pow (by omega), map_zero]
  simp

theorem bracket_congr {M : ℕ} (be be' : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (h : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) =
      be' (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t)) :
    teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' be t = teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' be' t := by
  simp only [teichmullerBracket]
  by_cases hc : X.io t.1.1.s (be' (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
      ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0
  · have h1 : X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
        ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 := by rw [h]; exact hc
    rw [dif_pos h1, dif_pos hc]
    have e : Units.mk0 _ h1 = Units.mk0 _ hc := Units.ext (by simp only [Units.val_mk0, h])
    rw [e]
  · have h1 : ¬ X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^
        ((p ^ t.1.2.1 - 1) / X.q')) ≠ 0 := by rw [h]; exact hc
    rw [dif_neg h1, dif_neg hc]

theorem bracket_mem₂ {M : ℕ} (hB : ExponentCalculusHypotheses X) (be : (s : {s // s ∈ X.PL}) → (Fin M → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) :
    teichmullerBracket X.C X.PL X.Gla X.m X.b X.PP X.io X.te X.q' be t ∈ ppS X.PP := by
  simp only [teichmullerBracket]
  split_ifs
  · exact single_teichmuller_mem_supportedSubring X hB _ _
  · exact (ppS X.PP).zero_mem

end SupportedGroupRingBracket
end HR
end G
end PadicSections
