import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyTraceReduction

open Polynomial HR

theorem trace_of_charpoly {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (B : Multiset R) (h : M.charpoly = (B.map fun b => X - C b).prod) : M.trace = B.sum := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, multiset_prod_X_sub_C_nextCoeff, neg_neg]

theorem ofUnitsMultiset_zero : ofUnitsMultiset 0 = 0 := by simp [ofUnitsMultiset]

theorem ofUnitsMultiset_cons (a : Qbˣ) (A : Multiset Qbˣ) :
    ofUnitsMultiset (a ::ₘ A) = MonoidAlgebra.single a (1 : ℤ) + ofUnitsMultiset A := by
  simp [ofUnitsMultiset]

open Classical in
theorem coeff_ofUnitsMultiset (A : Multiset Qbˣ) (y : Qbˣ) : (ofUnitsMultiset A).coeff y = (A.count y : ℤ) := by
  classical
  induction A using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset_zero]
  | cons a A ih =>
    rw [ofUnitsMultiset_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, MonoidAlgebra.coeff_single,
      Multiset.count_cons]
    by_cases hy : y = a
    · subst hy; simp; ring
    · simp [Finsupp.single_apply, Ne.symm hy, hy]

theorem sumZ_ofUnitsMultiset (A : Multiset Qbˣ) : groupRingSumHom (ofUnitsMultiset A) = (Multiset.map (fun a : Qbˣ => (a : Qb)) A).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset_zero]
  | cons a A ih =>
    rw [ofUnitsMultiset_cons, map_add, ih, Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simp [groupRingSumHom, MonoidAlgebra.lift_single]

open Classical in
def fR (PP : ValuationSubring Qb) (a : Qbˣ) : (IsLocalRing.ResidueField PP)ˣ :=
  if h : PP.valuation (a : Qb) = 1 then unitResidue₂ PP a h else 1

theorem uMap_add (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x + y) = uMap PP x + uMap PP y := by
  classical
  unfold uMap
  rw [MonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun z => ?_) (fun z n₁ n₂ => ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp [MonoidAlgebra.single_add]

theorem uMap_sub (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x - y) = uMap PP x - uMap PP y := by
  rw [eq_sub_iff_add_eq, ← uMap_add, sub_add_cancel]

open Classical in
theorem uMap_single (PP : ValuationSubring Qb) (a : Qbˣ) :
    uMap PP (MonoidAlgebra.single a (1 : ℤ)) =
      if PP.valuation (a : Qb) = 1 then MonoidAlgebra.single (fR PP a) (1 : ℤ) else 0 := by
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · by_cases h : PP.valuation (a : Qb) = 1
    · simp [h, fR]
    · simp [h]
  · split_ifs <;> simp

theorem uMap_ofUnitsMultiset (PP : ValuationSubring Qb) (A : Multiset Qbˣ) :
    uMap PP (ofUnitsMultiset A) = UnitMultisetGroupRingSum ((A.filter fun a : Qbˣ => PP.valuation (a : Qb) = 1).map (fR PP)) := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    simp only [ofUnitsMultiset_zero, Multiset.filter_zero, Multiset.map_zero, UnitMultisetGroupRingSum, Multiset.sum_zero]
    unfold uMap; simp
  | cons a A ih =>
    rw [ofUnitsMultiset_cons, uMap_add, ih, uMap_single, Multiset.filter_cons]
    by_cases h : PP.valuation (a : Qb) = 1
    · simp [h, UnitMultisetGroupRingSum]
    · simp [h]

theorem redC_of_mem (PP : ValuationSubring Qb) (p c : ℕ) {a : Qb} (h : a ∈ PP) :
    reduceModPrimePow₃ PP p c a = Ideal.Quotient.mk _ ⟨a, h⟩ := by
  unfold reduceModPrimePow₃; rw [dif_pos h]

theorem redC_add (PP : ValuationSubring Qb) (p c : ℕ) {a b : Qb} (ha : a ∈ PP) (hb : b ∈ PP) :
    reduceModPrimePow₃ PP p c (a + b) = reduceModPrimePow₃ PP p c a + reduceModPrimePow₃ PP p c b := by
  rw [redC_of_mem PP p c ha, redC_of_mem PP p c hb, redC_of_mem PP p c (PP.add_mem _ _ ha hb),
    ← map_add]; rfl

theorem redC_sub (PP : ValuationSubring Qb) (p c : ℕ) {a b : Qb} (ha : a ∈ PP) (hb : b ∈ PP) :
    reduceModPrimePow₃ PP p c (a - b) = reduceModPrimePow₃ PP p c a - reduceModPrimePow₃ PP p c b := by
  rw [redC_of_mem PP p c ha, redC_of_mem PP p c hb, redC_of_mem PP p c (sub_mem ha hb),
    ← map_sub]; rfl

theorem redC_sum (PP : ValuationSubring Qb) (p c : ℕ) (M : Multiset Qb) (hM : ∀ a ∈ M, a ∈ PP) :
    M.sum ∈ PP ∧ reduceModPrimePow₃ PP p c M.sum = (M.map (reduceModPrimePow₃ PP p c)).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨PP.zero_mem, ?_⟩
    simp only [Multiset.sum_zero, Multiset.map_zero]
    rw [redC_of_mem PP p c PP.zero_mem]; rfl
  | cons a M ih =>
    have ha := hM a (Multiset.mem_cons_self a M)
    obtain ⟨h1, h2⟩ := ih fun b hb => hM b (Multiset.mem_cons_of_mem hb)
    refine ⟨by rw [Multiset.sum_cons]; exact PP.add_mem _ _ ha h1, ?_⟩
    rw [Multiset.sum_cons, redC_add PP p c ha h1, h2, Multiset.map_cons, Multiset.sum_cons]

theorem redC_eq_zero_of_valuation_le (PP : ValuationSubring Qb) (p c : ℕ) (hp : p ≠ 0) {a : Qb} (ha : a ∈ PP)
    (hv : PP.valuation a ≤ PP.valuation (p : Qb) ^ c) : reduceModPrimePow₃ PP p c a = 0 := by
  have hp0 : (p : Qb) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hpc : ((p : Qb) ^ c) ≠ 0 := pow_ne_zero _ hp0
  have hz : a / (p : Qb) ^ c ∈ PP := by
    rw [← PP.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < PP.valuation (p : Qb) ^ c := by
      rw [← map_pow, zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hpc
    exact (div_le_one₀ hpos).2 hv
  rw [redC_of_mem PP p c ha, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  have hcp : (((p : PP) ^ c : PP) : Qb) = (p : Qb) ^ c := by simp
  change a = (((p : PP) ^ c : PP) : Qb) * (a / (p : Qb) ^ c)
  rw [hcp]
  field_simp

end CharpolyTraceReduction
end G
end PadicSections
