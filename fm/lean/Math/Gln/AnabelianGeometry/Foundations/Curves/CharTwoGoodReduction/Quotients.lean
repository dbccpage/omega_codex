import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.GenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRingValueGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.V

theorem transcendental_of_kloosterman_equation {K Y : Type} [Field K] [Field Y] [Algebra K Y] (b : K) (z y : Y)
    (hfun : IsFunField K Y) (hz : z ≠ 0)
    (hrel : y ^ 2 + y = z ^ 21 + (algebraMap K Y b / z) ^ 21)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) : Transcendental K z := by
  intro hza
  have hzL : z ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 hza
  have hbL : z ^ 21 + (algebraMap K Y b / z) ^ 21 ∈ algebraicClosure K Y :=
    add_mem (pow_mem hzL _)
      (pow_mem (div_mem ((algebraicClosure K Y).algebraMap_mem b) hzL) _)
  have hyS : IsAlgebraic (algebraicClosure K Y) y := by
    refine ⟨X ^ 2 + X - C ⟨_, hbL⟩, ?_, ?_⟩
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [natDegree_zero, show (X ^ 2 + X - C _ : Polynomial (algebraicClosure K Y)) =
        X ^ 2 + (X - C ⟨_, hbL⟩) by ring, natDegree_add_eq_left_of_natDegree_lt] at this
      · simp at this
      · rw [natDegree_X_pow, natDegree_X_sub_C]; norm_num
    · simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
      rw [sub_eq_zero, hrel]
      rfl
  have hyL : y ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 (hyS.restrictScalars K)
  have hall : ∀ a : Y, a ∈ algebraicClosure K Y := fun a =>
    (IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rcases hx with rfl | rfl
      exacts [hzL, hyL])) (hgen a)
  obtain ⟨x, hx, -⟩ := hfun.2.1
  exact hx (mem_algebraicClosure_iff.1 (hall x))

def KloostermanPlaneModelPoly {R : Type} [CommRing R] (α : R) : Polynomial (Polynomial R) :=
  X ^ 2 + C (X ^ 11) * X - C (X ^ 43 + C (α ^ 21) * X)

theorem bivariateEval_kloostermanPlaneModelPoly {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) (α : R) :
    BivariateEval ι a b (KloostermanPlaneModelPoly α) = b ^ 2 + a ^ 11 * b - (a ^ 43 + ι α ^ 21 * a) := by
  simp [BivariateEval, KloostermanPlaneModelPoly, eval₂_pow]

theorem kloostermanPlaneModelPoly_monic {R : Type} [CommRing R] [Nontrivial R] (α : R) :
    (KloostermanPlaneModelPoly α).Monic := by
  unfold KloostermanPlaneModelPoly
  rw [add_sub_assoc]
  apply Monic.add_of_left (monic_X_pow 2)
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
  · exact lt_of_le_of_lt degree_C_le (by norm_num)

theorem natDegree_kloostermanPlaneModelPoly {R : Type} [CommRing R] [Nontrivial R] (α : R) :
    (KloostermanPlaneModelPoly α).natDegree = 2 := by
  have hm := kloostermanPlaneModelPoly_monic α
  unfold KloostermanPlaneModelPoly at hm ⊢
  rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow 2
  · rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)

theorem kloosterman_planeModel_equation {Y : Type} [Field Y] {z y A : Y} (hz : z ≠ 0)
    (h : y ^ 2 + y = z ^ 21 + (A / z) ^ 21) :
    (z ^ 11 * y) ^ 2 + z ^ 11 * (z ^ 11 * y) - (z ^ 43 + A ^ 21 * z) = 0 := by
  have e1 : (z ^ 11 * y) ^ 2 + z ^ 11 * (z ^ 11 * y) = z ^ 22 * (y ^ 2 + y) := by ring
  rw [e1, h]
  field_simp
  ring

theorem mem_adjoin_pow_eleven_mul {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z y : Y} (hz : z ≠ 0)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, z ^ 11 * y} : Set Y) := by
  intro a
  refine (IntermediateField.adjoin_le_iff.2 ?_) (hgen a)
  have hzS : z ∈ IntermediateField.adjoin K ({z, z ^ 11 * y} : Set Y) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hvS : z ^ 11 * y ∈ IntermediateField.adjoin K ({z, z ^ 11 * y} : Set Y) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  intro x hx
  rcases hx with h | h
  · rw [h]; exact hzS
  · rw [Set.mem_singleton_iff] at h
    rw [h, SetLike.mem_coe]
    convert div_mem hvS (pow_mem hzS 11) using 1
    field_simp

theorem goodReduction_div_mem_and_red_div {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) (hb0 : G.red b ≠ 0) :
    a / b ∈ G.A ∧ G.red (a / b) = G.red a / G.red b := by
  have hv : ¬ G.A.valuation b < 1 := by
    intro h; apply hb0; rw [Defs_red_mem G hb]; exact (G.res_eq_zero ⟨b, hb⟩).2 h
  have hb1 : G.A.valuation b = 1 :=
    le_antisymm ((G.A.valuation_le_one_iff b).2 hb) (not_lt.1 hv)
  have hb00 : b ≠ 0 := by rintro rfl; simp at hb1
  have hinv : b⁻¹ ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, map_inv₀, hb1, inv_one]
  have hm : a / b ∈ G.A := by rw [div_eq_mul_inv]; exact G.A.mul_mem _ _ ha hinv
  refine ⟨hm, ?_⟩
  have e1 : G.res ⟨a / b, hm⟩ * G.res ⟨b, hb⟩ = G.res ⟨a, ha⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext; change a / b * b = a; field_simp
  rw [Defs_red_mem G hm, Defs_red_mem G ha, Defs_red_mem G hb, ← e1]
  rw [Defs_red_mem G hb] at hb0
  field_simp

end G
end PadicSections
