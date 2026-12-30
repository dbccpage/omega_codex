import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.EvaluationKernel
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.IntegralElements
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.ValueAtPlace

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem bivariateAeval_mem_place (V : B.HPlace k Y) (z y : Y) (hz : z ∈ V.1) (hy : y ∈ V.1)
    (Q : k[X][X]) : BivariateAeval z y Q ∈ V.1 := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR => rw [map_add]; exact V.1.add_mem _ _ hQ hR
  | monomial n g =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, bivariateAeval_X, bivariateAeval_C]
    exact V.1.mul_mem _ _ (aeval_mem_place₄ V z hz g) (V.1.pow_mem hy n)

abbrev AffineCoordinateSubring (z y : Y) : Subring Y := (BivariateAeval (k := k) z y).range

def AffinePointIdeal (z y : Y) (a b : k) : Ideal (AffineCoordinateSubring (k := k) z y) :=
  Ideal.span {(BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)),
    (BivariateAeval (k := k) z y).rangeRestrict (X - C (C b))}

theorem coe_rangeRestrict_fst_sub_const (z y : Y) (a : k) :
    (((BivariateAeval (k := k) z y).rangeRestrict (C (X - C a)) : AffineCoordinateSubring (k := k) z y) : Y)
      = z - algebraMap k Y a := by
  rw [RingHom.coe_rangeRestrict, bivariateAeval_C]; simp

theorem coe_rangeRestrict_snd_sub_const (z y : Y) (b : k) :
    (((BivariateAeval (k := k) z y).rangeRestrict (X - C (C b)) : AffineCoordinateSubring (k := k) z y) : Y)
      = y - algebraMap k Y b := by
  rw [RingHom.coe_rangeRestrict, map_sub, bivariateAeval_X, bivariateAeval_CC]

theorem affinePointIdeal_cc (z y : Y) (c : k) :
    (((BivariateAeval (k := k) z y).rangeRestrict (C (C c)) : AffineCoordinateSubring (k := k) z y) : Y)
      = algebraMap k Y c := by
  rw [RingHom.coe_rangeRestrict, bivariateAeval_CC]

theorem affineCoordinateSubring_exists_const_mod_point_ideal (z y : Y) (a b : k) (x : AffineCoordinateSubring (k := k) z y) :
    ∃ c : k, x - (BivariateAeval (k := k) z y).rangeRestrict (C (C c)) ∈ AffinePointIdeal z y a b := by
  obtain ⟨Q, hQ⟩ := (BivariateAeval (k := k) z y).rangeRestrict_surjective x
  refine ⟨BivariateEvalAtPoint a b Q, ?_⟩
  have h : (BivariateAeval (k := k) z y).rangeRestrict (Q - C (C (BivariateEvalAtPoint a b Q))) ∈
      AffinePointIdeal z y a b := by
    rw [AffinePointIdeal, ← Set.image_pair, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ (sub_bivariateEvalAtPoint_mem_span a b Q)
  rwa [map_sub (BivariateAeval (k := k) z y).rangeRestrict Q, hQ] at h

theorem HhpFixUniqA_key (z y : Y) (a b : k) (T : B.HPlace k Y)
    (hT1 : T.1.valuation (z - algebraMap k Y a) < 1) (hT2 : T.1.valuation (y - algebraMap k Y b) < 1) :
    (∀ x : AffineCoordinateSubring (k := k) z y, (x : Y) ∈ T.1) ∧
    (∀ m ∈ AffinePointIdeal z y a b, T.1.valuation (m : Y) < 1) ∧
    (∀ x : AffineCoordinateSubring (k := k) z y, x ∉ AffinePointIdeal z y a b → T.1.valuation (x : Y) = 1) := by
  have hz := PlaceResidueConstants.mem_of_lt T hT1
  have hy := PlaceResidueConstants.mem_of_lt T hT2
  have h1 : ∀ x : AffineCoordinateSubring (k := k) z y, (x : Y) ∈ T.1 := by
    rintro ⟨x, Q, rfl⟩
    exact bivariateAeval_mem_place T z y hz hy Q
  have h2 : ∀ m ∈ AffinePointIdeal z y a b, T.1.valuation (m : Y) < 1 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [hx, coe_rangeRestrict_fst_sub_const]; exact hT1
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, coe_rangeRestrict_snd_sub_const]; exact hT2
    | zero => simp
    | add x y' _ _ hx hy' =>
      rw [Subring.coe_add]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy')
    | smul r x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, map_mul]
      exact (mul_le_of_le_one_left' ((T.1.valuation_le_one_iff _).2 (h1 r))).trans_lt hx
  refine ⟨h1, h2, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := affineCoordinateSubring_exists_const_mod_point_ideal z y a b x
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hx
    simpa using hc
  have hv := h2 _ hc
  rw [AddSubgroupClass.coe_sub, affinePointIdeal_cc] at hv
  apply le_antisymm ((T.1.valuation_le_one_iff _).2 (h1 x))
  by_contra hlt
  push Not at hlt
  have : T.1.valuation (algebraMap k Y c) < 1 := by
    have e : algebraMap k Y c = (x : Y) - ((x : Y) - algebraMap k Y c) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hv)
  rw [PadicSections.V.CPDeg1_vconst T hc0] at this
  exact lt_irrefl _ this

end

end G
end PadicSections
