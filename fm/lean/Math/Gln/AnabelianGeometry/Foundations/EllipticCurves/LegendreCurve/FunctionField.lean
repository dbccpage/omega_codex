import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.GenericPointUniversal
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.SecondGeneratorDegree
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K : Type} [Field K]

def LegendreDefiningPolynomial (a : K) : (RatFunc K)[X] :=
  X ^ 2 - C (RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap K (RatFunc K) a))

theorem legendreDefiningPolynomial_monic (a : K) : (LegendreDefiningPolynomial a).Monic := monic_X_pow_sub_C _ two_ne_zero

theorem Pg_irreducible (a : K) : Irreducible (LegendreDefiningPolynomial a) := by
  rw [(legendreDefiningPolynomial_monic a).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [LegendreDefiningPolynomial, natDegree_X_pow_sub_C])
    (by rw [LegendreDefiningPolynomial, natDegree_X_pow_sub_C]; norm_num)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots (legendreDefiningPolynomial_monic a).ne_zero, IsRoot, LegendreDefiningPolynomial] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact not_sq (a := a) (x := RatFunc.X) (y := r) (RatFunc.transcendental_X (K := K)) (by rw [RatFunc.adjoin_X]; trivial)
    (by linear_combination hr)

instance FactIrreducibleLegendrePolynomial (a : K) : Fact (Irreducible (LegendreDefiningPolynomial a)) := ⟨Pg_irreducible a⟩

theorem gen_ex [IsAlgClosed K] {a : K} (ha : IsLegendreParameter a) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (u : PtL a L), PadicSections.G.LocalCurveModels.H.IsGenericLegendrePoint a u := by
  let L := AdjoinRoot (LegendreDefiningPolynomial a)
  let x : L := algebraMap (RatFunc K) L RatFunc.X
  let y : L := AdjoinRoot.root (LegendreDefiningPolynomial a)
  have hA : algebraMap K L a = algebraMap (RatFunc K) L (algebraMap K (RatFunc K) a) :=
    IsScalarTower.algebraMap_apply K (RatFunc K) L a
  have q : y ^ 2 = x * (x - 1) * (x - algebraMap K L a) := by
    have h0 : aeval y (LegendreDefiningPolynomial a) = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval y (X ^ 2 - C (RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap K (RatFunc K) a))) = 0 at h0
    rw [map_sub, map_pow, aeval_X, aeval_C] at h0
    rw [hA]
    simp only [x, map_mul, map_sub, map_one] at h0 ⊢
    linear_combination h0
  have hx : Transcendental K x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) L).injective).2 (RatFunc.transcendental_X (K := K))
  have htop : IntermediateField.adjoin K {x, y} = ⊤ := by
    apply eq_top_iff.mpr
    rintro z -
    set S := IntermediateField.adjoin K {x, y}
    have hxS : x ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hyS : y ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hR : ∀ c : RatFunc K, algebraMap (RatFunc K) L c ∈ S := by
      intro c
      have hc : c ∈ IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} := by rw [RatFunc.adjoin_X]; trivial
      have hm : algebraMap (RatFunc K) L c ∈ (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)}).map
          (IsScalarTower.toAlgHom K (RatFunc K) L) := by
        show _ ∈ (((IntermediateField.adjoin K {(RatFunc.X : RatFunc K)}).map
          (IsScalarTower.toAlgHom K (RatFunc K) L) : IntermediateField K L) : Set L)
        rw [IntermediateField.coe_map]; exact ⟨c, hc, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
      exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hm
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    induction g using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact hR c
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | monomial n c _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact mul_mem (hR c) (pow_mem hyS _)
  have hF : IsFunField K L := PadicSections.G.PlaneCurveSecondGenerator.funField inferInstance x y
    (X ^ 2 - C (X * (X - 1) * (X - C a))) (X_pow_sub_C_ne_zero two_pos _) hx (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom, eval₂_mul, eval₂_X, eval₂_sub, eval₂_one]
      rw [q]; ring) htop
  have hn := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ (PadicSections.G.LegendreSpecialization.legendreParameter_map₂ (algebraMap K L) ha) q
  exact ⟨L, inferInstance, inferInstance, Point.some x y hn, hF, x, y, ⟨hn, rfl⟩, htop⟩

theorem _root_.PadicSections.G.LocalCurveModels.H.KE_of_SP (hSP : ArtinSchreierPicard.SmoothPlanePointProposition) : PadicSections.G.LocalCurveModels.H.GenericPointStatement₄ := by
  intro K _ _ a ha
  refine ⟨gen_ex ha, fun L _ _ u hG => ?_⟩
  obtain ⟨n, b, p⟩ := valueAtPlace_bijective_of_generic hSP ha hG
  exact ⟨n, b, p, fun L' _ _ v hv => exists_algHom_map_generic_eq ha hG v hv⟩

end PadicSections.G.LegendreFunctionField
