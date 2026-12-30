import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocallyPrincipalIdeal

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem sub_residueEmbedding_memMulLocalizationUnder (V : HPlace KK F) (hV : Off (F1 := F1) V) (ι : F1 →ₐ[k1] KK)
    (hιV : ∀ a, V.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1) (t : F1)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k1 ({t} : Set F1)) F1) (a : F1) :
    MemMulLocalizationUnder V.1 (ConstantCompositumSubring KK F1 F) (algebraMap F1 F t - algebraMap KK F (ι t))
      (algebraMap F1 F a - algebraMap KK F (ι a)) := by
  set K0 := IntermediateField.adjoin k1 ({t} : Set F1)
  set Bs := ConstantCompositumSubring KK F1 F
  have hs : (minpoly K0 a).Separable := Algebra.IsSeparable.isSeparable K0 a
  have hGa : aeval a (minpoly K0 a) = 0 := minpoly.aeval K0 a
  have hG' : aeval a (derivative (minpoly K0 a)) ≠ 0 := hs.aeval_derivative_ne_zero hGa
  set G1 : F1[X] := (minpoly K0 a).map (algebraMap K0 F1) with hG1d
  have hG1 : G1.eval a = 0 := by rw [hG1d, eval_map_algebraMap]; exact hGa
  have hG1' : G1.derivative.eval a ≠ 0 := by
    rw [hG1d, derivative_map, eval_map_algebraMap]; exact hG'
  let f1 : F1 →+* Bs := (algebraMap F1 F).codRestrict Bs (fun x => algebraMap_mem_constantCompositumSubring x)
  have hcoe : ∀ (P : F1[X]) (y : Bs),
      (((P.map f1).eval y : Bs) : F) = (P.map (algebraMap F1 F)).eval (y : F) := by
    intro P y
    rw [eval_map, eval_map]
    exact hom_eval₂ P f1 Bs.subtype y
  have hα : (G1.map (algebraMap F1 F)).eval (algebraMap F1 F a) = 0 := by
    rw [eval_map, eval₂_at_apply, hG1, map_zero]
  have hβB : algebraMap KK F (ι a) ∈ Bs := const_mem_constantCompositumSubring _
  obtain ⟨k, hk⟩ := binomExpansion (G1.map f1) (f1 a) (⟨_, hβB⟩ - f1 a)
  rw [add_sub_cancel] at hk
  have hk'' : (G1.map (algebraMap F1 F)).eval (algebraMap KK F (ι a)) =
      (G1.map (algebraMap F1 F)).eval (algebraMap F1 F a) +
      (G1.derivative.map (algebraMap F1 F)).eval (algebraMap F1 F a) *
        (algebraMap KK F (ι a) - algebraMap F1 F a) +
      (k : F) * (algebraMap KK F (ι a) - algebraMap F1 F a) ^ 2 := by
    have h2 := congrArg (fun z : Bs => (z : F)) hk
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
      SubmonoidClass.coe_pow] at h2
    rw [derivative_map, hcoe, hcoe, hcoe] at h2
    exact h2
  rw [hα, zero_add] at hk''
  have hd : (G1.derivative.map (algebraMap F1 F)).eval (algebraMap F1 F a) =
      algebraMap F1 F (G1.derivative.eval a) := by rw [eval_map, eval₂_at_apply]
  rw [hd] at hk''
  set Q := algebraMap F1 F (G1.derivative.eval a) +
    (k : F) * (algebraMap KK F (ι a) - algebraMap F1 F a) with hQd
  have hQB : Q ∈ Bs := Bs.add_mem (algebraMap_mem_constantCompositumSubring _)
    (Bs.mul_mem k.2 (Bs.sub_mem hβB (algebraMap_mem_constantCompositumSubring a)))
  have hQv : ¬ V.1.valuation Q < 1 := by
    intro hQ
    have h1 : V.1.valuation ((k : F) * (algebraMap KK F (ι a) - algebraMap F1 F a)) < 1 :=
      valuation_mul_lt_one_of_mem₁₀ _ (offPlace_bv V hV k.2) (hιV a)
    have h3 : V.1.valuation (algebraMap F1 F (G1.derivative.eval a)) < 1 := by
      have : algebraMap F1 F (G1.derivative.eval a) =
          Q - (k : F) * (algebraMap KK F (ι a) - algebraMap F1 F a) := by rw [hQd]; ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hQ h1)
    exact compositumRingIdeal_unitF V hV hG1' h3
  have hzero : (G1.map ((algebraMap KK F).comp (ι : F1 →+* KK))).eval
      (algebraMap KK F (ι a)) = 0 := by
    rw [eval_map, ← hom_eval₂]
    have : ι a = (ι : F1 →+* KK) a := rfl
    rw [this, eval₂_at_apply, hG1, map_zero, map_zero]
  have hP : ∀ n, G1.coeff n ∈ K0 := by
    intro n; rw [hG1d, coeff_map]; exact SetLike.coe_mem _
  have hGβ := compositumRingIdeal_poly V hV ι t G1 hP hβB
  rw [hzero, sub_zero] at hGβ
  obtain ⟨s, hs, hsv, a0, ha0, hsa⟩ := hGβ
  refine ⟨s * Q, Bs.mul_mem hs hQB, ?_, -a0, Bs.neg_mem ha0, ?_⟩
  · rw [map_mul, not_lt]; exact one_le_mul (not_lt.1 hsv) (not_lt.1 hQv)
  · have : (G1.map (algebraMap F1 F)).eval (algebraMap KK F (ι a)) =
        (algebraMap KK F (ι a) - algebraMap F1 F a) * Q := by rw [hk'', hQd]; ring
    linear_combination (-1 : F) * hsa + s * this

end

end UltralimitFunctionField
end G
end PadicSections
