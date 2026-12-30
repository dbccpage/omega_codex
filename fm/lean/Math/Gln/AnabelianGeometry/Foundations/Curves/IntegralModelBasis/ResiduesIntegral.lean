import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Approximation
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_zero_eq_zero₂ (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  rw [reduction_eq_residueMap M i (M.V i).zero_mem]; exact map_zero _

theorem gaussModel_red_add₂ (M : GaussModel b F) (i : Fin M.n) {u v : F} (hu : u ∈ M.V i) (hv : v ∈ M.V i) :
    M.red i (u + v) = M.red i u + M.red i v := by
  rw [reduction_eq_residueMap M i hu, reduction_eq_residueMap M i hv, reduction_eq_residueMap M i ((M.V i).add_mem _ _ hu hv),
    ← map_add]
  rfl

theorem mem_prolongation_of_mem_integralOverChart (M : GaussModel b F) {a : F} (ha : a ∈ IntegralOverChart b M.t) (i : Fin M.n) : a ∈ M.V i :=
  (regular_of_mem_integralOverChart M ha).1 i

theorem eval_mem_integralOverChart (M : GaussModel b F) (q : Polynomial b.O) : q.eval₂ (ArtinSchreierPicard.up b.O) M.t ∈ IntegralOverChart b M.t := by
  have hT : q.eval₂ (ArtinSchreierPicard.up b.O) M.t ∈ Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω))) := by
    rw [eval₂_eq_sum_range]
    exact Subring.sum_mem _ fun k _ => Subring.mul_mem _
      (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, (q.coeff k).2, rfl⟩))
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _)
  show IsIntegral (Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))) _
  exact isIntegral_algebraMap (R := Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))) (A := F) (x := ⟨_, hT⟩)

theorem eval_eq_coe_polynomialEvalValuationRing (M : GaussModel b F) (i : Fin M.n) (q : Polynomial b.O) :
    q.eval₂ (ArtinSchreierPicard.up b.O) M.t = (PolynomialEvalValuationRing M i q : F) := by
  rw [polynomialEvalValuationRing_coe, aeval_def, eval₂_map]; rfl

theorem red_eval_parameter_eq_aeval (M : GaussModel b F) (i : Fin M.n) (q : Polynomial b.O) :
    M.red i (q.eval₂ (ArtinSchreierPicard.up b.O) M.t) = aeval (M.red i M.t) (q.map b.r) := by
  rw [eval_eq_coe_polynomialEvalValuationRing M i q, reduction_eq_residueMap M i (PolynomialEvalValuationRing M i q).2, ← residueMap_polynomialEvalValuationRing M i q]

theorem isIntegral_red_of_mem_integralOverChart (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ IntegralOverChart b M.t) :
    IsIntegral (Algebra.adjoin κ {M.red i M.t}) (M.red i a) := by
  let S : Subring F :=
    { carrier := {z | z ∈ M.V i ∧ M.red i z ∈ Algebra.adjoin κ {M.red i M.t}}
      mul_mem' := fun {x y} hx hy => ⟨(M.V i).mul_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_mul₃ M i hx.1 hy.1]; exact Subalgebra.mul_mem _ hx.2 hy.2⟩
      one_mem' := ⟨(M.V i).one_mem, by
        rw [reduction_eq_residueMap M i (M.V i).one_mem]; rw [show (⟨1, _⟩ : M.V i) = 1 from rfl, map_one]
        exact Subalgebra.one_mem _⟩
      add_mem' := fun {x y} hx hy => ⟨(M.V i).add_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_add₂ M i hx.1 hy.1]; exact Subalgebra.add_mem _ hx.2 hy.2⟩
      zero_mem' := ⟨(M.V i).zero_mem, by rw [red_zero_eq_zero₂]; exact Subalgebra.zero_mem _⟩
      neg_mem' := fun {x} hx => ⟨(M.V i).neg_mem _ hx.1, by
        have h1 := gaussModel_red_add₂ M i hx.1 ((M.V i).neg_mem _ hx.1)
        rw [add_neg_cancel, red_zero_eq_zero₂] at h1
        rw [eq_neg_of_add_eq_zero_right h1.symm]; exact Subalgebra.neg_mem _ hx.2⟩ }
  have hTS : Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω))) ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro z (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨coordinate_mem_valuationRing M i, Algebra.self_mem_adjoin_singleton κ _⟩
    · refine ⟨(algebraMap_mem_valuationRing_iff M i).2 hc, ?_⟩
      rw [reduction_eq_residueMap M i ((algebraMap_mem_valuationRing_iff M i).2 hc), (M.rd i).2.2.2 ⟨c, hc⟩]
      exact Subalgebra.algebraMap_mem _ _
  have haV := mem_prolongation_of_mem_integralOverChart M ha i
  obtain ⟨p, hpm, hpa⟩ := (ha : IsIntegral (Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))) a)
  have hl : p.map (algebraMap _ F) ∈ Polynomial.lifts (M.V i).subtype := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    exact ⟨⟨_, (hTS (p.coeff n).2).1⟩, rfl⟩
  obtain ⟨p₁, hp₁, -, hp₁m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  have h0 : p₁.eval ⟨a, haV⟩ = 0 := by
    apply Subtype.ext
    have : ((M.V i).subtype (p₁.eval ⟨a, haV⟩)) = (p₁.map (M.V i).subtype).eval a := by
      rw [eval_map, ← eval₂_hom]; rfl
    rw [show ((p₁.eval ⟨a, haV⟩ : M.V i) : F) = (M.V i).subtype (p₁.eval ⟨a, haV⟩) from rfl, this, hp₁,
      eval_map]
    exact hpa
  rw [reduction_eq_residueMap M i haV]
  refine isIntegral_of_monic_coeff_mem_range₂ (p := p₁.map (M.R i)) (hp₁m.map _) (fun n => ?_) ?_
  · rw [coeff_map]
    have hmem : ((p₁.coeff n : M.V i) : F) ∈ S := by
      have : ((p₁.coeff n : M.V i) : F) = (p.map (algebraMap _ F)).coeff n := by
        rw [← hp₁, coeff_map]; rfl
      rw [this, coeff_map]; exact hTS (p.coeff n).2
    have h2 := hmem.2
    rw [reduction_eq_residueMap M i hmem.1] at h2
    exact ⟨⟨_, h2⟩, rfl⟩
  · rw [eval_map, eval₂_hom, h0, map_zero]

end
end PadicSections.G.LocalCurveModels
