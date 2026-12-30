import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.DiscPermutation
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical Filter Topology IntermediateField Polynomial
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6F
variable {F : Type} [Field F]

theorem mem_valuationSubring_of_monic_relation₄ (V : ValuationSubring F) (x : F) (d : ℕ) (hd : 0 < d) (c : ℕ → F) (hc : ∀ i < d, c i ∈ V)
    (h : x ^ d + ∑ i ∈ Finset.range d, c i * x ^ i = 0) : x ∈ V := by
  by_contra hx
  have h1 : 1 < V.valuation x := by
    rw [← not_le, V.valuation_le_one_iff]; exact hx
  have hx0 : V.valuation x ≠ 0 := by intro h0; rw [h0] at h1; exact not_lt.2 zero_le' h1
  have hlt : V.valuation (∑ i ∈ Finset.range d, c i * x ^ i) < V.valuation x ^ d := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hx0)
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc V.valuation (c i) * V.valuation x ^ i ≤ 1 * V.valuation x ^ i := by
          gcongr; exact (V.valuation_le_one_iff _).2 (hc i hi')
      _ = V.valuation x ^ i := one_mul _
      _ < V.valuation x ^ d := pow_lt_pow_right₀ h1 hi'
  have e : x ^ d = -∑ i ∈ Finset.range d, c i * x ^ i := eq_neg_of_add_eq_zero_left h
  have := congrArg V.valuation e
  rw [Valuation.map_neg, map_pow] at this
  rw [← this] at hlt
  exact lt_irrefl _ hlt

variable {Ω : Type} [Field Ω] [Algebra Ω F]

theorem aeval_mem_valuationSubring₃ (V : ValuationSubring F) (hV : ∀ c : Ω, algebraMap Ω F c ∈ V) {u : F} (hu : u ∈ V)
    (f : Polynomial Ω) : aeval u f ∈ V := by
  rw [aeval_eq_sum_range]
  refine V.sum_mem (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact V.mul_mem _ _ (hV _) (V.pow_mem hu _)

theorem exists_mul_aeval_eq_aeval_of_mem_adjoin₂ {u c : F} (hc : c ∈ Ω⟮u⟯) : ∃ f g : Polynomial Ω, aeval u g ≠ 0 ∧ c * aeval u g = aeval u f := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := Ω) (α := u) c).1 hc
  by_cases hs : aeval u s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hrs, hs, div_zero]; simp
  · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩

end O6F

section O6F2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem inv_coordinate_mem_place_over_disc (i : Fin (r + 1)) (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P (X.w i)) : M.t⁻¹ ∈ P.1 := by
  refine mem_place_of_mem_integralOverChart hP ?_
  rw [chart_discCentre_eq_inv]
  have h : M.t⁻¹ ∈ Subring.closure (insert M.t⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  exact isIntegral_algebraMap (x := (⟨M.t⁻¹, h⟩ : Subring.closure (insert M.t⁻¹ (algebraMap Ω F '' (b.O : Set Ω)))))

theorem exists_div_regular_on_disc (i : Fin (r + 1)) (a : F) : ∃ a1 a2 : F, a2 ≠ 0 ∧ a = a1 * a2⁻¹ ∧
    (∀ P, M.PlaceReducesTo₂ P (X.w i) → a1 ∈ P.1) ∧ (∀ P, M.PlaceReducesTo₂ P (X.w i) → a2 ∈ P.1) := by
  set u := M.t⁻¹ with hudef
  have hu : ∀ P, M.PlaceReducesTo₂ P (X.w i) → u ∈ P.1 := inv_coordinate_mem_place_over_disc X i
  have hfd : FiniteDimensional Ω⟮M.t⟯ F := by
    obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := M.ff.1
    exact finiteDimensional_adjoin_of_transcendental₂ hfg x0 hx0 halg M.t M.ff.2.1
  have hint : IsIntegral Ω⟮M.t⟯ a := Algebra.IsIntegral.isIntegral a
  set p := minpoly Ω⟮M.t⟯ a with hp
  have hpm : p.Monic := minpoly.monic hint
  set d := p.natDegree with hddef
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hsub : Ω⟮M.t⟯ ≤ Ω⟮u⟯ := adjoin_simple_le_iff.2 (by
    have := inv_mem (mem_adjoin_simple_self Ω u)
    simpa [hudef] using this)
  have hrep : ∀ i' : ℕ, ∃ f g : Polynomial Ω, aeval u g ≠ 0 ∧ ((p.coeff i' : Ω⟮M.t⟯) : F) * aeval u g = aeval u f :=
    fun i' => exists_mul_aeval_eq_aeval_of_mem_adjoin₂ (hsub (p.coeff i').2)
  choose f g hg hfg using hrep
  set Dd := ∏ i' ∈ Finset.range d, aeval u (g i') with hDd
  have hD0 : Dd ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i' _ => hg i')
  have hDm : ∀ P, M.PlaceReducesTo₂ P (X.w i) → Dd ∈ P.1 := fun P hP =>
    P.1.prod_mem (fun k _ => aeval_mem_valuationSubring₃ P.1 P.2.1 (hu P hP) _)
  refine ⟨Dd * a, Dd, hD0, by field_simp, fun P hP => ?_, hDm⟩
  apply mem_valuationSubring_of_monic_relation₄ P.1 (Dd * a) d hd (fun i' => Dd ^ (d - i') * (p.coeff i' : F))
  · intro i' hi'
    have e1 : Dd * (p.coeff i' : F) = (∏ k ∈ (Finset.range d).erase i', aeval u (g k)) * aeval u (f i') := by
      rw [← hfg i', hDd, ← Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi')]; ring
    have e2 : Dd ^ (d - i') * (p.coeff i' : F) = Dd ^ (d - i' - 1) * (Dd * (p.coeff i' : F)) := by
      rw [← mul_assoc, ← pow_succ]; congr 2; omega
    rw [e2, e1]
    exact P.1.mul_mem _ _ (P.1.pow_mem (hDm P hP) _) (P.1.mul_mem _ _
      (P.1.prod_mem (fun k _ => aeval_mem_valuationSubring₃ P.1 P.2.1 (hu P hP) _)) (aeval_mem_valuationSubring₃ P.1 P.2.1 (hu P hP) _))
  · have h0 := minpoly.aeval Ω⟮M.t⟯ a
    rw [aeval_eq_sum_range, Finset.sum_range_succ] at h0
    have hc : p.coeff d = 1 := hpm.coeff_natDegree
    have h1 := congrArg (fun z => Dd ^ d * z) h0
    simp only [mul_zero, mul_add, Finset.mul_sum] at h1
    rw [← h1, add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun i' hi' => ?_)
      have hi2 : i' ≤ d := (Finset.mem_range.1 hi').le
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_pow]
      rw [show Dd ^ d = Dd ^ (d - i') * Dd ^ i' by rw [← pow_add, Nat.sub_add_cancel hi2]]
      ring
    · rw [← hp, ← hddef, hc, one_smul, mul_pow]

end O6F2
end PadicSections.G.LocalCurveModels
