import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.UniformizerCriterion
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.CoefficientProjection
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RationalPointExistence

theorem ex_pi (K k : Type) [Field K] [Field k] [Algebra K k] : ∃ π : k →ₗ[K] K, π 1 = 1 := by
  let β := Module.Basis.ofVectorSpace K k
  have h1 : β.repr 1 ≠ 0 := by
    intro h; exact one_ne_zero (β.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h1
  refine ⟨(β.repr 1 j)⁻¹ • β.coord j, ?_⟩
  rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hj]

theorem dnPt_of (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hCf : CurveWithFormSecondClause) (hPv : PlaceDivisorSecondStatement) : CurveDescentToBase.DnPt := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF
  have hk1 : ∀ a : K, algebraMap k C.F (algebraMap K k a) ∈ F₁ := fun a =>
    hF.1 ⟨algebraMap K k a, ⟨a, rfl⟩, rfl⟩
  have hcK : ∀ a : K, algebraMap Ω C.F (algebraMap K Ω a) = algebraMap k C.F (algebraMap K k a) :=
    fun a => by rw [IsScalarTower.algebraMap_apply k Ω C.F, ← IsScalarTower.algebraMap_apply K k Ω]
  have hsub : ∀ f ∈ F₁, f ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun f hf => by
    rw [← hF.2.1]; exact Subfield.subset_closure (Or.inr hf)
  have hclo : Subfield.closure ((F₁ : Set C.F) ∪
      algebraMap Ω C.F '' ((⊥ : IntermediateField K Ω) : Set Ω)) ≤ F₁ := by
    rw [Subfield.closure_le]
    refine Set.union_subset le_rfl ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
    rw [hcK]; exact hk1 c
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU' C hC
  obtain ⟨-, -, hd3, -⟩ := hDe2 p k k Ω hp hU' C hC Δ
  obtain ⟨t, htF, hdt⟩ := UniformizerCriterion.exists_derivation_ne_zero₂ C Δ F₁ hF
  obtain ⟨Dt, hDt⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hdt
  obtain ⟨c, hc⟩ := UniformizerCriterion.choose_c hU hK C (Δ.K₀.support ∪ Dt.support) t
  set s : C.F := t - algebraMap Ω C.F (algebraMap K Ω c) with hsdef
  have hdrs : Δ.dr s = Δ.dr t := by rw [hsdef, map_sub, Δ.dr.map_algebraMap, sub_zero]
  have hsnc : s ∉ Set.range (algebraMap Ω C.F) := by
    rintro ⟨b, hb⟩
    apply hdt
    rw [← hdrs, ← hb]
    exact Δ.dr.map_algebraMap b
  have : IsAlgClosed Ω := hU'.2.2.1
  obtain ⟨v, hv⟩ := PadicSections.G.fontaineMazurCompatibleSystem₂_zero (k := Ω) hC.1 hsnc
  have hvbad : v ∉ Δ.K₀.support ∪ Dt.support := fun h => hc v h hv
  rw [Finset.mem_union, not_or, Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_not,
    not_not] at hvbad
  obtain ⟨τ, hτ, -⟩ := (PadicSections.H.placesDiscreteFiniteDegree_holds Ω C.F hC.1 v).1
  have hdτ : v.1.valuation (Δ.dr τ) = 1 := by rw [Δ.hK v τ hτ, hvbad.1, neg_zero, zpow_zero]
  have hdtv : v.1.valuation (Δ.dr t) = 1 := by rw [hDt v τ hτ, hvbad.2, zpow_zero]
  have hu : v.1.valuation (Δ.dr t / Δ.dr τ) = 1 := by rw [map_div₀, hdtv, hdτ, div_one]
  have key := hd3 v τ (-1) s hτ
  rw [hdrs] at key
  norm_num at key
  have hcf : C.cf v τ (-1) s ≠ 0 := by
    rw [← key]; exact UniformizerCriterion.coeff_zero_ne_zero_of_valuation_eq_one hCf hp hU' C hC v τ hτ _ hu
  have hs0 : s ≠ 0 := fun h => hsnc ⟨0, by rw [map_zero, h]⟩
  have hsu : B.IsUnif v s := UniformizerCriterion.unif_s hCf hp hU' C hC v τ hτ s hs0 hv hcf
  have hsF : s ∈ F₁ := F₁.sub_mem htF (by rw [hcK]; exact hk1 c)
  have hvPt : C.IsRationalPointOver (k0 k k Ω) v :=
    NongenericPointRational.rationalPoint_of_not_generic hPv hp hU' C hC v (NongenericPointRational.not_generic_of_isUnif (hsub s hsF) hsu)
  obtain ⟨π, hπ⟩ := ex_pi K k
  refine ⟨v, ⟨s, Subfield.subset_closure (Or.inl hsF), hsu⟩, fun (f : C.F) hf hfv => ?_⟩
  have hfF : f ∈ F₁ := hclo hf
  obtain ⟨a₀, ha₀, hfa⟩ := hvPt.2 f (hsub f hfF) hfv
  obtain ⟨a', rfl⟩ := ha₀
  have hfa' : v.1.valuation (f - algebraMap k C.F a') < 1 := by
    rw [IsScalarTower.algebraMap_apply k Ω C.F]; exact hfa
  have hvs0 : v.1.valuation s ≠ 0 := by rwa [Ne, map_eq_zero]
  set q : C.F := (f - algebraMap k C.F a') * s⁻¹ with hqdef
  have hqv : q ∈ v.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, hqdef, map_mul, map_inv₀]
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 hvs0), one_mul]
    exact hsu.2 _ hfa'
  have hqk : q ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    refine Subfield.mul_mem _ (Subfield.sub_mem _ (hsub f hfF) ?_) (Subfield.inv_mem _ (hsub s hsF))
    rw [IsScalarTower.algebraMap_apply k Ω C.F]
    exact Subfield.subset_closure (Or.inr ⟨_, ⟨a', rfl⟩, rfl⟩)
  obtain ⟨n, cc, ff, hff, hrep⟩ := hF.2.2.2 v hvPt q hqk hqv
  have hsq : s * q = f - algebraMap k C.F a' := by
    rw [hqdef]; field_simp
  let x : Fin (n + 2) → C.F := Fin.append (fun i => s * ff i) ![f, 1]
  let w : Fin (n + 2) → k := Fin.append (fun i => -cc i) ![1, -a']
  have hx : ∀ i, x i ∈ F₁ := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [x, Fin.append_left]; exact F₁.mul_mem hsF (hff i).1
    · simp only [x, Fin.append_right]
      fin_cases i
      · exact hfF
      · exact F₁.one_mem
  have hcomm : ∀ (r : k) (y : C.F), r • (s * y) = s * (r • y) := fun r y => by
    rw [Algebra.smul_def, Algebra.smul_def]; ring
  have h0 : ∑ i, w i • x i = 0 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [w, x, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, one_smul, neg_smul, Finset.sum_neg_distrib, mul_smul_comm]
    simp only [hcomm]
    rw [← Finset.mul_sum, ← hrep, hsq, Algebra.smul_def, mul_one]
    ring
  have hpj := PadicSections.G.Mv.LinearProjectionToBase.pj C F₁ hF w x hx h0 π
  rw [Fin.sum_univ_add, Fin.sum_univ_two] at hpj
  simp only [w, x, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, map_neg, hπ, map_one, one_smul, neg_smul, Finset.sum_neg_distrib,
    mul_smul_comm] at hpj
  simp only [hcomm] at hpj
  rw [← Finset.mul_sum, Algebra.smul_def (algebraMap K k (π a')), mul_one] at hpj
  refine ⟨algebraMap K Ω (π a'), IntermediateField.algebraMap_mem _ _, ?_⟩
  have hE : f - algebraMap Ω C.F (algebraMap K Ω (π a')) =
      s * ∑ i, algebraMap K k (π (cc i)) • ff i := by
    rw [hcK]; linear_combination hpj
  show v.1.valuation (f - algebraMap Ω C.F (algebraMap K Ω (π a'))) < 1
  rw [hE, map_mul]
  have hS2 : ∑ i, algebraMap K k (π (cc i)) • ff i ∈ v.1 :=
    v.1.sum_mem fun i _ => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k Ω C.F]
      exact v.1.mul_mem _ _ (v.2.1 _) (hff i).2
  calc v.1.valuation s * v.1.valuation _ ≤ v.1.valuation s * 1 :=
        mul_le_mul' le_rfl ((ValuationSubring.valuation_le_one_iff _ _).2 hS2)
    _ < 1 := by rw [mul_one]; exact hsu.1

end RationalPointExistence

end PadicSections.G.Mv
