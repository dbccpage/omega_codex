import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TraitExistence.AlgClosedResidueField
open IsLocalRing Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)

def SameValues (F : IntermediateField K Ω) : Prop :=
  ∀ y ∈ F, ∃ x : K, O.valuation y = O.valuation (algebraMap K Ω x)

variable (F : IntermediateField K Ω)

abbrev tr : ValuationSubring F := O.comap (algebraMap F Ω)

def incl : tr O F →+* O where
  toFun x := ⟨((x : F) : Ω), x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def wF : tr O F →+* F where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma wF_injective : Function.Injective (wF O F) := fun _ _ h => Subtype.ext h

instance incl_isLocalHom : IsLocalHom (incl O F) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : O.valuation ((incl O F a : O) : Ω) = 1 := (O.valuation_eq_one_iff _).1 ha
  have ha0 : (a : F) ≠ 0 := by
    intro h0
    have h2 : ((incl O F a : O) : Ω) = 0 := by
      show ((a : F) : Ω) = 0
      rw [h0]; rfl
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  have hinv : ((a : F))⁻¹ ∈ tr O F := by
    show algebraMap F Ω ((a : F))⁻¹ ∈ O
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    have h3 : algebraMap F Ω (a : F) = ((incl O F a : O) : Ω) := rfl
    rw [h3, h1, inv_one]
  exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : tr O F) (Subtype.ext (mul_inv_cancel₀ ha0))

variable {O F}

lemma coe_eval₂_incl (α : O) (q : (tr O F)[X]) :
    ((eval₂ (incl O F) α q : O) : Ω) = aeval (α : Ω) (q.map (wF O F)) := by
  rw [aeval_def, eval₂_map]
  have h := Polynomial.hom_eval₂ q (incl O F) O.subtype α
  have e : O.subtype.comp (incl O F) = (algebraMap F Ω).comp (wF O F) := RingHom.ext fun _ => rfl
  rw [e] at h
  exact h

lemma residue_eval₂_incl (α : O) (q : (tr O F)[X]) :
    residue O (eval₂ (incl O F) α q)
      = eval₂ (ResidueField.map (incl O F)) (residue O α) (q.map (residue (tr O F))) := by
  rw [eval₂_map, Polynomial.hom_eval₂, ResidueField.map_comp_residue]

lemma value_small (hF : SameValues O F) (p : (tr O F)[X])
    (hirr : Irreducible (p.map (residue (tr O F)))) (hpm : p.Monic)
    (α : O) (hα : eval₂ (incl O F) α p = 0)
    (r : F[X]) (hr : r.degree < p.degree) :
    ∃ x : K, O.valuation (aeval (α : Ω) r) = O.valuation (algebraMap K Ω x) := by
  classical
  by_cases hr0 : r = 0
  · exact ⟨0, by simp [hr0]⟩
  obtain ⟨j, hj, hjmax⟩ := r.support.exists_max_image
    (fun i => O.valuation (algebraMap F Ω (r.coeff i))) (Polynomial.support_nonempty.2 hr0)
  have hc : r.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hvc : O.valuation (algebraMap F Ω (r.coeff j)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]; exact hc
  set b : F[X] := C (r.coeff j)⁻¹ * r with hb_def
  have hbcoeff : ∀ i, b.coeff i ∈ tr O F := by
    intro i
    show algebraMap F Ω (b.coeff i) ∈ O
    rw [← O.valuation_le_one_iff, hb_def, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : r.coeff i = 0
    · simp [hi]
    · have h4 := hjmax i (Polynomial.mem_support_iff.2 hi)
      calc (O.valuation (algebraMap F Ω (r.coeff j)))⁻¹ * O.valuation (algebraMap F Ω (r.coeff i))
          ≤ (O.valuation (algebraMap F Ω (r.coeff j)))⁻¹ * O.valuation (algebraMap F Ω (r.coeff j)) :=
            by gcongr
        _ = 1 := inv_mul_cancel₀ hvc
  obtain ⟨bW, hbW⟩ : b ∈ Polynomial.lifts (wF O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hbcoeff n⟩, rfl⟩
  replace hbW : bW.map (wF O F) = b := hbW
  let _ : Algebra (ResidueField (tr O F)) (ResidueField O) := (ResidueField.map (incl O F)).toAlgebra
  have hpbar_root : aeval (residue O α) (p.map (residue (tr O F))) = 0 := by
    rw [aeval_def]
    show eval₂ (ResidueField.map (incl O F)) (residue O α) (p.map (residue (tr O F))) = 0
    rw [← residue_eval₂_incl, hα, map_zero]
  have hmin : p.map (residue (tr O F)) = minpoly _ (residue O α) :=
    minpoly.eq_of_irreducible_of_monic hirr hpbar_root (hpm.map _)
  have hbW_j : bW.coeff j = 1 := by
    apply wF_injective O F
    rw [map_one, ← Polynomial.coeff_map, hbW, hb_def, coeff_C_mul, inv_mul_cancel₀ hc]
  have hbbar0 : bW.map (residue (tr O F)) ≠ 0 := by
    intro h
    have h5 := congrArg (fun q => q.coeff j) h
    simp only [coeff_map, hbW_j, map_one, coeff_zero] at h5
    exact one_ne_zero h5
  have hdeg : (bW.map (residue (tr O F))).degree < (p.map (residue (tr O F))).degree := by
    calc (bW.map (residue (tr O F))).degree ≤ bW.degree := degree_map_le
      _ = b.degree := by rw [← hbW, degree_map_eq_of_injective (wF_injective O F)]
      _ = r.degree := by rw [hb_def]; exact degree_C_mul (inv_ne_zero hc)
      _ < p.degree := hr
      _ = (p.map (residue (tr O F))).degree := (hpm.degree_map _).symm
  have hne : aeval (residue O α) (bW.map (residue (tr O F))) ≠ 0 := by
    intro h0
    have h6 := minpoly.degree_le_of_ne_zero _ _ hbbar0 h0
    rw [← hmin] at h6
    exact absurd hdeg (not_lt.2 h6)
  have hunit : IsUnit (eval₂ (incl O F) α bW) := by
    rw [← residue_ne_zero_iff_isUnit, residue_eval₂_incl]; exact hne
  have hv1 : O.valuation (aeval (α : Ω) b) = 1 := by
    rw [← hbW, ← coe_eval₂_incl]; exact (O.valuation_eq_one_iff _).1 hunit
  have hrb : r = C (r.coeff j) * b := by
    rw [hb_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  obtain ⟨x, hx⟩ := hF _ (r.coeff j).2
  refine ⟨x, ?_⟩
  rw [hrb, map_mul, aeval_C, map_mul, hv1, mul_one]
  exact hx

theorem sameValues_adjoin (hF : SameValues O F) (p : (tr O F)[X])
    (hirr : Irreducible (p.map (residue (tr O F)))) (hpm : p.Monic)
    (α : O) (hα : eval₂ (incl O F) α p = 0) :
    SameValues O ((IntermediateField.adjoin F {(α : Ω)}).restrictScalars K) := by
  intro y hy
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_adjoin_simple_iff] at hy
  obtain ⟨r, s, rfl⟩ := hy
  have hpF : aeval (α : Ω) (p.map (wF O F)) = 0 := by
    rw [← coe_eval₂_incl, hα]; rfl
  have key : ∀ q : F[X], ∃ x : K,
      O.valuation (aeval (α : Ω) q) = O.valuation (algebraMap K Ω x) := by
    intro q
    rw [← aeval_modByMonic_eq_self_of_root hpF]
    apply value_small hF p hirr hpm α hα
    calc (q %ₘ p.map (wF O F)).degree < (p.map (wF O F)).degree :=
          degree_modByMonic_lt _ (hpm.map _)
      _ = p.degree := degree_map_eq_of_injective (wF_injective O F) _
  obtain ⟨x1, h1⟩ := key r
  obtain ⟨x2, h2⟩ := key s
  exact ⟨x1 / x2, by rw [map_div₀, map_div₀, h1, h2, map_div₀]⟩

end
end ArtinAllFieldsProofs.TraitExistence.AlgClosedResidueField
