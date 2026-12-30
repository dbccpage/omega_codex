import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Expansion
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Eisenstein

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {z v : ValuationSubring X.Ω} {t f g : X.Ω}

namespace IsParameter

theorem isAlgebraic_expansion (ht : IsParameter z t) (hf : f ∈ germs z) :
    IsAlgebraic (Polynomial ℂ_[p]) (expansion z t f) := by
  let c : X.k →+* germs z := (algebraMap X.k X.Ω).codRestrict _
    fun a => constant_mem_germs ht.isPlace (algebraMap _ _ a)
  let φ := Polynomial.eval₂RingHom c ⟨t, ht.mem_germs⟩
  let _ : Algebra (Polynomial X.k) (germs z) := φ.toAlgebra
  have hC (a : X.k) : algebraMap _ (germs z) (Polynomial.C a) = c a := Polynomial.eval₂_C _ _
  have hX : algebraMap (Polynomial X.k) (germs z) .X = ⟨t, ht.mem_germs⟩ := Polynomial.eval₂_X _ _
  let e := Polynomial.algEquivOfTranscendental X.k t ht.transcendental
  have h₁ : IsAlgebraic (Algebra.adjoin X.k {t}) f :=
    IntermediateField.isAlgebraic_adjoin_iff.1 ((X.isCurve.isAlgebraic_adjoin ht.transcendental).1 f)
  have h₂ : IsAlgebraic (Polynomial X.k) (⟨f, hf⟩ : germs z) :=
    IsAlgebraic.of_ringHom_of_comp_eq e (germs z).subtype h₁ e.surjective Subtype.val_injective
      (Polynomial.ringHom_ext (fun a => by simp [hC, e, c]) (by simp [hX, e]))
  refine h₂.ringHom_of_comp_eq (Polynomial.mapRingHom ((toComplex X).comp (algebraMap X.k _)))
    ht.expansionHom (Polynomial.map_injective _ (RingHom.injective _))
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simpa [hC, c, PowerSeries.algebraMap_apply'] using (ht.expansion_constant (algebraMap _ _ a)).symm
  · simp [hX, PowerSeries.algebraMap_apply', ht.expansion_self]

theorem exists_radius (ht : IsParameter z t) (hf : f ∈ germs z) :
    ∃ ρ > (0 : ℝ), ∀ i ≠ 0, ‖coeff i (expansion z t f)‖ * ρ ^ i ≤ 1 :=
  exists_radius_of_isAlgebraic (ht.isAlgebraic_expansion hf)

theorem coeff_constant_mul (ht : IsParameter z t) (a : X.constants) (hf : f ∈ germs z) (i : ℕ) :
    coeff i (expansion z t (a * f)) = toComplex X a * coeff i (expansion z t f) := by
  rw [ht.expansion_mul (constant_mem_germs ht.isPlace a) hf, ht.expansion_constant,
    PowerSeries.coeff_C_mul]

theorem norm_coeff_constant_le (ht : IsParameter z t) (a : X.constants) (i : ℕ) :
    ‖coeff i (expansion z t a)‖ ≤ ‖toComplex X a‖ := by
  rw [ht.expansion_constant, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem norm_coeff_neg (ht : IsParameter z t) (hf : f ∈ germs z) (i : ℕ) :
    ‖coeff i (expansion z t (-f))‖ = ‖coeff i (expansion z t f)‖ := by
  simpa using congrArg norm (ht.coeff_constant_mul (-1) hf i)

theorem norm_coeff_add_le (ht : IsParameter z t) (hf : f ∈ germs z) (hg : g ∈ germs z) (i : ℕ) :
    ‖coeff i (expansion z t (f + g))‖ ≤ max ‖coeff i (expansion z t f)‖ ‖coeff i (expansion z t g)‖ := by
  rw [ht.expansion_add hf hg, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

def powerBounded (ht : IsParameter z t) : Subring X.Ω where
  carrier := {f | f ∈ germs z ∧ ∀ i, ‖coeff i (expansion z t f)‖ ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp [ht.expansion_zero]⟩
  one_mem' := ⟨one_mem _, by simpa using ht.norm_coeff_constant_le 1⟩
  add_mem' hf hg :=
    ⟨add_mem hf.1 hg.1, fun i => (ht.norm_coeff_add_le hf.1 hg.1 i).trans (max_le (hf.2 i) (hg.2 i))⟩
  mul_mem' hf hg :=
    ⟨mul_mem hf.1 hg.1, by simpa [ht.expansion_mul hf.1 hg.1] using norm_coeff_mul_le_mul hf.2 hg.2⟩
  neg_mem' hf := ⟨neg_mem hf.1, fun i => (ht.norm_coeff_neg hf.1 i).trans_le (hf.2 i)⟩

def bounded (ht : IsParameter z t) : Subring X.Ω where
  carrier := {f | f ∈ germs z ∧ ∃ M : ℝ, ∀ i, ‖coeff i (expansion z t f)‖ ≤ M}
  zero_mem' := ⟨zero_mem _, 1, ht.powerBounded.zero_mem.2⟩
  one_mem' := ⟨one_mem _, 1, ht.powerBounded.one_mem.2⟩
  add_mem' := fun ⟨hf, _, hM⟩ ⟨hg, _, hN⟩ =>
    ⟨add_mem hf hg, _, fun i => (ht.norm_coeff_add_le hf hg i).trans (max_le_max (hM i) (hN i))⟩
  mul_mem' := fun ⟨hf, M, hM⟩ ⟨hg, N, hN⟩ =>
    ⟨mul_mem hf hg, M * N, ht.expansion_mul hf hg ▸ norm_coeff_mul_le_mul hM hN⟩
  neg_mem' := fun ⟨hf, M, hM⟩ => ⟨neg_mem hf, M, fun i => (ht.norm_coeff_neg hf i).trans_le (hM i)⟩

theorem mem_bounded (ht : IsParameter z t) :
    f ∈ ht.bounded ↔ f ∈ germs z ∧ ∃ M : ℝ, ∀ i, ‖coeff i (expansion z t f)‖ ≤ M := Iff.rfl

theorem constant_mem_bounded (ht : IsParameter z t) (a : X.constants) : (a : X.Ω) ∈ ht.bounded :=
  ⟨constant_mem_germs ht.isPlace a, _, ht.norm_coeff_constant_le a⟩

theorem self_mem_bounded (ht : IsParameter z t) : t ∈ ht.bounded :=
  ⟨ht.mem_germs, 1, fun i => by rw [ht.expansion_self, PowerSeries.coeff_X]; split_ifs <;> simp⟩

theorem exists_valuationSubring (ht : IsParameter z t) : ∃ v : ValuationSubring X.Ω,
    ∀ f ∈ ht.powerBounded, f ∈ v ∧ (f ∈ v.nonunits ↔ ∀ i, ‖coeff i (expansion z t f)‖ < 1) := by
  let I : Ideal ht.powerBounded :=
    { carrier := {f | ∀ i, ‖coeff i (expansion z t f)‖ < 1}
      zero_mem' := by simp [ht.expansion_zero]
      add_mem' := fun {f g} hf hg i => (ht.norm_coeff_add_le f.2.1 g.2.1 i).trans_lt (max_lt (hf i) (hg i))
      smul_mem' := fun f g hg n => by
        obtain ⟨i, j, -, h⟩ := exists_norm_coeff_mul_le (expansion z t f) (expansion z t g) n
        rw [← ht.expansion_mul f.2.1 g.2.1] at h
        exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (f.2.2 i))).trans_lt (hg j) }
  have hI (f : ht.powerBounded) : f ∈ I ↔ ∀ i, ‖coeff i (expansion z t f)‖ < 1 := Iff.rfl
  have : I.IsPrime := by
    refine ⟨I.ne_top_iff_one.2 fun h => by simpa [ht.expansion_one] using h 0, fun {f g} h => ?_⟩
    simp only [hI, Subring.coe_mul, ht.expansion_mul f.2.1 g.2.1] at h ⊢
    contrapose! h
    exact exists_one_le_norm_coeff_mul f.2.2 g.2.2 h.1 h.2
  obtain ⟨v, hv, hl⟩ := (LocalSubring.ofPrime _ I).exists_le_valuationSubring
  refine ⟨v, fun f hf => ?_⟩
  have hfv : f ∈ v := hv (LocalSubring.le_ofPrime _ I hf)
  refine ⟨hfv, (ValuationSubring.coe_mem_nonunits_iff (a := ⟨f, hfv⟩)).trans (.trans ?_
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalSubring.ofPrime _ I).toSubring I ⟨f, hf⟩))⟩
  exact (isUnit_map_iff (Subring.inclusion hv) ⟨f, LocalSubring.le_ofPrime _ I hf⟩).not

end IsParameter

structure IsGaussPoint (ht : IsParameter z t) (v : ValuationSubring X.Ω) : Prop where
  isPadic : X.IsPadic v
  isGreatest : ∀ f ∈ ht.bounded,
    IsGreatest (Set.range fun i => v.valuation (taylorCoeff z t f i)) (v.valuation f)

theorem IsParameter.exists_isGaussPoint (ht : IsParameter z t) : ∃ v, IsGaussPoint ht v := by
  obtain ⟨v, hv⟩ := ht.exists_valuationSubring
  have hc (a : X.constants) (ha : ‖toComplex X a‖ ≤ 1) :=
    hv a ⟨constant_mem_germs ht.isPlace a, fun i => (ht.norm_coeff_constant_le a i).trans ha⟩
  have hmem (a : X.constants) : (a : X.Ω) ∈ v ↔ ‖toComplex X a‖ ≤ 1 := by
    refine ⟨fun h => not_lt.1 fun ha => ?_, fun ha => (hc a ha).1⟩
    have h₁ : ‖toComplex X a⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ ha
    have h₂ : (a : X.Ω)⁻¹ ∈ v.nonunits :=
      (hc _ h₁.le).2.2 fun i => (ht.norm_coeff_constant_le _ i).trans_lt h₁
    obtain rfl : a = 0 := by simpa [ValuationSubring.inv_mem_nonunits_iff, h] using h₂
    norm_num at ha
  have hp : X.IsPadic v := fun a => (hmem (algebraMap X.k _ (algebraMap ℚ_[p] X.k a))).trans (by
    rw [toComplex_algebraMap, norm_algebraMap'])
  refine ⟨v, hp, fun f ⟨hf, M, hM⟩ => ?_⟩
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) f)
  obtain ⟨K, _, hK⟩ := exists_taylorCoeff_mem ht.isPlace t (.adjoin X.F {f})
  obtain ⟨i, hi⟩ := exists_norm_max K (hK f (IntermediateField.mem_adjoin_simple_self _ _)) (M := M)
    (by simpa only [coeff_expansion] using hM)
  suffices h : v.valuation (taylorCoeff z t f i) = v.valuation f from
    ⟨⟨i, h⟩, Set.forall_mem_range.2 fun j => ((valuation_le_iff_norm_le hp _ _).2 (hi j)).trans h.le⟩
  by_cases h₀ : taylorCoeff z t f i = 0
  · rw [h₀, (ht.expansion_eq_zero hf).1
      (PowerSeries.ext fun j => by simpa [h₀, coeff_expansion] using hi j)]
    rfl
  have e := ht.coeff_constant_mul (taylorCoeff z t f i)⁻¹ hf
  obtain ⟨h₁, h₂⟩ := hv _ ⟨mul_mem (constant_mem_germs ht.isPlace (taylorCoeff z t f i)⁻¹) hf, fun j => by
    rw [e, coeff_expansion, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_le_one_of_le₀ (hi j) (norm_nonneg _)⟩
  have h₃ := ((v.valuation_le_one_iff _).2 h₁).eq_of_not_lt fun h => (h₂.1 h i).ne (by
    rw [e, coeff_expansion, ← map_mul, inv_mul_cancel₀ h₀, map_one, norm_one])
  simpa [inv_mul_eq_one₀, h₀] using h₃

namespace IsGaussPoint
variable {ht : IsParameter z t} (hv : IsGaussPoint ht v)
include hv

theorem mem_iff (hf : f ∈ ht.bounded) : f ∈ v ↔ ∀ i, ‖coeff i (expansion z t f)‖ ≤ 1 := by
  simp only [coeff_expansion, ← mem_iff_norm_le hv.isPadic, ← v.valuation_le_one_iff]
  exact (isLUB_le_iff (hv.isGreatest f hf).isLUB).trans Set.forall_mem_range

theorem mem_nonunits_iff (hf : f ∈ ht.bounded) :
    f ∈ v.nonunits ↔ ∀ i, ‖coeff i (expansion z t f)‖ < 1 := by
  simp only [coeff_expansion, ← mem_nonunits_iff_norm_lt hv.isPadic, v.mem_nonunits_iff]
  exact (hv.isGreatest f hf).lt_iff.trans Set.forall_mem_range

theorem isTypeTwo : X.IsTypeTwo v := by
  refine ⟨hv.isPadic, t, fun P hP => ?_⟩
  have hg (P : Polynomial ℤ) : P.aeval t ∈ ht.bounded ∧
      expansion z t (P.aeval t) = (P.map (Int.castRingHom ℂ_[p]) : Polynomial ℂ_[p]) := by
    induction P using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.map_C, Polynomial.coe_C]
      simpa using ht.expansion_constant a
    | add P Q hP hQ =>
      rw [map_add, ht.expansion_add hP.1.1 hQ.1.1, hP.2, hQ.2]
      exact ⟨add_mem hP.1 hQ.1, by simp⟩
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ht.expansion_mul h.1.1 ht.mem_germs, h.2]
      exact ⟨mul_mem h.1 ht.self_mem_bounded, by simp [ht.expansion_self]⟩
  obtain ⟨hb, e⟩ := hg P
  refine ((v.valuation_le_one_iff _).2 ((hv.mem_iff hb).2 fun i => ?_)).eq_of_not_lt fun h => ?_
  · simpa [e] using IsUltrametricDist.norm_intCast_le_one ℂ_[p] _
  · simpa [e, hP.leadingCoeff] using (hv.mem_nonunits_iff hb).1 h P.natDegree

theorem valuation_derivation_le (hf : f ∈ Subfield.closure (ht.bounded : Set X.Ω)) :
    v.valuation (derivation t f) ≤ v.valuation f := by
  have key {f : X.Ω} (hf : f ∈ ht.bounded) : v.valuation (derivation t f) ≤ v.valuation f := by
    have h := norm_coeff_derivative_le_succ (expansion z t f)
    rw [← expansion_derivation] at h
    obtain ⟨M, hM⟩ := hf.2
    obtain ⟨i, hi⟩ := (hv.isGreatest _ ⟨ht.derivation_mem_germs hf.1, M, fun i => (h i).trans (hM _)⟩).1
    refine hi.ge.trans (le_trans ?_ ((hv.isGreatest f hf).2 ⟨i + 1, rfl⟩))
    exact (valuation_le_iff_norm_le hv.isPadic _ _).2 (by simpa only [coeff_expansion] using h i)
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  rcases eq_or_ne b 0 with rfl | h₀
  · simp
  rw [Derivation.leibniz_div, show a / b = b⁻¹ ^ 2 * (b * a) by field_simp]
  simp only [smul_eq_mul, map_mul]
  refine mul_le_mul' le_rfl (v.valuation.map_sub_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_mul' le_rfl (key ha)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (key hb) le_rfl

end IsGaussPoint

end MainClauses.AnabelianReciprocity.PadicSection.Forms
