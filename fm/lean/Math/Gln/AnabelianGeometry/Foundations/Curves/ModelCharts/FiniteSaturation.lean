import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.PolynomialExistence
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
section PXJ
variable {κ : Type} [Field κ] (K : Subfield κ)
theorem finite_conjugate_saturation (hint : ∀ x : κ, IsIntegral K x) (B : Set κ) (hB : B.Finite) :
    {x : κ | ∃ c ∈ B, ∀ q : K[X], q.Monic → aeval c q = 0 → aeval x q = 0}.Finite := by
  refine (hB.biUnion fun c _ => (Polynomial.finite_setOfPred_isRoot
    ((minpoly.monic (hint c)).map (algebraMap K κ)).ne_zero)).subset ?_
  rintro x ⟨c, hc, hx⟩
  refine Set.mem_biUnion hc ?_
  have := hx (minpoly K c) (minpoly.monic (hint c)) (minpoly.aeval K c)
  simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using this
theorem aeval_minpoly_ne_zero_of_not_mem_saturation (hint : ∀ x : κ, IsIntegral K x) (B : Set κ) (a : κ)
    (ha : a ∉ {x : κ | ∃ c ∈ B, ∀ q : K[X], q.Monic → aeval c q = 0 → aeval x q = 0}) :
    ∀ c ∈ B, aeval c (minpoly K a) ≠ 0 := by
  intro c hc h0
  refine ha ⟨c, hc, fun q _ hq => ?_⟩
  have e : minpoly K a = minpoly K c :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint a)) h0 (minpoly.monic (hint a))
  obtain ⟨s, rfl⟩ := minpoly.dvd K c hq
  rw [map_mul, ← e, minpoly.aeval, zero_mul]
theorem exists_monic_vanishing_on_nonvanishing_on [Infinite κ] (hint : ∀ x : κ, IsIntegral K x) (A B : Set κ) (hA : A.Finite) (hB : B.Finite)
    (hd : Disjoint A {x : κ | ∃ c ∈ B, ∀ q : K[X], q.Monic → aeval c q = 0 → aeval x q = 0}) :
    ∃ q : K[X], q.Monic ∧ 0 < q.natDegree ∧ (∀ a ∈ A, aeval a q = 0) ∧ ∀ c ∈ B, aeval c q ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := (finite_conjugate_saturation K hint B hB).infinite_compl.nonempty
  refine ⟨minpoly K a₀ * ∏ a ∈ hA.toFinset, minpoly K a, ?_, ?_, ?_, ?_⟩
  · exact (minpoly.monic (hint a₀)).mul (monic_prod_of_monic _ _ fun a _ => minpoly.monic (hint a))
  · rw [(minpoly.monic (hint a₀)).natDegree_mul (monic_prod_of_monic _ _ fun a _ => minpoly.monic (hint a))]
    exact Nat.lt_add_right _ (minpoly.natDegree_pos (hint a₀))
  · intro a ha
    rw [map_mul, map_prod, Finset.prod_eq_zero (hA.mem_toFinset.2 ha) (minpoly.aeval K a), mul_zero]
  · intro c hc
    rw [map_mul, map_prod]
    refine mul_ne_zero (aeval_minpoly_ne_zero_of_not_mem_saturation K hint B a₀ ha₀ c hc) (Finset.prod_ne_zero_iff.2 fun a ha => ?_)
    exact aeval_minpoly_ne_zero_of_not_mem_saturation K hint B a (Set.disjoint_left.1 hd (hA.mem_toFinset.1 ha)) c hc
end PXJ
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem monicKillingOffResidueConjugates_holds : MonicKillingOffResidueConjugates := by
  intro l _ Ω κ _ _ b k A B hbar _ hA hB
  have hac : IsAlgClosed κ := b.ok.1.2.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hinf : Infinite κ := inferInstance
  let Ok : Subring b.O := k.1.toSubfield.toSubring.comap (b.j.comp (algebraMap b.O Ω))
  let f : Ok →+* κ := b.r.comp Ok.subtype
  let K : Subfield κ := { (Ok.map b.r) with
    inv_mem' := by
      rintro x ⟨c, hc, rfl⟩
      by_cases h0 : b.r c = 0
      · rw [h0, inv_zero]; exact (Ok.map b.r).zero_mem
      · obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r c (isUnit_iff_ne_zero.2 h0)
        have hc' : b.j (algebraMap b.O Ω c) ∈ k.1 := hc
        refine ⟨((u⁻¹ : b.Oˣ) : b.O), ?_, ?_⟩
        · show b.j (algebraMap b.O Ω ((u⁻¹ : b.Oˣ) : b.O)) ∈ k.1
          rw [map_units_inv, hu, map_inv₀]
          exact k.1.inv_mem hc'
        · show b.r ((u⁻¹ : b.Oˣ) : b.O) = (b.r c)⁻¹
          rw [map_units_inv, hu] }
  have hint : ∀ x : κ, IsIntegral K x := fun x => (hbar x).tower_top
  have key1 : ∀ q : K[X], q.Monic → ∃ p : Polynomial b.O, p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ n, b.j (p.coeff n : Ω) ∈ k.1) ∧ ∀ x, (p.map b.r).eval x = aeval x q := by
    intro q hq
    have hl : q.map K.subtype ∈ Polynomial.lifts f := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨c, hc, hcx⟩ := (q.coeff n).2
      exact ⟨⟨c, hc⟩, hcx⟩
    obtain ⟨qO, hqO, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hq.map _)
    refine ⟨qO.map Ok.subtype, hmon.map _, ?_, fun n => ?_, fun x => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hdeg,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
    · rw [Polynomial.coeff_map]
      exact (qO.coeff n).2
    · rw [Polynomial.map_map, show b.r.comp Ok.subtype = f from rfl, hqO, Polynomial.eval_map, Polynomial.aeval_def]
      rfl
  have key2 : ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) →
      ∃ q : K[X], q.Monic ∧ ∀ x, (p.map b.r).eval x = aeval x q := by
    intro p hp hco
    have hl : p ∈ Polynomial.lifts Ok.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨p.coeff n, hco n⟩, rfl⟩
    obtain ⟨pO, hpO, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
    have hl2 : pO.map f ∈ Polynomial.lifts K.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨f (pO.coeff n), ⟨(pO.coeff n : b.O), (pO.coeff n).2, rfl⟩⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl2 (hmon.map f)
    refine ⟨q, hqm, fun x => ?_⟩
    rw [← hpO, Polynomial.map_map, show b.r.comp Ok.subtype = f from rfl, ← hq, Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  have hsat : {x : κ | ∃ c ∈ B, ∀ p : Polynomial b.O, p.Monic → (∀ n, b.j (p.coeff n : Ω) ∈ k.1) → (p.map b.r).eval c = 0 → (p.map b.r).eval x = 0} =
      {x : κ | ∃ c ∈ B, ∀ q : K[X], q.Monic → aeval c q = 0 → aeval x q = 0} := by
    ext x
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, fun q hq hqc => ?_⟩
      obtain ⟨p, hpm, -, hpc, hpe⟩ := key1 q hq
      rw [← hpe c] at hqc
      rw [← hpe x]
      exact h p hpm hpc hqc
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, fun p hp hpc hpc0 => ?_⟩
      obtain ⟨q, hqm, hqe⟩ := key2 p hp hpc
      rw [hqe c] at hpc0
      rw [hqe x]
      exact h q hqm hpc0
  rw [hsat]
  refine ⟨finite_conjugate_saturation K hint B hB, fun hd => ?_⟩
  obtain ⟨q, hqm, hqd, hqA, hqB⟩ := exists_monic_vanishing_on_nonvanishing_on K hint A B hA hB hd
  obtain ⟨p, hpm, hpd, hpc, hpe⟩ := key1 q hqm
  refine ⟨p, hpm, hpd ▸ hqd, hpc, fun x hx => ?_, fun c hc => ?_⟩
  · rw [hpe x]; exact hqA x hx
  · rw [hpe c]; exact hqB c hc
theorem px_of_chartsReadGeneratorsInto (hSR : SR) (h5 : M5) (h0 : M0) (h2 : M2) (h8 : M8) (h3 : U3) (h6 : M6) (hR : ChartsReadGeneratorsInto) : GoodChartStatement :=
  px_of_specialFibreParamValues hSR h5 h0 h8 h3 h6 (specialFibreParamValues_holds h2) finitePlacesWithGivenValues_holds monicKillingOffResidueConjugates_holds hR
end PadicSections.G.LocalCurveModels
