import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ResidueConstants
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) {t : F} (U : ValuationSubring F) (hU : LiesOverGaussPoint₂ b t U)

include hU in
theorem parameter_mem_prolongation : t ∈ U := by
  have h := hU.2 0 b.O.zero_mem
  rw [map_zero, sub_zero] at h
  exact (U.valuation_le_one_iff _).1 h.le

variable [Algebra κ (IsLocalRing.ResidueField U)]
  (halg : ∀ (c : b.O) h, algebraMap κ (IsLocalRing.ResidueField U) (b.r c) = IsLocalRing.residue U ⟨algebraMap Ω F c, h⟩)

include halg in
theorem residue_mem_range_of_isAlgebraic (a : IsLocalRing.ResidueField U) (ha : IsAlgebraic κ a) :
    a ∈ Set.range (algebraMap κ (IsLocalRing.ResidueField U)) := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hd := IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible ha.isIntegral)
  exact (minpoly.natDegree_eq_one_iff).1 (natDegree_eq_of_degree_eq_some hd)

include halg in
theorem transcendental_residue_parameter : Transcendental κ (IsLocalRing.residue U ⟨t, parameter_mem_prolongation b U hU⟩) := by
  intro ha
  obtain ⟨k0, hk0⟩ := residue_mem_range_of_isAlgebraic b U halg _ ha
  obtain ⟨c, rfl⟩ := b.ok.2.1 k0
  rw [halg c (algebraMap_integer_mem_prolongation b U hU c)] at hk0
  have h0 : IsLocalRing.residue U (⟨t, parameter_mem_prolongation b U hU⟩ - ⟨algebraMap Ω F c, algebraMap_integer_mem_prolongation b U hU c⟩) = 0 := by
    rw [map_sub, hk0, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, U.valuation_lt_one_iff] at h0
  have h1 := hU.2 c c.2
  change U.valuation (t - algebraMap Ω F c) < 1 at h0
  rw [h1] at h0; exact lt_irrefl _ h0

include halg in
theorem card_le_finrank_of_residue_linearIndependent [FiniteDimensional Ω⟮t⟯ F] {ι : Type} [Fintype ι] (a : ι → IsLocalRing.ResidueField U)
    (ha : LinearIndependent (IntermediateField.adjoin κ {IsLocalRing.residue U ⟨t, parameter_mem_prolongation b U hU⟩}) a) :
    Fintype.card ι ≤ Module.finrank Ω⟮t⟯ F := by
  set tb := IsLocalRing.residue U ⟨t, parameter_mem_prolongation b U hU⟩ with htb
  have htr : Transcendental κ tb := transcendental_residue_parameter b U hU halg
  choose a' ha' using fun i => IsLocalRing.residue_surjective (a i)
  suffices hli : LinearIndependent Ω⟮t⟯ (fun i => ((a' i : U) : F)) from hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra hne
  have hrep : ∀ i, ∃ r s : Polynomial Ω, aeval t s ≠ 0 ∧ ((g i : Ω⟮t⟯) : F) * aeval t s = aeval t r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := Ω) _).1 (g i).2
    by_cases h0 : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, h0, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, h0, by rw [hrs, div_mul_cancel₀ _ h0]⟩
  choose r s hs hrs using hrep
  have hPe : ∀ i, aeval t (r i * ∏ j ∈ Finset.univ.erase i, s j) = ((g i : Ω⟮t⟯) : F) * ∏ j, aeval t (s j) := by
    intro i
    rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => aeval t (s j)) (Finset.mem_univ i),
      ← mul_assoc, hrs i]
  have hD : ∏ j, aeval t (s j) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hs j)
  set P : ι → Polynomial Ω := fun i => r i * ∏ j ∈ Finset.univ.erase i, s j with hPdef
  have hsum : ∑ i, aeval t (P i) * ((a' i : U) : F) = 0 := by
    have h1 : ∑ i, ((g i : Ω⟮t⟯) : F) * ((a' i : U) : F) = 0 := by simpa [Algebra.smul_def] using hg
    simp only [hPdef, hPe]
    simp_rw [mul_comm ((g _ : Ω⟮t⟯) : F), mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  have hP0 : aeval t (P i0) ≠ 0 := by
    simp only [hPdef]; rw [hPe]; exact mul_ne_zero (fun h => hne (by exact_mod_cast h)) hD
  have hPi0ne : P i0 ≠ 0 := fun h => hP0 (by rw [h, map_zero])
  set N := (Finset.univ.sup fun i => (P i).natDegree) + 1 with hN
  have hSne : ((Finset.univ : Finset ι) ×ˢ Finset.range N).Nonempty := ⟨(i0, 0), by simp [hN]⟩
  obtain ⟨⟨i1, n1⟩, -, hmax⟩ := Finset.exists_max_image _ (fun p : ι × ℕ => ‖b.j ((P p.1).coeff p.2)‖) hSne
  have hcoef : ∀ i n, ‖b.j ((P i).coeff n)‖ ≤ ‖b.j ((P i1).coeff n1)‖ := by
    intro i n
    by_cases hn : n < N
    · exact hmax (i, n) (by simp [hn])
    · have hle := Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hN] at hn; omega), map_zero, norm_zero]
      exact norm_nonneg _
  have hc1ne : (P i1).coeff n1 ≠ 0 := by
    intro h0
    apply hPi0ne; ext n
    have := hcoef i0 n
    rw [h0, map_zero, norm_zero] at this
    simpa using norm_le_zero_iff.1 this
  set c1 := (P i1).coeff n1 with hc1
  have hl : ∀ i, C c1⁻¹ * P i ∈ lifts b.O.subtype := by
    intro i; rw [lifts_iff_coeff_lifts]; intro n
    refine ⟨⟨c1⁻¹ * (P i).coeff n, (b.ok.2.2.1 _).2 ?_⟩, by simp [coeff_C_mul]⟩
    have hpos : 0 < ‖b.j c1‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hc1ne)
    rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hpos, mul_one]; exact hcoef i n
  choose Q hQ using fun i => (mem_lifts _).1 (hl i)
  have hQ1 : (Q i1).map b.r ≠ 0 := by
    intro h0
    have h1 : (((Q i1).coeff n1 : b.O) : Ω) = 1 := by
      have := congrArg (fun p => p.coeff n1) (hQ i1)
      simp only [coeff_map, coeff_C_mul] at this
      rw [← hc1, inv_mul_cancel₀ hc1ne] at this; exact this
    have h2 : b.r ((Q i1).coeff n1) = 1 := by rw [show (Q i1).coeff n1 = 1 from Subtype.ext h1, map_one]
    have := congrArg (fun p => p.coeff n1) h0
    simp only [coeff_map, h2, coeff_zero] at this; exact one_ne_zero this
  let ι0 : b.O →+* U := ((algebraMap Ω F).comp b.O.subtype).codRestrict U (algebraMap_integer_mem_prolongation b U hU)
  have hcomp : U.subtype.comp ι0 = (algebraMap Ω F).comp b.O.subtype := RingHom.ext fun c => rfl
  have hψ : ∀ q : b.O[X], ((q.eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩ : U) : F) = aeval t (q.map b.O.subtype) := by
    intro q
    have := Polynomial.hom_eval₂ q ι0 U.subtype ⟨t, parameter_mem_prolongation b U hU⟩
    rw [hcomp] at this
    rw [aeval_def, eval₂_map]; exact this
  have hsumU : ∑ i, (Q i).eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩ * a' i = 0 := by
    apply Subtype.ext
    have : ∑ i, (((Q i).eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩ : U) : F) * ((a' i : U) : F) = 0 := by
      simp_rw [hψ, hQ, map_mul, aeval_C, mul_assoc]
      rw [← Finset.mul_sum, hsum, mul_zero]
    simpa using this
  have hf : (IsLocalRing.residue U).comp ι0 = (algebraMap κ _).comp b.r :=
    RingHom.ext fun c => (halg c (algebraMap_integer_mem_prolongation b U hU c)).symm
  have hrψ : ∀ q : b.O[X], IsLocalRing.residue U (q.eval₂ ι0 ⟨t, parameter_mem_prolongation b U hU⟩) = aeval tb (q.map b.r) := by
    intro q
    rw [Polynomial.hom_eval₂, hf, ← eval₂_map, ← aeval_def]
  have hres := congrArg (IsLocalRing.residue U) hsumU
  rw [map_sum, map_zero] at hres
  simp only [map_mul, ha', hrψ] at hres
  let h : ι → IntermediateField.adjoin κ {tb} := fun i => aeval (AdjoinSimple.gen κ tb) ((Q i).map b.r)
  have hh : ∀ i, ((h i : IntermediateField.adjoin κ {tb}) : IsLocalRing.ResidueField U) = aeval tb ((Q i).map b.r) := by
    intro i
    show algebraMap (IntermediateField.adjoin κ {tb}) _ (aeval (AdjoinSimple.gen κ tb) ((Q i).map b.r)) = _
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hlin : ∑ i, h i • a i = 0 := by
    simp_rw [Algebra.smul_def]
    rw [← hres]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← hh i]; rfl
  have h0 := (Fintype.linearIndependent_iff.1 ha) h hlin i1
  have h00 : aeval tb ((Q i1).map b.r) = 0 := by rw [← hh, h0]; rfl
  exact htr ⟨_, hQ1, h00⟩
end
end PadicSections.G.LocalCurveModels
