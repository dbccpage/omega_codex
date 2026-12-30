import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfForms.WellDefined
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.SpanningFamily

noncomputable section

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open B V K Polynomial

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_valuation_smul_le (G : GoodRed E O F Fb) {d : E} (hd : d ∈ O) (z : F) :
    G.A.valuation (d • z) ≤ G.A.valuation z := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_left' ((RFwdBase_mem_iff G _).1 ((G.int_iff d).2 hd))

theorem goodRed_valuation_mul_le (G : GoodRed E O F Fb) {f : F} (hf : f ∈ G.A) (g : F) :
    G.A.valuation (f * g) ≤ G.A.valuation g := by
  rw [map_mul]
  exact mul_le_of_le_one_left' ((RFwdBase_mem_iff G _).1 hf)

theorem valuation_derivation_sum_smul_le (G : GoodRed E O F Fb) (D : Derivation E F F) {ι : Type*} (s : Finset ι)
    (d : ι → E) (hd : ∀ i ∈ s, d i ∈ O) (z : ι → F) {M : G.A.ValueGroup}
    (hz : ∀ i ∈ s, G.A.valuation (D (z i)) ≤ M) :
    G.A.valuation (D (∑ i ∈ s, d i • z i)) ≤ M := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [D.map_smul]
  exact (goodRed_valuation_smul_le G (hd i hi) _).trans (hz i hi)

theorem RFwdBdd_powMulG (G : GoodRed E O F Fb) (D : Derivation E F F) {x w : F} (hx : x ∈ G.A)
    (hw : w ∈ G.A) {M : G.A.ValueGroup} (hDx : G.A.valuation (D x) ≤ M)
    (hDw : G.A.valuation (D w) ≤ M) (a : ℕ) : G.A.valuation (D (x ^ a * w)) ≤ M := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Valuation.map_add_le _ ((goodRed_valuation_mul_le G (pow_mem hx a) _).trans hDw) ?_
  refine (goodRed_valuation_mul_le G hw _).trans ?_
  refine (goodRed_valuation_mul_le G (natCast_mem G.A a) _).trans ?_
  exact (goodRed_valuation_mul_le G (pow_mem hx _) _).trans hDx

theorem RFwdBdd_gaussG (G : GoodRed E O F Fb) {x : F} (hx : x ∈ G.A)
    (hxt : Transcendental (IsLocalRing.ResidueField O) (G.red x)) (q : E[X]) (hq : aeval x q ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ ∃ d : ℕ → E, (∀ i ∈ Finset.range (q.natDegree + 1), d i ∈ O) ∧
      aeval x q = algebraMap E F c * ∑ i ∈ Finset.range (q.natDegree + 1), d i • x ^ i ∧
      G.A.valuation (∑ i ∈ Finset.range (q.natDegree + 1), d i • x ^ i) = 1 := by
  classical
  obtain ⟨i0, hi0, hz, hO⟩ := exists_coeff_of_largest_valuation O (Finset.range (q.natDegree + 1)) ⟨0, by simp⟩ q.coeff
  have hc : q.coeff i0 ≠ 0 := by
    intro h0
    apply hq
    rw [aeval_eq_sum_range]
    exact Finset.sum_eq_zero fun i hi => by rw [hz h0 i hi, zero_smul]
  have hpow : ∀ a : ℕ, G.red (x ^ a) = G.red x ^ a := by
    intro a
    induction a with
    | zero =>
      rw [pow_zero, pow_zero, Defs_red_mem G (one_mem _)]
      exact map_one G.res
    | succ a ih =>
      rw [pow_succ, pow_succ, reduction_mul_of_mem G (pow_mem hx _) hx, ih]
  have hgood : RDimCut_Good G (fun i : ℕ => x ^ i) := by
    refine ⟨fun i => pow_mem hx i, ?_⟩
    simp only [hpow]
    exact linearIndependent_pow_of_transcendental₈ hxt
  obtain ⟨hA, hr⟩ := RDimB_key G hgood (Finset.range (q.natDegree + 1))
    (fun i => q.coeff i * (q.coeff i0)⁻¹) hO hi0 (mul_inv_cancel₀ hc)
  refine ⟨q.coeff i0, hc, fun i => q.coeff i * (q.coeff i0)⁻¹, hO, ?_, RFwdBase_val_one G hA hr⟩
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, smul_smul, mul_left_comm, mul_inv_cancel₀ hc, mul_one]

theorem valuation_derivation_le_of_mem_span (G : GoodRed E O F Fb) (D : Derivation E F F) {x : F} (hx : x ∈ G.A)
    {n : ℕ} (y : Fin n → F) (hy : ∀ j, y j ∈ G.A)
    (hgood : RDimCut_Good G (fun p : ℕ × Fin n => x ^ p.1 * y p.2)) {M : G.A.ValueGroup}
    (hDx : G.A.valuation (D x) ≤ M) (hDy : ∀ j, G.A.valuation (D (y j)) ≤ M) {m : F}
    (hm : m ∈ Submodule.span E (Set.range fun p : ℕ × Fin n => x ^ p.1 * y p.2))
    (hmA : m ∈ G.A) : G.A.valuation (D m) ≤ M := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
  rw [Finsupp.sum] at hmA ⊢
  exact valuation_derivation_sum_smul_le G D c.support c (goodFamily_coeff_mem_of_sum_mem G hgood c.support c hmA) _
    fun p _ => RFwdBdd_powMulG G D hx (hy p.2) hDx (hDy p.2) p.1

theorem exists_boundedDerivation_holds : RFwdCut_BddDerG := by
  intro E _ O F _ _ Fb _ _ hE G hN
  classical
  obtain ⟨x, hxA, hxt, hpos, heq⟩ := hN
  set Ex := IntermediateField.adjoin E ({x} : Set F) with hEx
  set Kb := IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb) with hKb
  set n := Module.finrank Ex F with hn
  have : FiniteDimensional Ex F := Module.finite_of_finrank_pos hpos
  have : FiniteDimensional Kb Fb := Module.finite_of_finrank_pos (by rw [← heq]; exact hpos)
  let yb : Module.Basis (Fin n) Kb Fb := Module.finBasisOfFinrankEq Kb Fb heq.symm
  choose yA hyA using fun j => G.res_surj (yb j)
  let y : Fin n → F := fun j => (yA j : F)
  have hyred : ∀ j, G.red (y j) = yb j := fun j => by
    rw [Defs_red_mem G (yA j).2]; exact hyA j
  have hpow : ∀ a : ℕ, G.red (x ^ a) = G.red x ^ a := by
    intro a
    induction a with
    | zero =>
      rw [pow_zero, pow_zero, Defs_red_mem G (one_mem _)]
      exact map_one G.res
    | succ a ih =>
      rw [pow_succ, pow_succ, reduction_mul_of_mem G (pow_mem hxA _) hxA, ih]
  let b : ℕ × Fin n → F := fun p => x ^ p.1 * y p.2
  have hbA : ∀ p, b p ∈ G.A := fun p => mul_mem (pow_mem hxA _) (yA p.2).2
  have hbred : ∀ p, G.red (b p) = G.red x ^ p.1 * yb p.2 := by
    intro p
    rw [reduction_mul_of_mem G (pow_mem hxA _) (yA p.2).2, hyred, hpow]
  have hgood : RDimCut_Good G b := by
    refine ⟨hbA, ?_⟩
    have h0 := linearIndependent_pow_of_transcendental₈ hxt
    have h1 : LinearIndependent (IsLocalRing.ResidueField O)
        (fun a : ℕ => (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ a) := by
      refine LinearIndependent.of_comp Kb.val.toLinearMap ?_
      have e : ⇑Kb.val.toLinearMap ∘
          (fun a : ℕ => (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ a) =
          fun a : ℕ => G.red x ^ a := by
        ext a
        simp
      rw [e]
      exact h0
    have h2 := linearIndependent_smul h1 yb.linearIndependent
    have e2 : (fun p : ℕ × Fin n =>
        (IntermediateField.AdjoinSimple.gen _ (G.red x) : Kb) ^ p.1 • yb p.2) =
        fun p => G.red (b p) := by
      ext p
      rw [hbred, Algebra.smul_def, IntermediateField.algebraMap_apply]
      simp
    rw [← e2]
    exact h2
  have hind : LinearIndependent E b := goodFamily_linearIndependent G hgood
  have hyind := linearIndependent_adjoin_of_pow_mul₃ x y hind
  have hspan : Submodule.span Ex (Set.range y) = ⊤ :=
    hyind.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans rfl)
  have hden : ∀ f : F, ∃ q : E[X], aeval x q ≠ 0 ∧
      aeval x q * f ∈ Submodule.span E (Set.range b) := by
    intro f
    have hf : f ∈ Submodule.span Ex (Set.range y) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ex).1 hf
    obtain ⟨q, hq, hP⟩ := exists_common_denominator_aeval₂ x (P := fun f => ∃ p : E[X], aeval x p = f)
      (fun q f ⟨p, hp⟩ => ⟨q * p, by rw [map_mul, hp]⟩) Finset.univ (fun j => (c j : F))
      (fun j _ => by
        obtain ⟨q, hq, p, hp⟩ := exists_aeval_mul_eq_aeval_of_mem_adjoin x (c j).2
        exact ⟨q, hq, p, hp⟩)
    refine ⟨q, hq, ?_⟩
    rw [← hc, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨p, hp⟩ := hP j (Finset.mem_univ j)
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← mul_assoc, ← hp]
    have := aeval_mul_mem_span_pow_mul x y p (Submodule.subset_span ⟨(0, j), rfl⟩)
    simpa using this
  have h1 : Module.finrank F (Ω[F⁄E]) = 1 := finrank_kaehler_funField_eq_one_univ E F G.fun_F
  have : Module.Finite F (Ω[F⁄E]) := Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  let Bs := Module.finBasisOfFinrankEq F (Ω[F⁄E]) h1
  let D : Derivation E F F := KaehlerDifferential.linearMapEquivDerivation E F (Bs.coord 0)
  have hD0 : D ≠ 0 := by
    intro h
    have h2 : Bs.coord 0 = 0 :=
      (KaehlerDifferential.linearMapEquivDerivation E F).map_eq_zero_iff.1 h
    have h3 := congrArg (fun φ => φ (Bs 0)) h2
    simp at h3
  let T : Finset F := insert x (Finset.univ.image y)
  obtain ⟨w0, hw0, hmax⟩ := T.exists_max_image (fun z => G.A.valuation (D z))
    ⟨x, Finset.mem_insert_self _ _⟩
  have hw0A : w0 ∈ G.A := by
    rcases Finset.mem_insert.1 hw0 with rfl | h
    · exact hxA
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (yA j).2
  have hDx : G.A.valuation (D x) ≤ G.A.valuation (D w0) := hmax x (Finset.mem_insert_self _ _)
  have hDy : ∀ j, G.A.valuation (D (y j)) ≤ G.A.valuation (D w0) := fun j =>
    hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hbound : ∀ f ∈ G.A, G.A.valuation (D f) ≤ G.A.valuation (D w0) := by
    intro f hf
    obtain ⟨q, hq, hqf⟩ := hden f
    obtain ⟨c, hc, d, hd, hqu, hu1⟩ := RFwdBdd_gaussG G hxA hxt q hq
    set u := ∑ i ∈ Finset.range (q.natDegree + 1), d i • x ^ i with hudef
    have huA : u ∈ G.A := (RFwdBase_mem_iff G u).2 hu1.le
    have hcF : algebraMap E F c ≠ 0 := (_root_.map_ne_zero _).2 hc
    have hm : u * f ∈ Submodule.span E (Set.range b) := by
      have e : u * f = c⁻¹ • (aeval x q * f) := by
        rw [hqu, Algebra.smul_def, map_inv₀, ← mul_assoc, inv_mul_cancel_left₀ hcF]
      rw [e]
      exact Submodule.smul_mem _ _ hqf
    have hDm := valuation_derivation_le_of_mem_span G D hxA y (fun j => (yA j).2) hgood hDx hDy hm (mul_mem huA hf)
    have hDu : G.A.valuation (D u) ≤ G.A.valuation (D w0) :=
      valuation_derivation_sum_smul_le G D _ d hd _ fun i _ => by
        simpa using RFwdBdd_powMulG G D hxA (one_mem _) hDx (by simp) i
    have key : u * D f = D (u * f) - f * D u := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have h3 : G.A.valuation (u * D f) ≤ G.A.valuation (D w0) := by
      rw [key]
      exact Valuation.map_sub_le _ hDm ((goodRed_valuation_mul_le G hf _).trans hDu)
    rwa [map_mul, hu1, one_mul] at h3
  have hM0 : D w0 ≠ 0 := by
    intro h0
    apply hD0
    have hA0 : ∀ f ∈ G.A, D f = 0 := fun f hf => by
      have h4 := hbound f hf
      rw [h0, map_zero] at h4
      exact (Valuation.zero_iff _).1 (le_antisymm h4 zero_le')
    ext f
    rw [Derivation.zero_apply]
    by_cases hf : f ∈ G.A
    · exact hA0 f hf
    · have hi : f⁻¹ ∈ G.A := (G.A.mem_or_inv_mem f).resolve_left hf
      have hf0 : f ≠ 0 := fun h => hf (h ▸ G.A.zero_mem)
      have h2 := D.leibniz f f⁻¹
      rw [mul_inv_cancel₀ hf0, D.map_one_eq_zero, hA0 _ hi, smul_zero, zero_add,
        smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (inv_ne_zero hf0)
  obtain ⟨c, hcv⟩ := G.val_surj (D w0)
  have hv0 : G.A.valuation (D w0) ≠ 0 := (Valuation.ne_zero_iff _).2 hM0
  refine ⟨(algebraMap E F c)⁻¹ • D, fun a ha => ?_, w0, hw0A, ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, RFwdBase_mem_iff, map_mul, map_inv₀, ← hcv,
      mul_comm]
    exact mul_inv_le_one_of_le₀ (hbound a ha) zero_le'
  · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, ← hcv]
    exact inv_mul_cancel₀ hv0

end Z
end G
end PadicSections
