import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GeneratingSectionsStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.CommonDenominator
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.MonomialGenerators

noncomputable section

open Classical Polynomial

namespace PadicSections.G.GradedCountCoefficients

open PadicSections.G.GradedPolynomialSubring PadicSections.G.PolynomialSubringIntegrality PadicSections.G.SubmodulePowerGrading PadicSections.G.MonomialIntegralGenerators

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem ps_coeff (E1 : IntermediateField F Ω) {r : ℕ} (y : Fin (r + 1) → Ω) (ye : Fin (r + 1) → E1)
    (hye : ∀ i, (ye i : Ω) = y i) (p : E1[X]) (hp : p ∈ PS E1 ye) (m : ℕ) :
    ((p.coeff m : E1) : Ω) ∈ SpanPower (F := F) y m := by
  have h1 : (1 : Submodule F Ω) ≤ SpanPower y 0 := by unfold SpanPower; rw [pow_zero]
  have hm : ∀ a b, SpanPower (F := F) y a * SpanPower y b ≤ SpanPower y (a + b) := by
    intro a b; unfold SpanPower; rw [pow_add]
  have hle : PS E1 ye ≤ CoefficientGradedSubalgebra E1 (SpanPower y) h1 hm := by
    unfold PS
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    intro k
    rw [coeff_C_mul_X]
    split_ifs with hk
    · subst hk; unfold SpanPower; rw [pow_one, hye]; exact Submodule.subset_span ⟨i, rfl⟩
    · simp
  exact hle hp m

theorem coeff_rep (E1 : IntermediateField F Ω) (S : Finset E1[X]) (f : E1[X] → E1[X]) (n : ℕ) (v : E1)
    (hv : C v * X ^ n = ∑ g ∈ S, f g * g) :
    v = ∑ g ∈ S, ∑ b ∈ Finset.range (S.sup natDegree + 1), (f g * X ^ b).coeff n * g.coeff b := by
  have h := congrArg (fun q : E1[X] => q.coeff n) hv
  simp only [coeff_C_mul_X_pow, if_true, finset_sum_coeff] at h
  rw [h]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  have hdeg : g.natDegree < S.sup natDegree + 1 := Nat.lt_succ_of_le (Finset.le_sup hg)
  have eg := g.as_sum_range' _ hdeg
  have e2 : (f g * g).coeff n =
      (f g * ∑ i ∈ Finset.range (S.sup natDegree + 1), monomial i (g.coeff i)).coeff n := by
    rw [← eg]
  rw [e2, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← C_mul_X_pow_eq_monomial]
  have : f g * (C (g.coeff b) * X ^ b) = C (g.coeff b) * (f g * X ^ b) := by ring
  rw [this, coeff_C_mul, mul_comm]

theorem gd_of_mem_extension {r : ℕ} (y : Fin (r + 1) → Ω) (hy0 : y 0 = 1) (E1 : IntermediateField F Ω)
    (hE0 : IntermediateField.adjoin F (Set.range y) ≤ E1)
    (bs : Module.Basis (Fin (Module.finrank (IntermediateField.adjoin F (Set.range y))
      (IntermediateField.extendScalars hE0))) (IntermediateField.adjoin F (Set.range y))
      (IntermediateField.extendScalars hE0)) (q : Ω) (hq : q ∈ E1) :
    Gd (F := F) y (fun j => ((bs j : IntermediateField.extendScalars hE0) : Ω)) q := by
  have hq' : q ∈ IntermediateField.extendScalars hE0 := (IntermediateField.mem_extendScalars hE0).2 hq
  have hsum := congrArg (fun z : IntermediateField.extendScalars hE0 => (z : Ω)) (bs.sum_repr ⟨q, hq'⟩)
  simp only [AddSubmonoidClass.coe_finsetSum] at hsum
  have e : q = ∑ j ∈ Finset.univ, ((bs.repr ⟨q, hq'⟩ j : IntermediateField.adjoin F (Set.range y)) : Ω) *
      ((bs j : IntermediateField.extendScalars hE0) : Ω) := by
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    first | rfl | simp [Algebra.smul_def] | simp
  rw [e]
  exact hasCommonDenominatorInSpan_sum y hy0 _ Finset.univ _ (fun j => (bs.repr ⟨q, hq'⟩ j).2)

theorem grCnt_of (hFN : PadicSections.G.Mv.FiniteTypeDomainPerfectFieldStatement) : PadicSections.G.SectionGeneratorsGradedCount.GrCnt := by
  intro F Ω _ _ _ _ r y t E1 V hy0 hyE hfin ht hVE h1 hmul hspan hint
  have hyE' : ∀ i, y i ∈ E1 := fun i => hyE (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)
  let ye : Fin (r + 1) → E1 := fun i => ⟨y i, hyE' i⟩
  have hye0 : ye 0 = 1 := Subtype.ext hy0
  obtain ⟨S, hS⟩ := gens_of E1 hFN ye hye0 hyE hfin t ht V (fun n v hv => hint n v hv)
  set E0 := IntermediateField.adjoin F (Set.range y) with hyp131
  have hrk : Module.finrank E0 (IntermediateField.extendScalars hyE) ≠ 0 := by
    rwa [← IntermediateField.relfinrank_eq_finrank_of_le hyE]
  haveI : FiniteDimensional E0 (IntermediateField.extendScalars hyE) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hrk)
  haveI : Module.Free E0 (IntermediateField.extendScalars hyE) := Module.Free.of_divisionRing _ _
  let bs := Module.finBasis E0 (IntermediateField.extendScalars hyE)
  let e : Fin (Module.finrank E0 (IntermediateField.extendScalars hyE)) → Ω :=
    fun j => ((bs j : IntermediateField.extendScalars hyE) : Ω)
  set D := S.sup natDegree
  let s : Finset (E1[X] × ℕ) := S ×ˢ Finset.range (D + 1)
  let u : E1[X] × ℕ → Ω := fun p => ((p.1.coeff p.2 : E1) : Ω)
  obtain ⟨bb, hbb0, -, α, hα⟩ := exists_common_denominator_family y hy0 e s.card (fun k => u (s.equivFin.symm k))
    (fun k => gd_of_mem_extension y hy0 E1 hyE bs _
      (((s.equivFin.symm k : E1[X] × ℕ).1.coeff (s.equivFin.symm k : E1[X] × ℕ).2).2))
  have hα' : ∀ p ∈ s, ∃ w : Fin (Module.finrank E0 (IntermediateField.extendScalars hyE)) → Ω,
      (∀ j, w j ∈ SpanPower (F := F) y α) ∧ bb * u p = ∑ j, w j * e j := by
    intro p hp
    have := hα (s.equivFin ⟨p, hp⟩)
    simpa only [Equiv.symm_apply_apply] using this
  choose! Wc hWc hWe using hα'
  refine ⟨α, fun n => ?_⟩
  let Wn := SpanPower (F := F) y (n + α)
  let Φ : (Fin (Module.finrank E0 (IntermediateField.extendScalars hyE)) → Wn) →ₗ[F] Ω :=
    { toFun := fun w => ∑ j, (w j : Ω) * e j
      map_add' := by
        intro a b; simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hmemΦ : ∀ v ∈ V n, bb * v ∈ LinearMap.range Φ := by
    intro v hv
    obtain ⟨f, hfPS, hf⟩ := hS n ⟨v, hVE n hv⟩ hv
    have hrep := congrArg (fun z : E1 => (z : Ω)) (coeff_rep E1 S f n _ hf)
    simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_mul] at hrep
    let c : E1[X] × ℕ → Ω := fun p => (((f p.1 * X ^ p.2).coeff n : E1) : Ω)
    have hc : ∀ p, c p ∈ SpanPower (F := F) y n := fun p =>
      ps_coeff E1 y ye (fun i => rfl) _ (mul_mem (hfPS p.1) (pow_mem (X_mem_monomialSubalgebra E1 ye hye0) _)) n
    have hv2 : v = ∑ p ∈ s, c p * u p := by
      show v = ∑ p ∈ S ×ˢ Finset.range (D + 1), c p * u p
      rw [Finset.sum_product]; exact hrep
    refine ⟨fun j => ⟨∑ p ∈ s, c p * Wc p j,
      Submodule.sum_mem _ (fun p hp => wp_mul y (hc p) (hWc p hp j))⟩, ?_⟩
    show ∑ j, (∑ p ∈ s, c p * Wc p j) * e j = bb * v
    rw [hv2, Finset.mul_sum]
    calc ∑ j, (∑ p ∈ s, c p * Wc p j) * e j = ∑ p ∈ s, c p * ∑ j, Wc p j * e j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = ∑ p ∈ s, bb * (c p * u p) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rw [← hWe p hp]; ring
  let L : V n →ₗ[F] LinearMap.range Φ :=
    ((LinearMap.mulLeft F bb).comp (V n).subtype).codRestrict (LinearMap.range Φ) (fun v => hmemΦ v v.2)
  have hL : Function.Injective L := by
    intro a b hab
    have := congrArg (fun z : LinearMap.range Φ => (z : Ω)) hab
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.subtype_apply] at this
    exact Subtype.ext (mul_left_cancel₀ hbb0 this)
  haveI : Module.Finite F Wn := Module.Finite.iff_fg.mpr ((Submodule.fg_span (Set.finite_range y)).pow _)
  calc Module.finrank F (V n) ≤ Module.finrank F (LinearMap.range Φ) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ ≤ Module.finrank F (Fin (Module.finrank E0 (IntermediateField.extendScalars hyE)) → Wn) :=
        LinearMap.finrank_range_le Φ
    _ = _ := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        IntermediateField.relfinrank_eq_finrank_of_le hyE]
      rfl

end PadicSections.G.GradedCountCoefficients
