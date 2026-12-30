import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.HeightOfMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.TranscendentalElement

noncomputable section

open Classical

namespace PadicSections.G.HomQuadraticForm

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem exists_height_quadratic_form (hHt : HeightStatement) (hHn : AdjointClosedUnderOperations) (hH0 : H0) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h h' : ℕ}
    {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {r : ℕ} {Ef : Fin r → IntermediateField k Ω}
    {z : Fin r → T.M} (hGc : PointsGenerateAfterReduction k T Ef z) :
    ∃ Q : (ThetaQuotientGroup T →+ ThetaQuotientGroup T') → ℚ,
      (∀ u ∈ Hom k T T', 0 ≤ Q u) ∧
      (∀ u ∈ Hom k T T', Q u = 0 → u = 0) ∧
      (∀ u ∈ H₀ k T T' Ef z, ∀ w ∈ H₀ k T T' Ef z, Q (u + w) + Q (u - w) = 2 * Q u + 2 * Q w) ∧
      (∀ u ∈ H₀ k T T' Ef z, ∃ m : ℤ, Q u = m) ∧
      (∀ u ∈ Hom k T T', ∀ m : ℕ, m • u ∈ Hom k T T' → Q (m • u) = (m : ℚ) ^ 2 * Q u) := by
  have hτ := fun i => PadicSections.G.ParameterFunctionField.fun_tau (hGc.1 i).1
  choose τ hτE hτt hτa hτd using hτ
  let rep : ThetaQuotientGroup T' → T'.M := fun x => Classical.choose (QuotientAddGroup.mk_surjective x)
  have hrep : ∀ x, cl T' (rep x) = x := fun x => Classical.choose_spec (QuotientAddGroup.mk_surjective x)
  let d : Fin r → ℚ := fun i => (IntermediateField.relfinrank (IntermediateField.adjoin k {τ i}) (Ef i) : ℚ)
  have hd : ∀ i, d i ≠ 0 := fun i => by simp only [d]; exact_mod_cast hτd i
  let Q : (ThetaQuotientGroup T →+ ThetaQuotientGroup T') → ℚ := fun u => ∑ i, ht k T' (τ i) (rep (u (cl T (z i)))) * d i
  have hOvz : ∀ i, IsAlgebraicOverSimpleExtension k T (τ i) (z i) := fun i a ha => hτa i a ((hGc.1 i).2.1 ha)
  have hHn1 := (hHn p K k Ω hp hU h h' h' T T' T' hT hT' hT').1
  have HnOv : ∀ u ∈ Hom k T T', ∀ i (y : T'.M), u (cl T (z i)) = cl T' y → IsAlgebraicOverSimpleExtension k T' (τ i) y :=
    fun u hu i y hy => hHn1 u hu (τ i) (z i) y (hOvz i) hy
  have htinv : ∀ i (y y' : T'.M), IsAlgebraicOverSimpleExtension k T' (τ i) y → IsAlgebraicOverSimpleExtension k T' (τ i) y' → cl T' y = cl T' y' →
      ht k T' (τ i) y = ht k T' (τ i) y' := by
    intro i y y' hy hy' he
    refine (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) y y' hy hy').2.2.2.1 ?_
    have := (QuotientAddGroup.eq (s := T'.Λ)).1 he
    have h2 := T'.Λ.neg_mem this
    rwa [neg_add_rev, neg_neg, neg_add_eq_sub] at h2
  have hH0' := hH0 p K k Ω hp hU h h' T T' hT hT' r Ef z 1 hGc hp.not_dvd_one
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    exact (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) _ _ (HnOv u hu i _ (hrep _).symm)
      (HnOv u hu i _ (hrep _).symm)).2.1
  · intro u hu hQ
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ht k T' (τ i) (rep (u (cl T (z i)))) * d i := fun i _ =>
      mul_nonneg (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) _ _ (HnOv u hu i _ (hrep _).symm)
        (HnOv u hu i _ (hrep _).symm)).2.1 (Nat.cast_nonneg _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hQ
    refine hH0'.2.2.1 u hu fun i y hy => ?_
    have hy' := HnOv u hu i y hy
    have hr' := HnOv u hu i _ (hrep _).symm
    have e1 : ht k T' (τ i) (rep (u (cl T (z i)))) = 0 := by
      have := h0 i (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h1 | h1
      · exact h1
      · exact absurd h1 (hd i)
    have e2 : ht k T' (τ i) y = 0 := by
      rw [← htinv i _ y hr' hy' (by rw [hrep, hy]), e1]
    exact (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) y y hy' hy').2.2.1 e2
  · intro u hu w hw
    have hup := (hH0'.1.2 u hu w hw).1
    have hum := hH0'.1.2 u hu (-w) (hH0'.1.2 w hw w hw).2
    rw [← sub_eq_add_neg] at hum
    have hum := hum.1
    simp only [Q]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    set y := rep (u (cl T (z i)))
    set y' := rep (w (cl T (z i)))
    have hy := HnOv u hu.1 i y (hrep _).symm
    have hy' := HnOv w hw.1 i y' (hrep _).symm
    have e1 : ht k T' (τ i) (rep ((u + w) (cl T (z i)))) = ht k T' (τ i) (y + y') :=
      htinv i _ _ (HnOv _ hup.1 i _ (hrep _).symm) (PadicSections.G.HeightOfMultiples.definedOverCurve_add₂ hT' hy hy')
        (by rw [hrep, AddMonoidHom.add_apply]; change _ = cl T' y + cl T' y'; rw [hrep, hrep])
    have e2 : ht k T' (τ i) (rep ((u - w) (cl T (z i)))) = ht k T' (τ i) (y - y') :=
      htinv i _ _ (HnOv _ hum.1 i _ (hrep _).symm) (PadicSections.G.HeightOfMultiples.definedOverCurve_sub₂ hT' hy hy')
        (by rw [hrep, AddMonoidHom.sub_apply]; change _ = cl T' y - cl T' y'; rw [hrep, hrep])
    have e3 := (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) y y' hy hy').2.2.2.2.1
    rw [e1, e2]
    linear_combination (d i) * e3
  · intro u hu
    have hint : ∀ i, ∃ m : ℤ, ht k T' (τ i) (rep (u (cl T (z i)))) * d i = m := by
      intro i
      have hy := HnOv u hu.1 i _ (hrep _).symm
      exact (hHt p K k Ω hp hU h' T' hT' (τ i) (hτt i) _ _ hy hy).2.2.2.2.2 (Ef i) (hGc.1 i).1
        (hτE i) (fun a ha => hu.2 i _ (hrep _).symm ha)
    choose m hm using hint
    exact ⟨∑ i, m i, by simp only [Q]; push_cast; exact Finset.sum_congr rfl fun i _ => hm i⟩
  · intro u hu m hmu
    simp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set y := rep (u (cl T (z i)))
    have hy := HnOv u hu i y (hrep _).symm
    have e1 : ht k T' (τ i) (rep ((m • u) (cl T (z i)))) = ht k T' (τ i) (m • y) :=
      htinv i _ _ (HnOv _ hmu i _ (hrep _).symm) (PadicSections.G.HeightOfMultiples.definedOverCurve_nsmul₂ hT' hy m)
        (by
          rw [hrep, AddMonoidHom.nsmul_apply, ← hrep (u (cl T (z i)))]
          exact (map_nsmul (QuotientAddGroup.mk' T'.Λ) m y).symm)
    rw [e1, PadicSections.G.HeightOfMultiples.ht_nsmul hHt hp hU hT' (hτt i) hy m]
    ring

end PadicSections.G.HomQuadraticForm
