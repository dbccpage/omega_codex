import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.HeightOfMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.TranscendentalElement

noncomputable section

open Classical

namespace PadicSections.G.HomPairingForm

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem ht_neg (hHt : HeightStatement) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {τ : Ω} (hτ : Transcendental k τ) {y : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) : ht k T τ (-y) = ht k T τ y := by
  have h0 := PadicSections.G.HeightOfMultiples.definedOverCurve_zero₂ hT hy
  have e := (hHt p K k Ω hp hU h T hT τ hτ 0 y h0 hy).2.2.2.2.1
  rw [zero_add, zero_sub, PadicSections.G.HeightOfMultiples.ht_zero hHt hp hU hT hτ hy] at e
  linarith

theorem pair_nsmul (hHt : HeightStatement) (hPl : ParallelogramBiadditivity) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {τ : Ω} (hτ : Transcendental k τ) {y y' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y)
    (hy' : IsAlgebraicOverSimpleExtension k T τ y') (m : ℕ) :
    ht k T τ (m • y + y') - ht k T τ (m • y - y') = m * (ht k T τ (y + y') - ht k T τ (y - y')) := by
  let G : AddSubgroup T.M :=
    { carrier := {x | IsAlgebraicOverSimpleExtension k T τ x}
      zero_mem' := PadicSections.G.HeightOfMultiples.definedOverCurve_zero₂ hT hy
      add_mem' := fun ha hb => PadicSections.G.HeightOfMultiples.definedOverCurve_add₂ hT ha hb
      neg_mem' := fun ha => PadicSections.G.HeightOfMultiples.definedOverCurve_neg₂ hT ha }
  let q : G → ℚ := fun g => ht k T τ g
  have hq : ∀ a b : G, q (a + b) + q (a - b) = 2 * q a + 2 * q b := fun a b =>
    (hHt p K k Ω hp hU h T hT τ hτ a b a.2 b.2).2.2.2.2.1
  have hadd := fun a a' b => (hPl G q hq a a' b b).1
  let yG : G := ⟨y, hy⟩
  let y'G : G := ⟨y', hy'⟩
  have key : ∀ m : ℕ, q (m • yG + y'G) - q (m • yG - y'G) = m * (q (yG + y'G) - q (yG - y'G)) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_smul, zero_add, zero_sub, Nat.cast_zero, zero_mul]
      have := ht_neg hHt hp hU hT hτ hy'
      simp only [q]
      rw [AddSubgroup.coe_neg, this, sub_self]
    | succ m ih =>
      rw [succ_nsmul, hadd, ih]
      push_cast; ring
  have := key m
  simpa [q, yG, y'G] using this

theorem exists_hom_pairing_adjoint (hHt : HeightStatement) (hHn : AdjointClosedUnderOperations) (hH0 : H0) (hHm : HomClosedUnderOperations) (hPl : ParallelogramBiadditivity) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {r : ℕ}
    {Ef : Fin r → IntermediateField k Ω} {z : Fin r → T.M} (hGc : PointsGenerateAfterReduction k T Ef z) :
    ∃ P : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → ℚ,
      (∀ u w, u ∈ Hom k T T → w ∈ Hom k T T → P u w = P w u) ∧
      (∀ u, u ∈ Hom k T T → P u 0 = 0) ∧
      (∀ u, u ∈ Hom k T T → P u u = 0 → u = 0) ∧
      (∀ v v' u w, IsHeightPairingAdjoint k v v' → u ∈ Hom k T T → w ∈ Hom k T T → P (v.comp u) w = P u (v'.comp w)) ∧
      (∀ u w, u ∈ Hom k T T → w ∈ Hom k T T → ∀ m : ℕ, P (m • u) w = m * P u w) := by
  have hτ := fun i => PadicSections.G.ParameterFunctionField.fun_tau (hGc.1 i).1
  choose τ hτE hτt hτa hτd using hτ
  let rep : ThetaQuotientGroup T → T.M := fun x => Classical.choose (QuotientAddGroup.mk_surjective x)
  have hrep : ∀ x, cl T (rep x) = x := fun x => Classical.choose_spec (QuotientAddGroup.mk_surjective x)
  let d : Fin r → ℚ := fun i => (IntermediateField.relfinrank (IntermediateField.adjoin k {τ i}) (Ef i) : ℚ)
  have hd : ∀ i, d i ≠ 0 := fun i => by simp only [d]; exact_mod_cast hτd i
  have hd0 : ∀ i, 0 ≤ d i := fun i => Nat.cast_nonneg _
  let R : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → Fin r → T.M := fun u i => rep (u (cl T (z i)))
  let P : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → (ThetaQuotientGroup T →+ ThetaQuotientGroup T) → ℚ := fun u w =>
    ∑ i, d i * (ht k T (τ i) (R u i + R w i) - ht k T (τ i) (R u i - R w i))
  have hOvz : ∀ i, IsAlgebraicOverSimpleExtension k T (τ i) (z i) := fun i a ha => hτa i a ((hGc.1 i).2.1 ha)
  have hHn0 := hHn p K k Ω hp hU h h h T T T hT hT hT
  have hHm0 := hHm p K k Ω hp hU h h h T T T hT hT hT
  have HnOv : ∀ u ∈ Hom k T T, ∀ i, IsAlgebraicOverSimpleExtension k T (τ i) (R u i) :=
    fun u hu i => hHn0.1 u hu (τ i) (z i) _ (hOvz i) (hrep _).symm
  have htinv : ∀ i (y y' : T.M), IsAlgebraicOverSimpleExtension k T (τ i) y → IsAlgebraicOverSimpleExtension k T (τ i) y' → cl T y = cl T y' →
      ht k T (τ i) y = ht k T (τ i) y' := by
    intro i y y' hy hy' he
    refine (hHt p K k Ω hp hU h T hT (τ i) (hτt i) y y' hy hy').2.2.2.1 ?_
    have := (QuotientAddGroup.eq (s := T.Λ)).1 he
    have h2 := T.Λ.neg_mem this
    rwa [neg_add_rev, neg_neg, neg_add_eq_sub] at h2
  have hUnramifiedContinuousHom : ∀ u ∈ Hom k T T, (0 : ThetaQuotientGroup T →+ ThetaQuotientGroup T) ∈ Hom k T T := fun u hu => by
    have := (hHm0.1 u hu u hu)
    have h2 := (hHm0.1 u hu _ this.2).1
    rwa [add_neg_cancel] at h2
  have hnsm : ∀ u ∈ Hom k T T, ∀ m : ℕ, m • u ∈ Hom k T T := by
    intro u hu m
    induction m with
    | zero => rw [zero_smul]; exact hUnramifiedContinuousHom u hu
    | succ m ih => rw [succ_nsmul]; exact (hHm0.1 _ ih u hu).1
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w hu hw
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [add_comm (R u i), ← neg_sub (R w i),
      ht_neg hHt hp hU hT (hτt i) (PadicSections.G.HeightOfMultiples.definedOverCurve_sub₂ hT (HnOv w hw i) (HnOv u hu i))]
  · intro u hu
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := HnOv 0 (hUnramifiedContinuousHom u hu) i
    have hy := HnOv u hu i
    have hc : cl T (R 0 i) = 0 := by rw [hrep]; rfl
    have e1 : ht k T (τ i) (R u i + R 0 i) = ht k T (τ i) (R u i) :=
      htinv i _ _ (PadicSections.G.HeightOfMultiples.definedOverCurve_add₂ hT hy h0) hy (by
        change cl T (R u i) + cl T (R 0 i) = _; rw [hc, add_zero])
    have e2 : ht k T (τ i) (R u i - R 0 i) = ht k T (τ i) (R u i) :=
      htinv i _ _ (PadicSections.G.HeightOfMultiples.definedOverCurve_sub₂ hT hy h0) hy (by
        change cl T (R u i) - cl T (R 0 i) = _; rw [hc, sub_zero])
    rw [e1, e2, sub_self, mul_zero]
  · intro u hu hP
    have hH0' := hH0 p K k Ω hp hU h h T T hT hT r Ef z 1 hGc hp.not_dvd_one
    have hterm : ∀ i, d i * (ht k T (τ i) (R u i + R u i) - ht k T (τ i) (R u i - R u i)) =
        4 * (d i * ht k T (τ i) (R u i)) := by
      intro i
      have hy := HnOv u hu i
      rw [sub_self, PadicSections.G.HeightOfMultiples.ht_zero hHt hp hU hT (hτt i) hy, ← two_nsmul,
        PadicSections.G.HeightOfMultiples.ht_nsmul hHt hp hU hT (hτt i) hy 2]
      push_cast; ring
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ d i * ht k T (τ i) (R u i) := fun i _ =>
      mul_nonneg (hd0 i) (hHt p K k Ω hp hU h T hT (τ i) (hτt i) _ _ (HnOv u hu i) (HnOv u hu i)).2.1
    have hsum : ∑ i, d i * ht k T (τ i) (R u i) = 0 := by
      have : P u u = 4 * ∑ i, d i * ht k T (τ i) (R u i) := by
        simp only [P]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    refine hH0'.2.2.1 u hu fun i y hy => ?_
    have hy' := hHn0.1 u hu (τ i) (z i) y (hOvz i) hy
    have e1 : ht k T (τ i) (R u i) = 0 := by
      rcases mul_eq_zero.1 (h0 i (Finset.mem_univ _)) with h1 | h1
      · exact absurd h1 (hd i)
      · exact h1
    have e2 : ht k T (τ i) y = 0 := by
      rw [← htinv i _ y (HnOv u hu i) hy' (by rw [hrep, hy]), e1]
    exact (hHt p K k Ω hp hU h T hT (τ i) (hτt i) y y hy' hy').2.2.1 e2
  · intro v v' u w hvv' hu hw
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hvu := (hHm0.2.1 u hu v hvv'.1)
    have hvw := (hHm0.2.1 w hw v' hvv'.2.1)
    exact hvv'.2.2 (τ i) (hτt i) (R u i) (R (v'.comp w) i) (R w i) (R (v.comp u) i)
      (HnOv u hu i) (HnOv w hw i) (by rw [hrep, hrep]; rfl) (by rw [hrep, hrep]; rfl)
  · intro u w hu hw m
    simp only [P]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy := HnOv u hu i
    have hy' := HnOv w hw i
    have hmy := HnOv _ (hnsm u hu m) i
    have hcl : cl T (R (m • u) i) = cl T (m • R u i) := by
      rw [hrep, AddMonoidHom.nsmul_apply, ← hrep (u (cl T (z i)))]
      exact (map_nsmul (QuotientAddGroup.mk' T.Λ) m _).symm
    have e1 : ht k T (τ i) (R (m • u) i + R w i) = ht k T (τ i) (m • R u i + R w i) :=
      htinv i _ _ (PadicSections.G.HeightOfMultiples.definedOverCurve_add₂ hT hmy hy')
        (PadicSections.G.HeightOfMultiples.definedOverCurve_add₂ hT (PadicSections.G.HeightOfMultiples.definedOverCurve_nsmul₂ hT hy m) hy')
        (by change cl T (R (m • u) i) + cl T (R w i) = cl T (m • R u i) + cl T (R w i); rw [hcl])
    have e2 : ht k T (τ i) (R (m • u) i - R w i) = ht k T (τ i) (m • R u i - R w i) :=
      htinv i _ _ (PadicSections.G.HeightOfMultiples.definedOverCurve_sub₂ hT hmy hy')
        (PadicSections.G.HeightOfMultiples.definedOverCurve_sub₂ hT (PadicSections.G.HeightOfMultiples.definedOverCurve_nsmul₂ hT hy m) hy')
        (by change cl T (R (m • u) i) - cl T (R w i) = cl T (m • R u i) - cl T (R w i); rw [hcl])
    rw [e1, e2, pair_nsmul hHt hPl hp hU hT (hτt i) hy hy' m]
    ring

end PadicSections.G.HomPairingForm
