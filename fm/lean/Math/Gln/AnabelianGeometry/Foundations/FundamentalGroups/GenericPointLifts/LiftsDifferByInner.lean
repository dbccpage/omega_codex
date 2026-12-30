import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.LiftGroupLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem cntRes_unique {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} {si : A ≃ₐ[L] A} {g g' : towerGaloisGroup₂ k L A l S}
    (h : cntRes si g) (h' : cntRes si g') : g = g' := by
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  rw [h y, h' y]

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} {D : SdDatum l}
  {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
  {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}

theorem inducedLiftAutomorphisms_pi (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    {α : D.E ≃ₜ* D.E} (ha : α ∈ InducedLiftAutomorphisms io D Φ si h) (x : D.E) :
    eb (sdPi D (α x)) = h * eb (sdPi D x) * h⁻¹ := by
  obtain ⟨τ, h1, h2, h3⟩ := ha
  refine AlgEquiv.ext fun y => io.injective ?_
  have hs : τ.symm (io y) = io (h.symm y) := by
    apply τ.injective
    rw [RingEquiv.apply_symm_apply, h1, AlgEquiv.apply_symm_apply]
  rw [← hRes, h3 x (io y), hs, hRes, h1]
  rfl

theorem inducedLiftAutomorphisms_inner (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) (hLeviIwahoriFactorization : ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) →
      ∀ α ∈ InducedLiftAutomorphisms io D Φ si 1, ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹) {si : A ≃ₐ[L] A}
    (hsi : ∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}
    {β : D.E ≃ₜ* D.E} (hb : β ∈ InducedLiftAutomorphisms io D Φ si h) :
    ∃ e : D.E, eb (sdPi D e) = h ∧ ∀ x, β x = e * x * e⁻¹ := by
  obtain ⟨q, hq⟩ := eb.surjective h
  obtain ⟨e0, rfl⟩ := QuotientGroup.mk_surjective q
  have hc := inducedLiftAutomorphisms_symm (conjAut_mem_inducedLiftAutomorphisms (io := io) (Φ := Φ) hRes e0)
  have hm := inducedLiftAutomorphisms_comp hc hb
  rw [inv_one, one_mul, hq, inv_mul_cancel] at hm
  obtain ⟨j, hj, hj'⟩ := hLeviIwahoriFactorization si hsi _ hm
  refine ⟨e0 * j, ?_, fun x => ?_⟩
  · have : sdPi D (e0 * j) = sdPi D e0 := by
      show ((e0 * j : D.E) : DatumQuotientGroup D) = (e0 : DatumQuotientGroup D)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff j).mpr hj, mul_one]
    rw [this]
    exact hq
  · have := hj' x
    simp only [ContinuousMulEquiv.trans_apply] at this
    have h2 : β x = ContinuousConjAut D e0 ((ContinuousConjAut D e0).symm (β x)) :=
      (ContinuousMulEquiv.apply_symm_apply _ _).symm
    rw [h2, this, continuousConjAut_apply]
    group

theorem inducedLiftAutomorphisms_same (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) (hLeviIwahoriFactorization : ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) →
      ∀ α ∈ InducedLiftAutomorphisms io D Φ si 1, ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹) {si si' : A ≃ₐ[L] A}
    {g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))} (hg : cntRes si g) (hg' : cntRes si' g)
    {h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))} {α α' : D.E ≃ₜ* D.E}
    (ha : α ∈ InducedLiftAutomorphisms io D Φ si h) (ha' : α' ∈ InducedLiftAutomorphisms io D Φ si' h) :
    ∃ j ∈ sdJ D, ∀ x, α' x = j * α x * j⁻¹ := by
  have hm := inducedLiftAutomorphisms_comp (inducedLiftAutomorphisms_symm ha) ha'
  rw [inv_mul_cancel] at hm
  have htriv : ∀ y : twT k L A l (∅ : Set (HPlace k L)), (si⁻¹ * si') (y : A) = (y : A) := by
    intro y
    rw [AlgEquiv.mul_apply, ← hg' y, hg y]
    exact si.symm_apply_apply _
  obtain ⟨j, hj, hj'⟩ := hLeviIwahoriFactorization _ htriv _ hm
  refine ⟨α j, ?_, fun x => ?_⟩
  · apply (QuotientGroup.eq_one_iff (α j)).mp
    apply eb.injective
    have := inducedLiftAutomorphisms_pi hRes ha j
    rw [show sdPi D j = 1 from (QuotientGroup.eq_one_iff j).mpr hj, map_one, mul_one,
      mul_inv_cancel] at this
    rw [map_one]
    exact this
  · have := hj' x
    simp only [ContinuousMulEquiv.trans_apply] at this
    have h2 : α' x = α (α.symm (α' x)) := (ContinuousMulEquiv.apply_symm_apply _ _).symm
    rw [h2, this, map_mul, map_mul, map_inv]
end

end G
end PadicSections

end
