import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.RelationsInclusion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.SpecializationExistence

noncomputable section

open Classical

namespace PadicSections.G.LocusFromRelations

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusZeroForward PadicSections.G.SpecializationKernel PadicSections.G.SpecializationExists₂

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem lc_of_ker (hS0b : S0b) (hSp0 : RingHomExtendsToSpecialization) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {m : ℕ} (hm2 : 2 ≤ m) {N : ℕ} {ψ : Fin N → T.M → Ω} (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (hcov : ∀ X, ∃ j, ψ j X ≠ 0) (hsep : ∀ X Y (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T.Λ)
    (j : Fin N) {x y : T.M} (hjx : ψ j x ≠ 0) (hjy : ψ j y ≠ 0)
    (hker : ∀ P : MvPolynomial (Fin N) (k0 K k Ω), MvPolynomial.aeval (fun i => ψ i x / ψ j x) P = 0 →
      MvPolynomial.aeval (fun i => ψ i y / ψ j y) P = 0) : ZarhinThetaJacobians.cl T y ∈ Lc k T x := by
  have hL := closed_constants₂ hU
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  obtain ⟨s, hs, hto⟩ := spec_exists hSp0 hU (fun i => ψ i x / ψ j x) (fun i => ψ i y / ψ j y) hker
  obtain ⟨i0, hi0⟩ := hcov (T.red s x)
  have hb := fun i => hS0b p K k Ω hp hU h T hT _ hL (m ^ 2) 0 (ψ i) (by nlinarith) h0 (hψ i)
  have hi0x : ψ i0 x ≠ 0 := fun h' => hi0 ((hb i0).2.2.1 s x hs h')
  have hR1 := ((hb j).2.2.2 (ψ i0) (hψ i0)).2 s x hs hi0
  simp only [Pi.div_apply] at hR1
  have hw : ψ i0 x / ψ j x ∈ s.w := (hto i0).1
  have hjr : ψ j (T.red s x) ≠ 0 := by
    have := to_ne_zero hw (div_ne_zero hi0x hjx) (by rwa [inv_div])
    exact fun h' => this (by rw [h', zero_div])
  have hrat : ∀ i, ψ i y / ψ j y = ψ i (T.red s x) / ψ j (T.red s x) := by
    intro i
    have hR := ((hb i).2.2.2 (ψ j) (hψ j)).2 s x hs hjr
    simp only [Pi.div_apply] at hR
    exact to_unique (hto i) hR
  have hsub := hsep y (T.red s x) (ψ j (T.red s x) / ψ j y) (fun i => by
    have e := hrat i
    rw [div_eq_div_iff hjy hjr] at e
    rw [div_mul_eq_mul_div, eq_div_iff hjy]
    linear_combination -e)
  refine ⟨s, hs, ?_⟩
  exact QuotientAddGroup.eq.mpr (by rw [neg_add_eq_sub]; exact hsub)

end PadicSections.G.LocusFromRelations
