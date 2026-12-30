import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_eval_ne_zero_of_infinite_set {σ L : Type} [Field L] (T : Set L) (hT : T.Infinite)
    (P : MvPolynomial σ L) (hP : P ≠ 0) : ∃ c : σ → L, (∀ i, c i ∈ T) ∧ MvPolynomial.eval c P ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  refine MvPolynomial.funext_set (fun _ => T) (fun _ => hT) fun x hx => ?_
  rw [map_zero]
  exact h x fun i => hx i (Set.mem_univ i)

theorem mem_valuationRing_of_root_of_leadingCoeff_unit {Ω : Type} [Field Ω] (s : Sp Ω) (R : Subring Ω) (hR : ∀ y ∈ R, y ∈ s.w)
    (q : Polynomial R) (a : Ω) (ha : Polynomial.aeval a q = 0)
    (hl : s.ρ ⟨(q.leadingCoeff : Ω), hR _ q.leadingCoeff.2⟩ ≠ 0) : a ∈ s.w := by
  have hint : IsIntegral R (q.leadingCoeff • a) := isIntegral_leadingCoeff_smul q a ha
  let φ : R →+* s.w :=
    { toFun := fun y => ⟨y, hR y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hint' : IsIntegral s.w ((RingHom.id Ω) (q.leadingCoeff • a)) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (by ext y; rfl) hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  have := s.loc
  have hu : IsUnit (⟨(q.leadingCoeff : Ω), hR _ q.leadingCoeff.2⟩ : s.w) :=
    (isUnit_map_iff s.ρ _).1 (isUnit_iff_ne_zero.2 hl)
  obtain ⟨u, hu⟩ := hu
  have hlc : ((u : s.w) : Ω) = (q.leadingCoeff : Ω) := by rw [hu]
  have h1 : ((u : s.w) : Ω) * ((↑u⁻¹ : s.w) : Ω) = 1 := by
    rw [← MulMemClass.coe_mul, u.mul_inv]; rfl
  have hne : ((u : s.w) : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hz' : (z : Ω) = (q.leadingCoeff : Ω) * a := by
    exact hz
  have hmem : ((↑u⁻¹ * z : s.w) : Ω) = a := by
    rw [MulMemClass.coe_mul, hz', ← hlc, ← mul_assoc, mul_comm ((↑u⁻¹ : s.w) : Ω), h1, one_mul]
  exact hmem ▸ SetLike.coe_mem _

end PadicSections.G.ThetaVarieties
