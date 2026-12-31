import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FrobeniusIterates

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial IntermediateField

theorem existsSepConstantExtension_holds : ExistsSepConstantExtension := by
  intro p hp ka K _ _ _ _ _ hK f hf
  have : Fact p.Prime := ⟨hp⟩
  have hK' : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨s, -, hs⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (s : ℕ) := by rw [Nat.card_eq_fintype_card, hs]
  have hq2 : 1 < Nat.card ka := Finite.one_lt_card
  have hN : 1 < Nat.card ka ^ f := Nat.one_lt_pow hf.ne' hq2
  set H := (galoisDegreeMod ka K hf).ker with hH
  have hk2 : ∀ g, galoisDegreeMod ka K hf g = 1 ↔
      ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → g c = c := by
    intro g
    constructor
    · intro h c hc
      rw [apply_eq_pow_card_pow_galoisDegreeMod ka K hf g hc, h]
      simp
    · intro h
      rw [galoisDegreeMod_eq_ofAdd ka K hf g 0 (fun c hc => by rw [h c hc, pow_zero, pow_one]), Nat.cast_zero,
        ofAdd_zero]
  have hO : IsOpen (H : Set (HE.GK K)) := by
    let S : Set (HE.Cl K) := {c | c ^ (Nat.card ka ^ f) = c}
    have hSE : S = ((absDegE ka (HE.Cl K) f : IntermediateField ka (HE.Cl K)) : Set (HE.Cl K)) := rfl
    have : Finite S := by rw [hSE]; exact absDegE_finite ka (HE.Cl K) hf
    have hI : ∀ x ∈ S, IsIntegral K x := fun x _ => Algebra.IsIntegral.isIntegral x
    have := IntermediateField.finiteDimensional_adjoin hI
    refine Subgroup.isOpen_mono ?_
      (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K S))
    intro g hg
    rw [MonoidHom.mem_ker, hk2]
    intro c hc
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg c
      (IntermediateField.subset_adjoin _ _ hc)
  obtain ⟨φ, hφ⟩ := exists_galois_frobenius_on_constSet p hp ka K hK
  have hφH : φ ^ f ∈ H := by
    rw [MonoidHom.mem_ker, hk2]
    intro c hc
    rw [frobenius_pow_apply_constSet φ hφ f c ⟨f, hf, hc⟩, hc]
  obtain ⟨ka', hfin, hff⟩ := OpenSubgroupFixedField₄.exists_finite_isFunField_of_isOpen p hp ka K hK H hO
  have hK1 : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) p :=
    charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)).injective p
  have hka' : CharP ka' p := (algebraMap ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)).charP (algebraMap ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)).injective p
  have : Fintype ka' := Fintype.ofFinite ka'
  let e : ka' → HE.Cl K := fun a => ((a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) : HE.Cl K)
  have hinj : Function.Injective e := fun a b h => Subtype.ext (Subtype.ext h)
  have hinto : ∀ a : ka', e a ^ (Nat.card ka ^ f) = e a := by
    intro a
    obtain ⟨r, -, hr⟩ := FiniteField.card ka' p
    have h1 : e a ^ Fintype.card ka' = e a := by
      have := congrArg (fun x : ka' => ((x : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) : HE.Cl K)) (FiniteField.pow_card a)
      simpa [e] using this
    have hc : e a ∈ constSet ka (HE.Cl K) := by
      refine ⟨r, r.pos, ?_⟩
      have : Nat.card ka ^ (r : ℕ) = Fintype.card ka' ^ (s : ℕ) := by
        rw [hq, hr, ← pow_mul, ← pow_mul, mul_comm]
      rw [this]
      exact pow_pow_eq_self_of_pow_eq_self₁₀ h1 _
    have hz : e a ∈ OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H := (a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H).2
    have h2 := (mem_fixedField_iff H (e a)).1 hz.1 (φ ^ f) hφH
    rw [frobenius_pow_apply_constSet φ hφ f _ hc] at h2
    exact h2
  have hsurj : ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → ∃ a : ka', e a = c := by
    intro c hc
    have hdvd : p ∣ Nat.card ka ^ f := by
      rw [hq]
      exact dvd_pow (dvd_pow_self p (by have := s.pos; omega)) hf.ne'
    have hsepP : (X ^ (Nat.card ka ^ f) - X : K[X]).Separable := galois_poly_separable p _ hdvd
    have haev : aeval c (X ^ (Nat.card ka ^ f) - X : K[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, hc, sub_self]
    have hsep : IsSeparable K c := hsepP.of_dvd (minpoly.dvd K c haev)
    have hcK1 : c ∈ OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H :=
      ⟨(mem_fixedField_iff H c).2 (fun σ hσ => (hk2 σ).1 (MonoidHom.mem_ker.1 hσ) c hc),
        (mem_separableClosure_iff).2 hsep⟩
    let y : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H := ⟨c, hcK1⟩
    have halg : IsAlgebraic ka' y := by
      refine ⟨X ^ (Nat.card ka ^ f) - X, FiniteField.X_pow_card_sub_X_ne_zero ka' hN, ?_⟩
      rw [map_sub, map_pow, aeval_X, sub_eq_zero]
      exact Subtype.ext hc
    obtain ⟨a, ha⟩ := hff.2.2 y halg
    refine ⟨a, ?_⟩
    have : ((algebraMap ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) : HE.Cl K) = c := by rw [ha]
    exact this
  have hcard : Nat.card ka' = Nat.card ka ^ f := by
    rw [← absDegE_card ka (HE.Cl K) hf]
    refine Nat.card_congr (Equiv.ofBijective
      (fun a => (⟨e a, hinto a⟩ : absDegE ka (HE.Cl K) f)) ⟨?_, ?_⟩)
    · intro a b h
      have h' : e a = e b := congrArg (fun x : absDegE ka (HE.Cl K) f => (x : HE.Cl K)) h
      exact hinj h'
    · rintro ⟨c, hc⟩
      obtain ⟨a, ha⟩ := hsurj c hc
      exact ⟨a, Subtype.ext ha⟩
  refine ⟨OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, ⟨hf, fun g => ?_⟩, OpenSubgroupFixedField₄.finiteDimensional_fixedField_of_isOpen₃ H hO, OpenSubgroupFixedField₄.isSeparable_fixedField_subgroup H,
    ka', inferInstance, hfin, hka', inferInstance, hff, hcard⟩
  rw [OpenSubgroupFixedField₄.fixingSubgroup_fixedField_of_isOpen₂ H hO, MonoidHom.mem_ker, hk2]

end FunctionFieldLFunctionRoots
end G
end PadicSections
