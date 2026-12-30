import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.RisingStepOrders
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem absP_mulEq {F : Type} [Field F] {v : ValuationSubring F} (hv : v ≠ ⊤) {f c : F} {a m : ℤ}
    (hf : OrdEq v f a) (hc : OrderAtLeast₃ v c m) : OrderAtLeast₃ v (f * c) (a + m) := by
  intro t ht
  have hne := absP_unif_ne hv ht
  rw [map_mul, hf t ht, zpow_add₀ hne]
  gcongr; exact hc t ht

theorem absP_powEq {F : Type} [Field F] {v : ValuationSubring F} (hv : v ≠ ⊤) {f : F} {a : ℤ}
    (hf : OrdEq v f a) (e : ℕ) : OrdEq v (f ^ e) (e * a) := by
  intro t ht
  have hne := absP_unif_ne hv ht
  rw [map_pow, hf t ht, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem absP_iter (p : ℕ) [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (P : B.HPlace k0 C) (ka : ℤ) (hka : KaP p C Dp P ka) (K : ℕ) (a m : ℤ) :
    ∀ x ∈ ElementsOfOrderAtLeast C P ((p : ℤ) ^ K * a + m),
      (PsiSemilinearData.psi Dp)^[K] x ∈ ElementsOfOrderAtLeast C P (a + (ceilOrderStep p ka)^[K] m) := by
  induction K generalizing m with
  | zero => intro x hx; simpa using hx
  | succ K ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    have h1 : PsiSemilinearData.psi Dp x ∈ ElementsOfOrderAtLeast C P (ceilOrderStep p ka ((p : ℤ) ^ (K + 1) * a + m)) := by
      exact (Set.ext_iff.1 (hka ((p : ℤ) ^ (K + 1) * a + m)) (PsiSemilinearData.psi Dp x)).1 ⟨x, hx, rfl⟩
    have h2 : ceilOrderStep p ka ((p : ℤ) ^ (K + 1) * a + m) = (p : ℤ) ^ K * a + ceilOrderStep p ka m := by
      rw [pow_succ, mul_comm ((p : ℤ) ^ K) (p : ℤ), mul_assoc, ceilOrderStep_shift]
    rwa [h2] at h1

theorem absP_core (p : ℕ) [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (P : B.HPlace k0 C) (ka : ℤ) (hka : KaP p C Dp P ka) (n : ℕ) (dv o j : ℤ) (K e : ℕ)
    (he : (e : ℤ) * n = (p : ℤ) ^ K - 1) (fC ph c : C) (hf : OrdEq P.1 fC (n * dv))
    (hph : OrdEq P.1 ph o) (hc : OrderAtLeast₃ P.1 c (dv + j)) :
    (PsiSemilinearData.psi Dp)^[K] ((ph : Kt) * (fC : Kt) ^ e * (c : Kt)) ∈
      ElementsOfOrderAtLeast C P (dv + (ceilOrderStep p ka)^[K] (j + o)) := by
  apply absP_iter p C Dp P ka hka K dv (j + o)
  refine ⟨ph * fC ^ e * c, by simp, ?_⟩
  have h1 := absP_mulEq P.2.2 (absP_powEq P.2.2 hf e) hc
  have h2 := absP_mulEq P.2.2 hph h1
  rw [← mul_assoc] at h2
  have : o + ((e : ℤ) * ((n : ℤ) * dv) + (dv + j)) = (p : ℤ) ^ K * dv + (j + o) := by
    have : (e : ℤ) * ((n : ℤ) * dv) = ((p : ℤ) ^ K - 1) * dv := by rw [← mul_assoc, he]
    rw [this]; ring
  rwa [this] at h2

theorem absP_ord_ex {F : Type} [Field F] [Algebra k0 F] (hF : B.IsFunField k0 F) (P : B.HPlace k0 F) (c : F) :
    ∃ m : ℤ, OrderAtLeast₃ P.1 c m := by
  obtain ⟨⟨t, ht, hdisc⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds k0 F hF P
  by_cases hc : c = 0
  · refine ⟨0, fun s _ => ?_⟩; simp [hc]
  obtain ⟨m, hm⟩ := hdisc c hc
  refine ⟨m, fun s hs => ?_⟩
  have : P.1.valuation s = P.1.valuation t := le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)
  rw [this, hm]

end InverseFrobeniusLinearOrders
end G
end PadicSections
