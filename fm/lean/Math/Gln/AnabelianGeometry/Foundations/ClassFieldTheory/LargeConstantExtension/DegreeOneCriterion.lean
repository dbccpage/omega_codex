import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.FrobeniusPower

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_frobenius_pow_mem_fixingSubgroup (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (v : B.HPlace ka K)
    (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = v.1) (f : ℕ) (hf : 0 < f)
    (hd : v.deg ∣ f) (K1 : IntermediateField K (HE.Cl K)) (hCE : IsConstantExtensionOfDegree ka K1 f) :
    ∃ g : HE.GK K, g ∈ K1.fixingSubgroup ∧
      ∀ a ∈ w, w.valuation (g a - a ^ (Nat.card ka ^ f)) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hB := (base_holds ka K hK).2.2.2.2.2.2.1 v
  have hN : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card ka ^ v.deg := by
    have e := congrArg (fun V : ValuationSubring K => Nat.card (IsLocalRing.ResidueField V)) hw
    rw [e]; exact hB.2
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  have : Finite (IsLocalRing.ResidueField (HE.below w)) :=
    Nat.finite_of_card_ne_zero (by rw [hN]; positivity)
  obtain ⟨g, -, hg⟩ := exists_frobenius_algClosure_pow_card w (f / v.deg)
  have hpow : Nat.card (IsLocalRing.ResidueField (HE.below w)) ^ (f / v.deg) = Nat.card ka ^ f := by
    rw [hN, ← pow_mul, Nat.mul_div_cancel' hd]
  rw [hpow] at hg
  refine ⟨g, ?_, hg⟩
  rw [hCE.2 g]
  intro c hc
  set Q := Nat.card ka ^ f with hQdef
  have hQ : 2 ≤ Q := by
    calc 2 ≤ Nat.card ka := hq2
      _ ≤ Nat.card ka ^ f := Nat.le_self_pow hf.ne' _
  have hcw : c ∈ w := mem_valuationSubring_of_pow_eq_self₅ w Q hQ c hc
  have hgc : (g c) ^ Q = g c := by rw [← map_pow, hc]
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hQp : Q = p ^ ((k : ℕ) * f) := by
    rw [hQdef, Nat.card_eq_fintype_card, hk, ← pow_mul]
  have he : (g c - c) ^ Q = g c - c := by
    rw [hQp, sub_pow_char_pow, ← hQp, hgc, hc]
  have hlt : w.valuation (g c - c) < 1 := by
    have := hg c hcw
    rwa [hc] at this
  by_contra hne
  have := valuation_eq_one_of_pow_eq_self₃ w Q hQ (g c - c) he (sub_ne_zero.2 hne)
  exact absurd this hlt.ne

theorem deg_eq_one_of_frobenius_mem_fixingSubgroup {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K)) (ka1 : Type)
    [Field ka1] [Finite ka1] [Algebra ka1 K1] (hK1 : B.IsFunField ka1 K1)
    (w : ValuationSubring (HE.Cl K)) (x1 : B.HPlace ka1 K1)
    (hx1 : x1.1 = w.comap (K1.val : K1 →+* HE.Cl K)) (g : HE.GK K) (hg1 : g ∈ K1.fixingSubgroup)
    (Q : ℕ) (hQ : 2 ≤ Q) (hQ1 : Q ≤ Nat.card ka1)
    (hg : ∀ a ∈ w, w.valuation (g a - a ^ Q) < 1) : x1.deg = 1 := by
  have hB1 := (base_holds ka1 K1 hK1).2.2.2.2.2.2.1 x1
  obtain ⟨V, hVc, hVt⟩ := x1
  simp only at hx1
  subst hx1
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg1
  have hres : ∀ a ∈ w.comap (K1.val : K1 →+* HE.Cl K),
      (w.comap (K1.val : K1 →+* HE.Cl K)).valuation (a ^ Q - a) < 1 := by
    intro a ha
    rw [valuation_comap_val_lt_one_iff]
    have h1 := hg (a : HE.Cl K) ha
    rw [hg1 _ a.2] at h1
    have e2 : ((a ^ Q - a : K1) : HE.Cl K) = (a : HE.Cl K) ^ Q - a := by
      push_cast; rfl
    rw [e2, Valuation.map_sub_swap]
    exact h1
  obtain ⟨-, hcard⟩ := finite_and_card_le_of_forall_pow_eq_self
    (k := IsLocalRing.ResidueField (w.comap (K1.val : K1 →+* HE.Cl K))) Q hQ
    (residueField_pow_eq_self_of_valuation_lt_one _ _ hres)
  have hq1 : 2 ≤ Nat.card ka1 := Finite.one_lt_card
  have hc : Nat.card ka1 ^ B.HPlace.deg (⟨_, hVc, hVt⟩ : B.HPlace ka1 K1) ≤ Nat.card ka1 := by
    rw [← hB1.2]; exact hcard.trans hQ1
  by_contra hne
  have h2 : 2 ≤ B.HPlace.deg (⟨_, hVc, hVt⟩ : B.HPlace ka1 K1) := by have := hB1.1; omega
  have : Nat.card ka1 ^ 2 ≤ Nat.card ka1 ^ B.HPlace.deg (⟨_, hVc, hVt⟩ : B.HPlace ka1 K1) :=
    Nat.pow_le_pow_right (by omega) h2
  nlinarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
