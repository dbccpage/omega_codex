import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements

namespace PadicSections
namespace G
namespace ZetaOrbitEulerFactor

open PowerSeries HR
open Classical

noncomputable def nA {K : Type} [Field K] (A : Multiset Kˣ) : K →₀ ℤ :=
  Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) (Multiset.toFinsupp (A.map (fun a : Kˣ => (a : K))))

theorem nA_multiset_cons {K : Type} [Field K] (a : Kˣ) (s : Multiset Kˣ) :
    nA (a ::ₘ s) = Finsupp.single (a : K) 1 + nA s := by
  unfold nA
  rw [Multiset.map_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Finsupp.mapRange_add (fun x y => by push_cast; ring), Multiset.toFinsupp_singleton,
    Finsupp.mapRange_single]
  simp

theorem euler_nA_eq_inv_prod_oneSubU {K : Type} [Field K] (A : Multiset Kˣ) :
    EulerProductSignedSet.euler (nA A) = ((A.map (fun a : Kˣ => EulerProductSignedSet.oneSubU (a : K))).prod)⁻¹ := by
  induction A using Multiset.induction_on with
  | empty => simp [nA, EulerProductSignedSet.euler]
  | cons a s ih =>
    rw [nA_multiset_cons, EulerProductSignedSet.euler, Finsupp.prod_add_index' (fun _ => by simp)
      (fun _ m1 m2 => by rw [neg_add, zpow_add]), Finsupp.prod_single_index (by simp),
      ← EulerProductSignedSet.euler, ih, Multiset.map_cons, Multiset.prod_cons, mul_inv, zpow_neg, zpow_one]

theorem euler_nA_mul_prod_eq_one {K : Type} [Field K] (A : Multiset Kˣ) :
    ((EulerProductSignedSet.euler (nA A) : (PowerSeries K)ˣ) : PowerSeries K) *
      (A.map (fun a : Kˣ => (1 - C (a : K) * X : PowerSeries K))).prod = 1 := by
  rw [euler_nA_eq_inv_prod_oneSubU]
  have h : (A.map (fun a : Kˣ => (1 - C (a : K) * X : PowerSeries K))).prod =
      (((A.map (fun a : Kˣ => EulerProductSignedSet.oneSubU (a : K))).prod : (PowerSeries K)ˣ) : PowerSeries K) := by
    rw [← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
    rfl
  rw [h, Units.inv_mul]


theorem zeta_orbit (hZA : WeightZetaRules) {K Z : Type} [Field K] (ph : Equiv.Perm Z)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : Z → K) (y : Z)
    (hf : 0 < Function.minimalPeriod ph y) (hw : ∀ x, (¬ ∃ i : ℕ, (ph ^ i) y = x) → w x = 0) :
    weightedOrbitZeta ph w * (1 - C (∏ i ∈ Finset.range (Function.minimalPeriod ph y), w ((ph ^ i) y)) *
      X ^ (Function.minimalPeriod ph y)) = 1 := by
  set f := Function.minimalPeriod ph y with hfdef
  set c := ∏ i ∈ Finset.range f, w ((ph ^ i) y) with hcdef
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := hZA K Z ph hfin
  have hco := h4 w Z ph id y f rfl hf (fun _ => rfl) (by simpa using hw)
  have hfin' : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑((ph ^ f) ^ j)).Finite := by
    intro j hj
    rw [← pow_mul]
    exact hfin _ (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hf.ne' (by omega)))
  obtain ⟨-, -, -, -, -, h6, -, -⟩ := hZA K Z (ph ^ f) hfin'
  have hyf : (ph ^ f) y = y := by
    rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod ph y
  have e6 := h6 Unit 1 (fun _ => y)
    (fun x => if id x = y then ∏ i ∈ Finset.range f, w ((ph ^ i) x) else 0)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hyf.symm)
    (fun x hx => by
      have : x ≠ y := fun h => hx ⟨(), h.symm⟩
      simp [this])
  have hcomp : ((fun x => if id x = y then ∏ i ∈ Finset.range f, w ((ph ^ i) x) else 0) ∘
      (fun _ : Unit => y)) = fun x : Unit => c * (fun _ : Unit => (1 : K)) x := by
    funext x; simp [hcdef]
  rw [hcomp] at e6
  obtain ⟨u1, u2, -, -, -, -, -, -⟩ := hZA K Unit 1 (fun _ _ => Set.toFinite _)
  have hU2 := u2 Set.univ 1 le_rfl (Set.toFinite _) Set.univ_nonempty (by simp)
    (fun a _ b _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => by simp)
  rw [Set.indicator_univ, pow_one] at hU2
  have hne : (1 - X : PowerSeries K) ≠ 0 := fun h => by
    have := congrArg (coeff 0) h
    simp at this
  have hZ1 : weightedOrbitZeta (1 : Equiv.Perm Unit) (1 : Unit → K) = mk 1 :=
    mul_right_cancel₀ hne (hU2.trans (mk_one_mul_one_sub_eq_one K).symm)
  have hc : ∀ m : ℕ, coeff (f * m) (weightedOrbitZeta ph w) = c ^ m := by
    intro m
    rw [(hco m).1, e6, u1, coeff_rescale]
    have : (fun _ : Unit => (1 : K)) = (1 : Unit → K) := rfl
    rw [this, hZ1, coeff_mk, Pi.one_apply, mul_one]
  have hz : ∀ n : ℕ, ¬ f ∣ n → coeff n (weightedOrbitZeta ph w) = 0 := fun n h => (hco n).2 h
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_one]
  by_cases hd : f ∣ n
  · obtain ⟨m, rfl⟩ := hd
    cases m with
    | zero =>
      have h0 := hc 0
      rw [mul_zero, pow_zero] at h0
      rw [mul_zero, h0, if_neg (by omega), if_pos rfl, sub_zero]
    | succ m =>
      rw [if_pos (by nlinarith), if_neg (by positivity), show f * (m + 1) - f = f * m by
        rw [Nat.mul_succ, Nat.add_sub_cancel], hc, hc, pow_succ, sub_self]
  · rw [hz n hd, if_neg (fun h : n = 0 => hd (h ▸ dvd_zero f))]
    split_ifs with hle
    · rw [hz (n - f) (fun h => hd (by
        have := Nat.dvd_add h (dvd_refl f); rwa [Nat.sub_add_cancel hle] at this)), zero_mul,
        sub_zero]
    · simp

end ZetaOrbitEulerFactor
end G
end PadicSections
