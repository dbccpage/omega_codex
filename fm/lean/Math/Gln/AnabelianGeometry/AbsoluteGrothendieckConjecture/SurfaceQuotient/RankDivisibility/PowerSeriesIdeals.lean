import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.CharP.Lemmas

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries
noncomputable section

section
variable {k : Type} [CommRing k] {σ : Type} [DecidableEq σ]

def constVarPowIdeal (a : k) (e : ℕ) (T : Finset σ) : Ideal (MvPowerSeries σ k) :=
  Ideal.span ({C a} ∪ (fun i : σ => (X i : MvPowerSeries σ k) ^ e) '' T)

theorem C_mem_constVarPowIdeal (a : k) (e : ℕ) (T : Finset σ) : C a ∈ constVarPowIdeal a e T := Ideal.subset_span (Or.inl rfl)

theorem X_pow_mem_constVarPowIdeal (a : k) (e : ℕ) {T : Finset σ} {i : σ} (hi : i ∈ T) : X i ^ e ∈ constVarPowIdeal a e T :=
  Ideal.subset_span (Or.inr ⟨i, hi, rfl⟩)

theorem mem_constVarPowIdeal_iff (a : k) (e : ℕ) (T : Finset σ) (f : MvPowerSeries σ k) :
    f ∈ constVarPowIdeal a e T ↔ ∀ d : σ →₀ ℕ, (∀ i ∈ T, d i < e) → a ∣ coeff d f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      intro d hd
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · rw [coeff_C]
        split_ifs
        · exact dvd_rfl
        · exact dvd_zero a
      · rw [X_pow_dvd_iff.1 dvd_rfl d (hd i hi)]
        exact dvd_zero a
    | zero => intro d _; exact dvd_zero a
    | add x y _ _ hx hy => intro d hd; rw [map_add]; exact dvd_add (hx d hd) (hy d hd)
    | smul c x _ hx =>
      intro d hd
      rw [smul_eq_mul, coeff_mul]
      refine Finset.dvd_sum fun q hq => Dvd.dvd.mul_left (hx q.2 fun i hi => lt_of_le_of_lt ?_ (hd i hi)) _
      rw [← Finset.mem_antidiagonal.1 hq, Finsupp.add_apply]
      exact Nat.le_add_left _ _
  · induction T using Finset.induction_on generalizing f with
    | empty =>
      intro h
      choose g hg using fun d : σ →₀ ℕ => h d (by simp)
      have e1 : f = C a * (show MvPowerSeries σ k from g) := MvPowerSeries.ext fun d => by
        rw [coeff_C_mul, hg]
        rfl
      rw [e1]
      exact Ideal.mul_mem_right _ _ (C_mem_constVarPowIdeal a e ∅)
    | insert i T _ ih =>
      intro h
      let f1 : MvPowerSeries σ k := fun d => if d i < e then coeff d f else 0
      have c1 : ∀ d : σ →₀ ℕ, coeff d f1 = if d i < e then coeff d f else 0 := fun _ => rfl
      have h1 : f1 ∈ constVarPowIdeal a e T := ih f1 fun d hd => by
        rw [c1]
        split_ifs with hi
        · exact h d fun j hj => (Finset.mem_insert.1 hj).elim (fun e2 => e2 ▸ hi) (hd j)
        · exact dvd_zero a
      obtain ⟨g, hg⟩ : (X i : MvPowerSeries σ k) ^ e ∣ f - f1 := X_pow_dvd_iff.2 fun d hd => by
        rw [map_sub, c1, if_pos hd, sub_self]
      rw [← sub_add_cancel f f1, hg]
      refine add_mem (Ideal.mul_mem_right _ _ (X_pow_mem_constVarPowIdeal a e (Finset.mem_insert_self i T))) ?_
      refine Ideal.span_mono (Set.union_subset_union_right _ (Set.image_mono ?_)) h1
      exact Finset.coe_subset.2 (Finset.subset_insert i T)

theorem mem_constVarPowIdeal_of_X_mul_mem (a : k) (T : Finset σ) {i : σ} (hi : i ∉ T) (f : MvPowerSeries σ k) (h : X i * f ∈ constVarPowIdeal a 1 T) :
    f ∈ constVarPowIdeal a 1 T := by
  rw [mem_constVarPowIdeal_iff] at h ⊢
  intro d hd
  have h1 := h (Finsupp.single i 1 + d) fun j hj => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun e : j = i => hi (e ▸ hj)), zero_add]
    exact hd j hj
  rwa [X_def, coeff_add_monomial_mul, one_mul] at h1

theorem pow_prime_mem_constVarPowIdeal {p : ℕ} (hp : p.Prime) (T : Finset σ) {y : MvPowerSeries σ k} (hy : y ∈ constVarPowIdeal (p : k) 1 T) :
    y ^ p ∈ constVarPowIdeal (p : k) p T := by
  have h0 : (p : MvPowerSeries σ k) ∈ constVarPowIdeal (p : k) p T := map_natCast (C (σ := σ) (R := k)) p ▸ C_mem_constVarPowIdeal _ p T
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · exact Ideal.pow_mem_of_mem _ (C_mem_constVarPowIdeal _ p T) p hp.pos
    · simp only [pow_one]
      exact X_pow_mem_constVarPowIdeal _ p hi
  | zero => rw [zero_pow hp.ne_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x y
    rw [hr, mul_assoc, mul_assoc]
    exact add_mem (add_mem hx hy) (Ideal.mul_mem_right _ _ h0)
  | smul c x _ hx => rw [smul_eq_mul, mul_pow]; exact Ideal.mul_mem_left _ _ hx
end

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem padicInt_toZMod_eq_zero_iff_dvd (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem mem_constVarPowIdeal_one_iff (f : MvPowerSeries (Fin h) ℤ_[p]) :
    f ∈ constVarPowIdeal (p : ℤ_[p]) 1 Finset.univ ↔ (p : ℤ_[p]) ∣ constantCoeff f := by
  rw [mem_constVarPowIdeal_iff]
  refine ⟨fun H => H 0 (by simp), fun H d hd => ?_⟩
  obtain rfl : d = 0 := Finsupp.ext fun i => Nat.lt_one_iff.1 (hd i (Finset.mem_univ i))
  exact H

theorem constVarPowIdeal_one_eq_maximalIdeal : constVarPowIdeal (p : ℤ_[p]) 1 Finset.univ = IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) ℤ_[p]) := by
  ext f
  rw [mem_constVarPowIdeal_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, ← mem_nonunits_iff,
    ← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem card_quotient_constVarPowIdeal (e : ℕ) :
    Nat.card (MvPowerSeries (Fin h) ℤ_[p] ⧸ constVarPowIdeal (p : ℤ_[p]) e Finset.univ) = p ^ e ^ h := by
  let ψ : MvPowerSeries (Fin h) ℤ_[p] →+ ((Fin h → Fin e) → ZMod p) :=
    AddMonoidHom.mk' (fun f c => PadicInt.toZMod (coeff (Finsupp.equivFunOnFinite.symm fun j => (c j : ℕ)) f))
      fun a b => funext fun c => by simp only [map_add, Pi.add_apply]
  have hk : ψ.ker = (constVarPowIdeal (p : ℤ_[p]) e Finset.univ).toAddSubgroup := by
    ext f
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, mem_constVarPowIdeal_iff]
    constructor
    · intro H d hd
      have h1 := (padicInt_toZMod_eq_zero_iff_dvd _).1 (congrFun H fun j => ⟨d j, hd j (Finset.mem_univ j)⟩)
      rwa [show (Finsupp.equivFunOnFinite.symm fun j => d j) = d from Finsupp.equivFunOnFinite.symm_apply_apply d] at h1
    · intro H
      exact funext fun c => (padicInt_toZMod_eq_zero_iff_dvd _).2 (H _ fun j _ => (c j).2)
  have hs : Function.Surjective ψ := fun a => by
    refine ⟨fun d => if hd : ∀ j : Fin h, d j < e then ((a fun j => ⟨d j, hd j⟩).val : ℤ_[p]) else 0,
      funext fun c => ?_⟩
    have hd : ∀ j : Fin h, (Finsupp.equivFunOnFinite.symm fun j => (c j : ℕ)) j < e := fun j => (c j).2
    change PadicInt.toZMod (dite _ _ _) = a c
    rw [dif_pos hd, map_natCast, ZMod.natCast_zmod_val]
    rfl
  have h1 := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hs).toEquiv
  rw [hk, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin] at h1
  exact h1

theorem padicMvPowerSeries_prime_ne_zero : (p : MvPowerSeries (Fin h) ℤ_[p]) ≠ 0 := fun H => by
  have h1 := congrArg constantCoeff H
  rw [map_natCast, map_zero] at h1
  exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h1)

theorem padicMvPowerSeries_prime_natCast : Prime (p : MvPowerSeries (Fin h) ℤ_[p]) := by
  haveI : IsDomain (MvPowerSeries (Fin h) (ZMod p)) := NoZeroDivisors.to_isDomain _
  rw [← Ideal.span_singleton_prime padicMvPowerSeries_prime_ne_zero]
  have e : Ideal.span {(p : MvPowerSeries (Fin h) ℤ_[p])} =
      RingHom.ker (MvPowerSeries.map (σ := Fin h) (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) := by
    have e1 : Ideal.span {(p : MvPowerSeries (Fin h) ℤ_[p])} = constVarPowIdeal (p : ℤ_[p]) 1 ∅ := by simp [constVarPowIdeal]
    ext f
    rw [e1, mem_constVarPowIdeal_iff, RingHom.mem_ker, MvPowerSeries.ext_iff]
    simp [padicInt_toZMod_eq_zero_iff_dvd]
  rw [e]
  exact RingHom.ker_isPrime _

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
