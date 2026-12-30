import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.SeparatingFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.NonzeroTrace
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteFixedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace IteratedFixedPowers

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem sum_shift {R : Type} [AddCommGroup R] (g : ℕ → R) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have e1 := Finset.sum_range_succ' g n
  have e2 := Finset.sum_range_succ g n
  rw [h] at e2
  have := e1.symm.trans e2
  exact add_right_cancel this

theorem sum_range_mul {R : Type} [AddCommMonoid R] (f : ℕ → R) (e m : ℕ) :
    ∑ j ∈ Finset.range (e * m), f j = ∑ l ∈ Finset.range m, ∑ t ∈ Finset.range e, f (e * l + t) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem iter_add (σ : F ≃+* F) (j : ℕ) (x y : F) :
    (⇑σ)^[j] (x + y) = (⇑σ)^[j] x + (⇑σ)^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

theorem frob_add (s : ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (x y : kb) :
    (x + y) ^ Q = x ^ Q + y ^ Q := by
  apply (algebraMap kb F).injective
  rw [map_add, map_pow, map_pow, map_pow, ← hs, ← hs, ← hs, map_add, map_add]

def constantFrobeniusRingHom (s : ConstantPreservingAut₃ kb F) {Q : ℕ} (hQ : 1 ≤ Q)
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) : kb →+* kb where
  toFun x := x ^ Q
  map_one' := one_pow Q
  map_mul' x y := mul_pow x y Q
  map_zero' := zero_pow (by omega)
  map_add' := frob_add s hs

theorem pow_sum (s : ConstantPreservingAut₃ kb F) {Q : ℕ} (hQ : 1 ≤ Q)
    (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) {ι : Type} (A : Finset ι)
    (f : ι → kb) (j : ℕ) : (∑ i ∈ A, f i) ^ (Q ^ j) = ∑ i ∈ A, f i ^ (Q ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih]
    have := map_sum (constantFrobeniusRingHom s hQ hs) (fun i => f i ^ (Q ^ j)) A
    simp only [constantFrobeniusRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [this]
    simp only [← pow_mul]

theorem pow_pow_mul_eq_self₂ {x : kb} {Q e : ℕ} (h : x ^ (Q ^ e) = x) (i : ℕ) : x ^ (Q ^ (e * i)) = x := by
  rw [pow_mul]; exact pow_pow_eq_self_of_pow_eq_self h i

theorem push_iter_inv (s : ConstantPreservingAut₃ kb F) (j : ℕ) (X : HPlace kb F) :
    (HPlace.push s)^[j] ((HPlace.push s.inv)^[j] X) = X := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', HPlace.push_inv, ih]

theorem mem_T_inv (s : ConstantPreservingAut₃ kb F) {T : Set (HPlace kb F)} (hT : ∀ W, HPlace.push s W ∈ T ↔ W ∈ T)
    (j : ℕ) (X : HPlace kb F) : (HPlace.push s.inv)^[j] X ∈ T ↔ X ∈ T := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← hT, HPlace.push_inv, ih]

theorem push_nonneg (s : ConstantPreservingAut₃ kb F) {X : HDiv kb F} (hX : 0 ≤ X) : 0 ≤ HDiv.push s X := by
  intro W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply]; exact hX V

theorem map_mem_LSp_of_push_eq [IsAlgClosed kb] (hF : IsFunField kb F) (s : ConstantPreservingAut₃ kb F) {D0 : HDiv kb F}
    (hD0 : HDiv.push s D0 = D0) {f : F} (hf : f ∈ LSp D0) : s.σ f ∈ LSp D0 := by
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := CBaseT_base kb F hF
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact (LSp D0).zero_mem
  obtain ⟨P, hP⟩ := hdiv f h0
  have h1 := le_of_InL hu hP (inL_of_mem_LSp₂ hf)
  have h2 := push_nonneg s h1
  rw [map_add, hD0] at h2
  exact mem_of_InL (InL_of_le (isDivOf_push₆ s hP) h2)

theorem iterate_mem_riemannRochSpace [IsAlgClosed kb] (hF : IsFunField kb F) (s : ConstantPreservingAut₃ kb F) {D0 : HDiv kb F}
    (hD0 : HDiv.push s D0 = D0) (j : ℕ) {f : F} (hf : f ∈ LSp D0) : (⇑s.σ)^[j] f ∈ LSp D0 := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact map_mem_LSp_of_push_eq hF s hD0 ih

end IteratedFixedPowers
end G
end PadicSections

namespace PadicSections
namespace G
namespace IteratedFixedPowers

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem iter_fix_mul (σ : F ≃+* F) {x : F} {M : ℕ} (h : (⇑σ)^[M] x = x) (e : ℕ) :
    (⇑σ)^[e * M] x = x := by
  rw [mul_comm]
  exact (Function.IsPeriodicPt.mul_const h e)

theorem psi_exists [IsAlgClosed kb] (hF : IsFunField kb F) (s : ConstantPreservingAut₃ kb F) {Q : ℕ} (hQ2 : 2 ≤ Q)
    (hQ0 : (Q : kb) = 0) (hs : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q)
    {T : Set (HPlace kb F)} (hT : ∀ W, HPlace.push s W ∈ T ↔ W ∈ T) {W0 : HPlace kb F}
    (hW0 : W0 ∈ T) (hW0p : W0 ∈ Function.periodicPts (HPlace.push s)) {D0 : HDiv kb F}
    (hD0 : HDiv.push s D0 = D0) {h : F} (hh : InL D0 h) (hh1 : IsValueAtPlace W0 h 1)
    (hh0 : ∀ W ∈ T, W ≠ W0 → IsValueAtPlace W h 0) {M : ℕ} (hM : 1 ≤ M)
    (hhM : (⇑s.σ)^[M] h = h) :
    ∃ ψ : kb → F,
      (∀ c : kb, c ^ (Q ^ Function.minimalPeriod (HPlace.push s) W0) = c → s.σ (ψ c) = ψ c) ∧
      (∀ c : kb, ψ c ∈ LSp D0) ∧
      (∀ c : kb, c ^ (Q ^ Function.minimalPeriod (HPlace.push s) W0) = c →
        IsValueAtPlace W0 (ψ c) c) ∧
      (∀ c : kb, ∀ W ∈ T, (∀ i : ℕ, (HPlace.push s)^[i] W0 ≠ W) → IsValueAtPlace W (ψ c) 0) ∧
      (∀ c c' : kb, ψ (c + c') = ψ c + ψ c') ∧
      (∀ a c : kb, a ^ Q = a → ψ (a * c) = algebraMap kb F a * ψ c) := by
  classical
  set e := Function.minimalPeriod (HPlace.push s) W0 with he
  have he1 : 1 ≤ e := Function.minimalPeriod_pos_of_mem_periodicPts hW0p
  obtain ⟨a0, ha0, htr⟩ := FiniteFieldGeneratorNonzeroTrace.trace_ne_exists Q hQ2 hQ0 e M he1 hM
  set tr := ∑ i ∈ Finset.range M, a0 ^ (Q ^ (e * i)) with htrdef
  have htrfix : tr ^ (Q ^ e) = tr := by
    rw [htrdef, pow_sum s (by omega) hs]
    simp only [← pow_mul, ← pow_add]
    have := sum_shift (fun i => a0 ^ (Q ^ (e * i))) M (by simp only [mul_zero, pow_zero, pow_one]; exact ha0)
    simp only [Nat.mul_succ] at this
    rw [← this]
  set a1 := a0 * tr⁻¹ with ha1
  have hnorm : ∑ i ∈ Finset.range M, a1 ^ (Q ^ (e * i)) = 1 := by
    simp only [ha1, mul_pow, inv_pow, pow_pow_mul_eq_self₂ htrfix]
    rw [← Finset.sum_mul, ← htrdef, mul_inv_cancel₀ htr]
  have hfrobPowFixed : a1 ^ (Q ^ (e * M)) = a1 := by
    rw [ha1, mul_pow, inv_pow, pow_pow_mul_eq_self₂ htrfix, ha0]
  let Y : kb → F := fun c => algebraMap kb F (c * a1) * h
  let ψ : kb → F := fun c => ∑ j ∈ Finset.range (e * M), (⇑s.σ)^[j] (Y c)
  have hY : ∀ c, ∀ X ∈ T, IsValueAtPlace X (Y c) (if X = W0 then c * a1 else 0) := by
    intro c X hX
    by_cases hXW : X = W0
    · subst hXW
      rw [if_pos rfl]
      have := ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap X (c * a1)) hh1
      rw [mul_one] at this
      exact this
    · rw [if_neg hXW]
      have := ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap X (c * a1)) (hh0 X hX hXW)
      rw [mul_zero] at this
      exact this
  have hYj : ∀ c (j : ℕ) (X : HPlace kb F), X ∈ T →
      IsValueAtPlace X ((⇑s.σ)^[j] (Y c))
        ((if (HPlace.push s.inv)^[j] X = W0 then c * a1 else 0) ^ (Q ^ j)) := by
    intro c j X hX
    have h1 := ResidueValueDivisor.isVal_push_iterate_pow s hs j (hY c _ ((mem_T_inv s hT j X).2 hX))
    rwa [push_iter_inv] at h1
  have hinvW0 : ∀ j : ℕ, (HPlace.push s.inv)^[j] W0 = W0 ↔ e ∣ j := by
    intro j
    rw [he, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    constructor
    · intro h1
      have := push_iter_inv s j W0
      rw [h1] at this
      exact this
    · intro h1
      have := push_iter_inv s j W0
      exact ((HPlace.push_injective s).iterate j) (this.trans h1.eq.symm)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hper : (⇑s.σ)^[e * M] (Y c) = Y c := by
      simp only [Y]
      rw [ResidueValueDivisor.iter_const_mul s hs, iter_fix_mul s.σ hhM e, mul_pow, hfrobPowFixed, pow_pow_mul_eq_self₂ hc]
    simp only [ψ]
    rw [map_sum]
    have := sum_shift (fun j => (⇑s.σ)^[j] (Y c)) (e * M) hper
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.iterate_succ_apply']
  · intro c
    refine Submodule.sum_mem _ fun j _ => iterate_mem_riemannRochSpace hF s hD0 j ?_
    have : Y c = (c * a1) • h := (Algebra.smul_def _ _).symm
    rw [this]
    exact Submodule.smul_mem _ _ (mem_of_InL hh)
  · intro c hc
    have h1 := ResidueValueDivisor.isValue_sum (Finset.range (e * M)) (fun j => (⇑s.σ)^[j] (Y c))
      (fun j => (if (HPlace.push s.inv)^[j] W0 = W0 then c * a1 else 0) ^ (Q ^ j))
      (fun j _ => hYj c j W0 hW0)
    convert h1 using 1
    rw [sum_range_mul]
    have hinner : ∀ l ∈ Finset.range M, ∑ t ∈ Finset.range e,
        (if (HPlace.push s.inv)^[e * l + t] W0 = W0 then c * a1 else 0) ^ (Q ^ (e * l + t)) =
        c * a1 ^ (Q ^ (e * l)) := by
      intro l _
      rw [Finset.sum_eq_single 0]
      · rw [add_zero, if_pos ((hinvW0 _).2 (Dvd.intro l rfl)), mul_pow, pow_pow_mul_eq_self₂ hc]
      · intro t ht ht0
        have hnd : ¬ e ∣ e * l + t := by
          intro hd
          have := (Nat.dvd_add_right (Dvd.intro l rfl)).1 hd
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) this
          simp at ht; omega
        rw [if_neg (fun h' => hnd ((hinvW0 _).1 h')), zero_pow (by positivity)]
      · intro h0; simp at h0; omega
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hnorm, mul_one]
  · intro c W hW hoff
    have h1 := ResidueValueDivisor.isValue_sum (Finset.range (e * M)) (fun j => (⇑s.σ)^[j] (Y c))
      (fun j => (if (HPlace.push s.inv)^[j] W = W0 then c * a1 else 0) ^ (Q ^ j))
      (fun j _ => hYj c j W hW)
    convert h1 using 1
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (HPlace.push s.inv)^[j] W ≠ W0 := by
      intro h'
      apply hoff j
      rw [← h', push_iter_inv]
    rw [if_neg hne, zero_pow (by positivity)]
  · intro c c'
    simp only [ψ, Y]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← iter_add, add_mul, map_add, add_mul]
  · intro a c ha
    simp only [ψ, Y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : algebraMap kb F (a * c * a1) * h = algebraMap kb F a * (algebraMap kb F (c * a1) * h) := by
      simp only [map_mul]; ring
    rw [e1, ResidueValueDivisor.iter_const_mul s hs, pow_pow_eq_self_of_pow_eq_self ha]

end IteratedFixedPowers
end G
end PadicSections
