import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.NonzeroTrace
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOrbitPeriodicity

open B V Function

theorem periodic_of_finite {α : Type*} {f : α → α} (hf : Injective f) {S : Set α} (hS : S.Finite)
    (hfS : ∀ y ∈ S, f y ∈ S) {x : α} (hx : x ∈ S) : x ∈ periodicPts f := by
  have hmem : ∀ n : ℕ, f^[n] x ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [iterate_succ_apply']; exact hfS _ ih
  obtain ⟨m, n, hmn, he⟩ := hS.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨n - m, by omega, ?_⟩
  have h1 : f^[m] (f^[n - m] x) = f^[m] x := by
    rw [← iterate_add_apply, show m + (n - m) = n by omega]; exact he.symm
  exact (hf.iterate m) h1

structure FrobeniusTwistData₂ (kb F : Type) [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] where
  s : ConstantPreservingAut₃ kb F
  Q : ℕ
  hQ2 : 2 ≤ Q
  hQ0 : (Q : kb) = 0
  frob : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q
  add_pow_frobenius : ∀ a b : kb, (a + b) ^ Q = a ^ Q + b ^ Q
  fin : IsFunField kb F
  g : ℕ
  gen : IsGenus kb F g
  T : Finset (HPlace kb F)
  Tst : ∀ V, HPlace.push s V ∈ T ↔ V ∈ T
  orbit_finite₂ : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite
  W0 : HPlace kb F
  hW0 : W0 ∈ T

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

namespace FrobeniusTwistData₂

theorem iter_mem (i : ℕ) {W : HPlace kb F} (hW : W ∈ X.T) : (HPlace.push X.s)^[i] W ∈ X.T := by
  induction i with
  | zero => simpa using hW
  | succ i ih => rw [iterate_succ_apply']; exact (X.Tst _).2 ih

theorem T_periodic {W : HPlace kb F} (hW : W ∈ X.T) : W ∈ periodicPts (HPlace.push X.s) :=
  periodic_of_finite (HPlace.push_injective X.s) X.T.finite_toSet (fun y hy => (X.Tst y).2 hy) hW

def d : ℕ := minimalPeriod (HPlace.push X.s) X.W0

def CommonPeriod : ℕ := ∏ W ∈ X.T, minimalPeriod (HPlace.push X.s) W

theorem d_pos : 0 < X.d := minimalPeriod_pos_of_mem_periodicPts (X.T_periodic X.hW0)

theorem PT_pos : 0 < X.CommonPeriod :=
  Finset.prod_pos fun W hW => minimalPeriod_pos_of_mem_periodicPts (X.T_periodic hW)

theorem iter_PT {W : HPlace kb F} (hW : W ∈ X.T) (k : ℕ) :
    (HPlace.push X.s)^[k * X.CommonPeriod] W = W := by
  have hdvd : minimalPeriod (HPlace.push X.s) W ∣ k * X.CommonPeriod :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hW) k
  exact (isPeriodicPt_iff_minimalPeriod_dvd.2 hdvd)

theorem d_dvd_PT : X.d ∣ X.CommonPeriod := Finset.dvd_prod_of_mem _ X.hW0

theorem pow_fix {c : kb} (hc : c ^ X.Q = c) (j : ℕ) : c ^ (X.Q ^ j) = c := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hc]

theorem add_pow_Q_pow (a b : kb) (j : ℕ) : (a + b) ^ (X.Q ^ j) = a ^ (X.Q ^ j) + b ^ (X.Q ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, X.add_pow_frobenius]

theorem iter_fix_of {x : F} {M : ℕ} (hx : (⇑X.s.σ)^[M] x = x) (k : ℕ) :
    (⇑X.s.σ)^[M * k] x = x := by
  rw [iterate_mul]; exact iterate_fixed hx k

theorem pow_fix_d {c : kb} {e : ℕ} (hc : c ^ (X.Q ^ e) = c) (k : ℕ) :
    c ^ (X.Q ^ (e * k)) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

theorem sum_pow {ι : Type*} (S : Finset ι) (f : ι → kb) (j : ℕ) :
    (∑ i ∈ S, f i) ^ (X.Q ^ j) = ∑ i ∈ S, f i ^ (X.Q ^ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := X.hQ2
    simp [zero_pow (pow_pos (show 0 < X.Q by omega) j).ne']
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, X.add_pow_Q_pow, ih]

theorem inL_iterate_of_push_eq {D : HDiv kb F} (hD : HDiv.push X.s D = D) {f : F} (hf : InL D f) (j : ℕ) :
    InL D ((⇑X.s.σ)^[j] f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iterate_succ_apply']
    have := PadicSections.O.inL_push_map X.s ih
    rwa [hD] at this

theorem inL_const_mul {D : HDiv kb F} {f : F} (hf : InL D f) (c : kb) :
    InL D (algebraMap kb F c * f) := by
  have := (LSp D).smul_mem c ((K.mem_riemannRochSpace_iff_inL₇ D f).2 hf)
  rw [Algebra.smul_def] at this
  exact (K.mem_riemannRochSpace_iff_inL₇ D _).1 this

theorem inL_sum {D : HDiv kb F} {ι : Type*} (S : Finset ι) (f : ι → F) (hf : ∀ i ∈ S, InL D (f i)) :
    InL D (∑ i ∈ S, f i) :=
  (K.mem_riemannRochSpace_iff_inL₇ D _).1 (Submodule.sum_mem _ fun i hi => (K.mem_riemannRochSpace_iff_inL₇ D _).2 (hf i hi))

theorem term_val {h : F} (hv : HPlace kb F → kb) (hval : ∀ V ∈ X.T, IsValueAtPlace V h (hv V))
    {M j : ℕ} (hj : j < M) {W : HPlace kb F} (hWT : W ∈ X.T) (hW : (HPlace.push X.s)^[M] W = W)
    (β : kb) :
    IsValueAtPlace W (algebraMap kb F β * (⇑X.s.σ)^[j] h)
      (β * hv ((HPlace.push X.s)^[M - j] W) ^ (X.Q ^ j)) := by
  have h1 := ResidueValueDivisor.isVal_push_iterate_pow X.s X.frob j (hval _ (X.iter_mem (M - j) hWT))
  rw [← iterate_add_apply, show j + (M - j) = M by omega, hW] at h1
  exact ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap W β) h1

end FrobeniusTwistData₂

end FiniteOrbitPeriodicity
end G
end PadicSections
