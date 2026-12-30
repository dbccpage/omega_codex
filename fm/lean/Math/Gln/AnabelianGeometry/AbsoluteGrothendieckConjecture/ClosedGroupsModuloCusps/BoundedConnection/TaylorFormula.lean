import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Normed.Field.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
open Polynomial Finset

theorem taylor_aeval_add_eq_sum_hasseDeriv_of_commute {k S : Type} [CommRing k] [Ring S] [Algebra k S] (u v : S) (huv : Commute u v) (P : k[X])
    (N : ℕ) (hN : P.natDegree < N) :
    aeval (u + v) P = ∑ j ∈ range N, u ^ j * aeval v (hasseDeriv j P) := by
  conv_lhs => rw [P.as_sum_range' N hN]
  conv_rhs => rw [P.as_sum_range' N hN]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : range (i + 1) ⊆ range N := Finset.range_subset_range.2 (Finset.mem_range.1 hi)
  rw [← Finset.sum_subset hi', aeval_monomial, huv.add_pow, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_monomial, aeval_monomial, map_mul, map_natCast, ← Algebra.smul_def, mul_assoc (i.choose j : S),
      ← Algebra.smul_def, mul_smul_comm, mul_smul_comm, Nat.cast_comm, mul_assoc]
  · intro j _ hj
    rw [hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by simpa using hj)]
    simp

section
variable {k V M : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

theorem aeval_lcomp_apply₂ (A : Module.End k M) (Q : k[X]) (g : M →ₗ[k] V) (ψ : M) :
    (aeval (LinearMap.lcomp k V A : Module.End k (M →ₗ[k] V)) Q g) ψ = g (aeval A Q ψ) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, map_smul]
    congr 1
    induction n generalizing ψ with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, LinearMap.lcomp_apply, ih]

theorem llcomp_pow_apply (D : Module.End k V) (n : ℕ) (g : M →ₗ[k] V) (ψ : M) :
    (((LinearMap.llcomp k M V V D : Module.End k (M →ₗ[k] V)) ^ n) g) ψ = (D ^ n) (g ψ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.llcomp_apply, ih]

theorem sum_smul_eq_sum_pow_aeval_hasseDeriv_comp (D : Module.End k V) (A : Module.End k M) (g : ℕ → M →ₗ[k] V)
    (hg : ∀ j φ, g (j + 1) φ = D (g j φ) - g j (A φ)) (b : k) (P : k[X]) (N : ℕ) (hN : P.natDegree < N) (ψ : M) :
    (P.sum fun j a => a • g j ψ) =
      ∑ j ∈ range N, ((D - b • 1) ^ j) (g 0 (aeval A ((hasseDeriv j P).comp (C b - X)) ψ)) := by
  let u : Module.End k (M →ₗ[k] V) := LinearMap.llcomp k M V V (D - b • 1)
  let v : Module.End k (M →ₗ[k] V) := LinearMap.lcomp k V (b • 1 - A)
  have huv : Commute u v := by
    ext f x
    rfl
  have h1 : ∀ j, g j = ((u + v) ^ j) (g 0) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ← ih]
      ext φ
      simp [u, v, hg]
  have h2 : (P.sum fun j a => a • g j ψ) = (aeval (u + v) P (g 0)) ψ := by
    rw [aeval_eq_sum_range, P.sum_over_range (by simp)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← h1]
  rw [h2, taylor_aeval_add_eq_sum_hasseDeriv_of_commute u v huv P N hN]
  simp only [LinearMap.sum_apply, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [llcomp_pow_apply, aeval_lcomp_apply₂, aeval_comp]
  simp [Algebra.algebraMap_eq_smul_one]
end

theorem components_of_eq_sum_pow_sub_smul {k V ι : Type} [NormedField k] [AddCommGroup V] [Module k V] (D : Module.End k V)
    (Ξ : Finset ι) (b : ι → k) (CL : ι → V → ℝ → Prop) (μ : ℝ) (hμ : 0 < μ)
    (mono : ∀ η y K K', CL η y K → K ≤ K' → CL η y K')
    (add : ∀ η y y' K, CL η y K → CL η y' K → CL η (y + y') K)
    (smul : ∀ η (c : k) y K, CL η y K → CL η (c • y) (‖c‖ * K)) (zero : ∀ η K, 0 ≤ K → CL η 0 K)
    (step : ∀ η y K, CL η y K → CL η ((D - b η • 1) y) (μ * K))
    (uniq : ∀ y y' : ι → V, (∀ η ∈ Ξ, (∃ K, CL η (y η) K) ∧ ∃ K, CL η (y' η) K) → ∑ η ∈ Ξ, y η = ∑ η ∈ Ξ, y' η →
      ∀ η ∈ Ξ, y η = y' η)
    (ξ0 : ι) (h0 : ξ0 ∈ Ξ) (G : V) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) (y : ι → ℕ → ι → V)
    (hG : ∀ ξ ∈ Ξ, G = ∑ j ∈ range n, ((D - b ξ • 1) ^ j) (∑ η ∈ Ξ, y ξ j η))
    (hy : ∀ ξ ∈ Ξ, ∀ j, ∀ η ∈ Ξ, CL η (y ξ j η) (K / μ ^ j)) :
    ∃ w : ι → V, G = ∑ η ∈ Ξ, w η ∧ ∀ η ∈ Ξ, CL η (w η) K := by
  have sm : ∀ η (s : Finset ℕ) (F : ℕ → V) K, 0 ≤ K → (∀ j ∈ s, CL η (F j) K) → CL η (∑ j ∈ s, F j) K :=
    fun η s F K hK hF => Finset.sum_induction F (fun x => CL η x K) (fun a b => add η a b K) (zero η K hK) hF
  have ad : ∀ η a a', (∃ K, CL η a K) → (∃ K, CL η a' K) → ∃ K, CL η (a + a') K := fun η a a' ⟨K, h⟩ ⟨K', h'⟩ =>
    ⟨_, add η _ _ _ (mono _ _ _ _ h (le_max_left K K')) (mono _ _ _ _ h' (le_max_right K K'))⟩
  have fin : ∀ η (c : k) (j : ℕ) a, (∃ K, CL η a K) → ∃ K, CL η (((D - c • 1) ^ j) a) K := by
    intro η c j a ha
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      obtain ⟨K, h⟩ := ih
      have := ad η _ _ ⟨_, step η _ _ h⟩ ⟨_, smul η (b η - c) _ _ h⟩
      rw [pow_succ', Module.End.mul_apply]
      convert this using 3
      simp [sub_smul]
  have pw : ∀ η (j : ℕ) a K, CL η a K → CL η (((D - b η • 1) ^ j) a) (μ ^ j * K) := by
    intro η j a K ha
    induction j with
    | zero => simpa using ha
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, mul_assoc]; exact step η _ _ ih
  let w : ι → ι → V := fun ξ η => ∑ j ∈ range n, ((D - b ξ • 1) ^ j) (y ξ j η)
  have e : ∀ ξ ∈ Ξ, G = ∑ η ∈ Ξ, w ξ η := fun ξ hξ => by
    rw [hG ξ hξ, Finset.sum_comm]
    simp only [map_sum]
  have f : ∀ ξ ∈ Ξ, ∀ η ∈ Ξ, ∃ K, CL η (w ξ η) K := fun ξ hξ η hη =>
    Finset.sum_induction _ (fun x => ∃ K, CL η x K) (ad η) ⟨0, zero η 0 le_rfl⟩
      fun j _ => fin η _ j _ ⟨_, hy ξ hξ j η hη⟩
  refine ⟨w ξ0, e ξ0 h0, fun η hη => ?_⟩
  rw [uniq (w ξ0) (w η) (fun a ha => ⟨f ξ0 h0 a ha, f η hη a ha⟩) ((e ξ0 h0).symm.trans (e η hη)) η hη]
  refine sm η _ _ K hK fun j _ => ?_
  have := pw η j _ _ (hy η hη j η hη)
  rwa [mul_div_cancel₀ _ (pow_pos hμ j).ne'] at this

end AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
