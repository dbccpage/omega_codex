import Mathlib
namespace AbsoluteGrothendieck.SenOperatorTraceBound.De
section
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem num2_apply (T : Module.End K M) (x : M) : (T - 2) x = T x - (2 : K) • x := by
  rw [LinearMap.sub_apply, Module.End.ofNat_apply, ofNat_smul_eq_nsmul (R := K)]

theorem num3_apply (T : Module.End K M) (x : M) : (T - 3) x = T x - (3 : K) • x := by
  rw [LinearMap.sub_apply, Module.End.ofNat_apply, ofNat_smul_eq_nsmul (R := K)]

theorem num4_apply (T : Module.End K M) (x : M) : (T - 4) x = T x - (4 : K) • x := by
  rw [LinearMap.sub_apply, Module.End.ofNat_apply, ofNat_smul_eq_nsmul (R := K)]

theorem end_sub_one_apply_eq_sub_one_smul (T : Module.End K M) (x : M) : (T - 1) x = T x - (1 : K) • x := by
  simp

theorem exists_sub_smul_apply_smul_add_eq (T : Module.End K M) (P : M → Prop) (g : M →ₗ[K] K)
    (hPa : ∀ x y, P x → P y → P (x + y)) (hPs : ∀ (a : K) x, P x → P (a • x))
    (hPT : ∀ x, P x → P (T x)) (hg : ∀ x, P x → g (T x) = g x)
    (u ν : M) (k : K) (hu : T u = k • u + ν) (hν : P ν) (A : Module.End K M) (c : K)
    (hA : ∀ x, A x = T x - c • x) (a : K) (ν₀ : M) (hν₀ : P ν₀) :
    ∃ ν₁, P ν₁ ∧ A (a • u + ν₀) = (a * (k - c)) • u + ν₁ ∧ g ν₁ = a * g ν + (1 - c) * g ν₀ := by
  refine ⟨a • ν + (T ν₀ - c • ν₀), hPa _ _ (hPs _ _ hν) ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul]
    exact hPa _ _ (hPT _ hν₀) (hPs _ _ hν₀)
  · rw [hA, map_add, map_smul, hu]
    module
  · rw [map_add, map_smul, map_sub, map_smul, hg _ hν₀, smul_eq_mul, smul_eq_mul]
    ring

theorem apply_fallingFactorial_four_eq (T : Module.End K M) (P : M → Prop) (g : M →ₗ[K] K)
    (hPa : ∀ x y, P x → P y → P (x + y)) (hPs : ∀ (a : K) x, P x → P (a • x))
    (hPT : ∀ x, P x → P (T x)) (hg : ∀ x, P x → g (T x) = g x)
    (u ν : M) (k : K) (hu : T u = k • u + ν) (hν : P ν) :
    g ((T * (T - 1) * (T - 2) * (T - 3)) u) =
      (k * (k - 1) * (k - 2) * (k - 3)) * g u + (k * (k - 2) * (k - 3)) * g ν := by
  have hP0 : P 0 := by simpa using hPs 0 ν hν
  have e0 : u = (1 : K) • u + 0 := by simp
  simp only [Module.End.mul_apply]
  obtain ⟨n1, p1, h1, g1⟩ := exists_sub_smul_apply_smul_add_eq T P g hPa hPs hPT hg u ν k hu hν (T - 3) 3
    (num3_apply T) 1 0 hP0
  obtain ⟨n2, p2, h2, g2⟩ := exists_sub_smul_apply_smul_add_eq T P g hPa hPs hPT hg u ν k hu hν (T - 2) 2
    (num2_apply T) _ n1 p1
  obtain ⟨n3, p3, h3, g3⟩ := exists_sub_smul_apply_smul_add_eq T P g hPa hPs hPT hg u ν k hu hν (T - 1) 1
    (end_sub_one_apply_eq_sub_one_smul T) _ n2 p2
  obtain ⟨n4, p4, h4, g4⟩ := exists_sub_smul_apply_smul_add_eq T P g hPa hPs hPT hg u ν k hu hν T 0
    (fun x => by simp) _ n3 p3
  conv_lhs => rw [e0]
  rw [h1, h2, h3, h4, map_add, map_smul, smul_eq_mul, g4, g3, g2, g1, map_zero]
  ring

theorem apply_fallingFactorial_five_eq (T : Module.End K M) (P : M → Prop) (g : M →ₗ[K] K)
    (hPa : ∀ x y, P x → P y → P (x + y)) (hPs : ∀ (a : K) x, P x → P (a • x))
    (hPT : ∀ x, P x → P (T x)) (hg : ∀ x, P x → g (T x) = g x)
    (u ν : M) (k : K) (hu : T u = k • u + ν) (hν : P ν) :
    g ((T * (T - 1) * (T - 2) * (T - 3) * (T - 4)) u) =
      (k * (k - 1) * (k - 2) * (k - 3) * (k - 4)) * g u + (k * (k - 2) * (k - 3) * (k - 4)) * g ν := by
  have hP0 : P 0 := by simpa using hPs 0 ν hν
  have e0 : u = (1 : K) • u + 0 := by simp
  rw [Module.End.mul_apply]
  obtain ⟨n1, p1, h1, g1⟩ := exists_sub_smul_apply_smul_add_eq T P g hPa hPs hPT hg u ν k hu hν (T - 4) 4
    (num4_apply T) 1 0 hP0
  have hu' : T ((1 * (k - 4)) • u + n1) = k • ((1 * (k - 4)) • u + n1) + ((1 * (k - 4)) • ν + (T n1 - k • n1)) := by
    rw [map_add, map_smul, hu]; module
  have hn : P ((1 * (k - 4)) • ν + (T n1 - k • n1)) := by
    refine hPa _ _ (hPs _ _ hν) ?_
    rw [sub_eq_add_neg, ← neg_smul]; exact hPa _ _ (hPT _ p1) (hPs _ _ p1)
  conv_lhs => rw [e0]
  rw [h1, apply_fallingFactorial_four_eq T P g hPa hPs hPT hg _ _ k hu' hn, map_add, map_smul, smul_eq_mul,
    map_add, map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul, hg _ p1, g1, map_zero]
  ring
end
end AbsoluteGrothendieck.SenOperatorTraceBound.De
