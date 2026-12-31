import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions

noncomputable section

open Classical

namespace PadicSections.G

theorem exists_mul_pow_mem_of_forall_prime_le {R : Type} [CommRing R] (𝔪 : Ideal R) [𝔪.IsPrime] (J : Ideal R) (x : R)
    (h : ∀ 𝔭 : Ideal R, 𝔭.IsPrime → 𝔭 ≤ 𝔪 → J ≤ 𝔭 → x ∈ 𝔭) :
    ∃ s ∉ 𝔪, ∃ n : ℕ, s * x ^ n ∈ J := by
  by_contra hcon
  push Not at hcon
  let T : Submonoid R :=
    { carrier := {t | ∃ s ∉ 𝔪, ∃ n : ℕ, t = s * x ^ n}
      one_mem' := ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1), 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, n, rfl⟩ ⟨s', hs', n', rfl⟩
        refine ⟨s * s', fun hm => ?_, n + n', by ring⟩
        rcases Ideal.IsPrime.mem_or_mem ‹_› hm with h1 | h1
        exacts [hs h1, hs' h1] }
  have hdisj : Disjoint (J : Set R) T := by
    rw [Set.disjoint_left]
    rintro t htJ ⟨s, hs, n, rfl⟩
    exact hcon s hs n htJ
  obtain ⟨𝔭, h𝔭, hJ𝔭, hd𝔭⟩ := Ideal.exists_le_prime_disjoint J T hdisj
  have hle : 𝔭 ≤ 𝔪 := by
    intro a ha
    by_contra ham
    exact Set.disjoint_left.mp hd𝔭 ha ⟨a, ham, 0, by simp⟩
  have hx := h 𝔭 h𝔭 hle hJ𝔭
  have h1m : (1 : R) ∉ 𝔪 := fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1)
  exact Set.disjoint_left.mp hd𝔭 hx ⟨1, h1m, 1, by simp⟩

theorem localRadicalMembership_holds : LocalRadicalMembership := by
  intro Ω _ R e g x y h
  have hprime : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  set J : Ideal R := Ideal.span (Set.range y) with hJ
  have hi : ∀ i, ∃ s ∉ RingHom.ker e, ∃ n : ℕ, s * x i ^ n ∈ J := by
    intro i
    apply exists_mul_pow_mem_of_forall_prime_le (RingHom.ker e) J (x i)
    intro 𝔭 h𝔭 hle hJ𝔭
    exact h 𝔭 h𝔭 hle (fun r => hJ𝔭 (Ideal.subset_span ⟨r, rfl⟩)) i
  choose s hs n hn using hi
  set M := 1 + ∑ i, n i with hM
  set S := ∏ i, s i with hS
  have hSm : S ∉ RingHom.ker e := by
    rw [RingHom.mem_ker, hS, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := hs i; rwa [RingHom.mem_ker] at this
  have hmem : ∀ i, S * x i ^ M ∈ J := by
    intro i
    have hni : n i ≤ M := by
      rw [hM]; have := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i); omega
    have : S * x i ^ M = (∏ j ∈ Finset.univ.erase i, s j) * x i ^ (M - n i) * (s i * x i ^ n i) := by
      rw [hS, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [show M = (M - n i) + n i by omega, pow_add]
      simp only [Nat.add_sub_cancel]
      ring
    rw [this]
    exact J.mul_mem_left _ (hn i)
  choose b hb using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (hmem i)
  refine ⟨S, M, b, fun h0 => hSm (RingHom.mem_ker.mpr h0), by omega, fun i => ?_⟩
  rw [← hb i]
  simp [smul_eq_mul]

end PadicSections.G
