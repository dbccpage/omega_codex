import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Unramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicLemmas

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] padicIntAlgebraOfPadicAlgebra isScalarTower_padicInt_padic₂

theorem mem_subgroup_of_coprime_pow_mem_via_bezout {G : Type*} [Group G] (S : Subgroup G) (x : G) (a b : ℕ)
    (h : Nat.Coprime a b) (ha : x ^ a ∈ S) (hb : x ^ b ∈ S) : x ∈ S := by
  have e : x = (x ^ a) ^ (Nat.gcdA a b) * (x ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab,
      h.gcd_eq_one, Nat.cast_one, zpow_one]
  rw [e]
  exact S.mul_mem (S.zpow_mem ha _) (S.zpow_mem hb _)

theorem ladicCongruenceElementEqOne_holds : LadicCongruenceElementEqOne := by
  intro p l _ _ H hHo E _ _ _ _ _ V hVc hVl x hx
  have : IsTopologicalAddGroup E := IsModuleTopology.topologicalAddGroup ℚ_[l] E
  have hL : ∀ g : H, IsIntegralMultiplePow l E 2 ((V g : Matrix (Fin 2) (Fin 2) E) - 1) :=
    fun g i j => by
      rw [Matrix.sub_apply]; exact (inPrimeSqIntegralClosure_iff _).mp (hVl g i j)
  have hG2 : ∀ g : H, V g ∈ principalCongruenceSubgroup l E 2 := fun g =>
    ⟨hL g, by rw [← map_inv]; exact hL g⁻¹⟩
  have hU : ∀ M : ℕ, {y : E | IsIntegral ℤ_[l] (y / (l : E) ^ M)} ∈ nhds (0 : E) := by
    intro M
    have e : ∀ y : E, y / (l : E) ^ M = (((l : ℚ_[l]) ^ M)⁻¹) • y := by
      intro y; rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, div_eq_inv_mul]
    have hc : Continuous fun y : E => (((l : ℚ_[l]) ^ M)⁻¹) • y := continuous_const_smul _
    have h0 := hc.continuousAt (x := 0)
    rw [ContinuousAt, smul_zero] at h0
    have := h0 (setOf_isIntegral_padicInt_mem_nhds_zero (l := l))
    refine Filter.mem_of_superset this ?_
    intro y hy
    show IsIntegral ℤ_[l] (y / (l : E) ^ M)
    rw [e]; exact hy
  have hopen : ∀ M : ℕ, IsOpen (((principalCongruenceSubgroup l E M).comap V : Subgroup H) : Set H) := by
    intro M
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have h1 : ∀ i j, ∀ᶠ g in nhds (1 : H),
        IsIntegral ℤ_[l] (((V g : Matrix (Fin 2) (Fin 2) E) - 1) i j / (l : E) ^ M) := by
      intro i j
      have hc : Continuous fun g : H => ((V g : Matrix (Fin 2) (Fin 2) E) - 1) i j := by
        simp only [Matrix.sub_apply]; exact (hVc i j).sub continuous_const
      have h0 := hc.continuousAt (x := 1)
      have hv : ((V (1 : H) : Matrix (Fin 2) (Fin 2) E) - 1) i j = 0 := by simp
      rw [ContinuousAt, hv] at h0
      exact h0 (hU M)
    have h2 : ∀ i j, ∀ᶠ g in nhds (1 : H),
        IsIntegral ℤ_[l] (((((V g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
          Matrix (Fin 2) (Fin 2) E) - 1) i j / (l : E) ^ M) := by
      intro i j
      have hc : Continuous fun g : H => ((((V g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
          Matrix (Fin 2) (Fin 2) E) - 1) i j := by
        simp only [Matrix.sub_apply, ← map_inv]
        exact ((hVc i j).comp continuous_inv).sub continuous_const
      have h0 := hc.continuousAt (x := 1)
      have hv : ((((V (1 : H))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
          Matrix (Fin 2) (Fin 2) E) - 1) i j = 0 := by simp
      rw [ContinuousAt, hv] at h0
      exact h0 (hU M)
    have := (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h1 i)).and
      (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h2 i))
    filter_upwards [this] with g hg
    exact ⟨hg.1, hg.2⟩
  have hmem : ∀ M : ℕ, V x ∈ principalCongruenceSubgroup l E M := by
    intro M
    obtain ⟨k, hk, n, hn, hkn⟩ := hx _ (hopen (M + 2))
    have ha : V x ^ k ∈ principalCongruenceSubgroup l E (M + 2) := by rw [hkn]; exact hn
    have hb : V x ^ (l ^ (M + 2)) ∈ principalCongruenceSubgroup l E (M + 2) :=
      principalCongruenceSubgroup_mono (by omega) (pow_prime_pow_mem_principalCongruenceSubgroup (hG2 x) (M + 2))
    exact principalCongruenceSubgroup_mono (by omega)
      (mem_subgroup_of_coprime_pow_mem_via_bezout _ (V x) k _ (Nat.Coprime.pow_right _ hk) ha hb)
  apply Units.ext
  rw [Units.val_one, ← sub_eq_zero]
  ext i j
  rw [Matrix.zero_apply]
  exact eq_zero_of_forall_isIntegral_div_pow _ fun M => (hmem M).1 i j

end G
end PadicSections
