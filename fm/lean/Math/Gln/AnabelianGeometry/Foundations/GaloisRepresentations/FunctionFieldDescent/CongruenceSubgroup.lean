import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicLemmas

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] padicIntAlgebraOfPadicAlgebra isScalarTower_padicInt_padic₂

theorem isOpen_comap_principalCongruenceSubgroup {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hVc : ∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) (M : ℕ) :
    IsOpen (((principalCongruenceSubgroup l E M).comap V : Subgroup G) : Set G) := by
  have : IsTopologicalAddGroup E := IsModuleTopology.topologicalAddGroup ℚ_[l] E
  have hU : {y : E | IsIntegral ℤ_[l] (y / (l : E) ^ M)} ∈ nhds (0 : E) := by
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
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have h1 : ∀ i j, ∀ᶠ g in nhds (1 : G),
      IsIntegral ℤ_[l] (((V g : Matrix (Fin 2) (Fin 2) E) - 1) i j / (l : E) ^ M) := by
    intro i j
    have hc : Continuous fun g : G => ((V g : Matrix (Fin 2) (Fin 2) E) - 1) i j := by
      simp only [Matrix.sub_apply]; exact (hVc i j).sub continuous_const
    have h0 := hc.continuousAt (x := 1)
    have hv : ((V (1 : G) : Matrix (Fin 2) (Fin 2) E) - 1) i j = 0 := by simp
    rw [ContinuousAt, hv] at h0
    exact h0 hU
  have h2 : ∀ i j, ∀ᶠ g in nhds (1 : G),
      IsIntegral ℤ_[l] (((((V g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
        Matrix (Fin 2) (Fin 2) E) - 1) i j / (l : E) ^ M) := by
    intro i j
    have hc : Continuous fun g : G => ((((V g)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
        Matrix (Fin 2) (Fin 2) E) - 1) i j := by
      simp only [Matrix.sub_apply, ← map_inv]
      exact ((hVc i j).comp continuous_inv).sub continuous_const
    have h0 := hc.continuousAt (x := 1)
    have hv : ((((V (1 : G))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) :
        Matrix (Fin 2) (Fin 2) E) - 1) i j = 0 := by simp
    rw [ContinuousAt, hv] at h0
    exact h0 hU
  have := (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h1 i)).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h2 i))
  filter_upwards [this] with g hg
  exact ⟨hg.1, hg.2⟩

theorem inPrimeSqIntegralClosure_sub_one_of_mem_congruence {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    {A : Matrix.GeneralLinearGroup (Fin 2) E} (hA : A ∈ principalCongruenceSubgroup l E 2) (i j : Fin 2) :
    HE.InPrimeSqIntegralClosure l ((A : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j) := by
  rw [inPrimeSqIntegralClosure_iff, ← Matrix.sub_apply]; exact hA.1 i j

theorem mem_principalCongruenceSubgroup_two_of_entries {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    {G : Type*} [Group G] (V : G →* Matrix.GeneralLinearGroup (Fin 2) E)
    (h : ∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j))
    (g : G) : V g ∈ principalCongruenceSubgroup l E 2 := by
  have hL : ∀ g : G, IsIntegralMultiplePow l E 2 ((V g : Matrix (Fin 2) (Fin 2) E) - 1) :=
    fun g i j => by rw [Matrix.sub_apply]; exact (inPrimeSqIntegralClosure_iff _).mp (h g i j)
  exact ⟨hL g, by rw [← map_inv]; exact hL g⁻¹⟩

end G
end PadicSections
