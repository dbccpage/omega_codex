import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.AbelianizationCharacters

noncomputable section

namespace PadicSections
namespace G
namespace NrLE

theorem eq_one_of_mem_zpowersClosure_of_dualCharacter_eq_one {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ι : Type} [DecidableEq ι] {x : ι → G}
    {ch : ι → G →* Multiplicative ℤ_[l]} (hA : IsDualCharacterFamily₂ l x ch)
    (hsep : ∀ y : G, y ≠ 1 → ∃ V : OpenNormalSubgroup G, y ∉ (V : Subgroup G))
    (hpro : ∀ i (V : OpenNormalSubgroup G), ∃ k : ℕ, x i ^ (l ^ k) ∈ (V : Subgroup G))
    {i : ι} {z : G} (hz : z ∈ ZpowersClosure x i) (h1 : ch i z = 1) : z = 1 := by
  by_contra hne
  obtain ⟨V, hV⟩ := hsep z hne
  obtain ⟨k, hk⟩ := hpro i V
  have hl : (0 : ℝ) < (l : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  let O : Set G := {g | z⁻¹ * g ∈ (V : Subgroup G)} ∩
    {g | ‖Multiplicative.toAdd (ch i g)‖ < (l : ℝ) ^ (-(k : ℤ))}
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · exact V.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
    · exact isOpen_lt ((continuous_norm).comp (hA.1 i)) continuous_const
  have hzO : z ∈ O := by
    refine ⟨?_, ?_⟩
    · show z⁻¹ * z ∈ (V : Subgroup G); rw [inv_mul_cancel]; exact Subgroup.one_mem _
    · show ‖Multiplicative.toAdd (ch i z)‖ < _
      rw [h1]; simpa using hl
  have hcl : z ∈ closure (Subgroup.zpowers (x i) : Set G) := by
    have := hz; unfold ZpowersClosure at this; rwa [← Subgroup.topologicalClosure_coe]
  obtain ⟨g, ⟨hg1, hg2⟩, ⟨n, rfl⟩⟩ := (mem_closure_iff.mp hcl) O hO hzO
  have hn : ‖((n : ℤ) : ℤ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by
    have : Multiplicative.toAdd (ch i (x i ^ n)) = (n : ℤ_[l]) := by
      simp [map_zpow, hA.2.1 i i]
    rw [← this]; exact hg2
  obtain ⟨q, hq⟩ := PadicInt.norm_int_le_pow_iff_dvd.mp hn.le
  have hxn : (fun m : ℤ => x i ^ m) n ∈ (V : Subgroup G) := by
    show x i ^ n ∈ (V : Subgroup G)
    rw [hq, zpow_mul]
    have : x i ^ ((l : ℤ) ^ k) = x i ^ (l ^ k) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [this]; exact Subgroup.zpow_mem _ hk q
  apply hV
  have := (V : Subgroup G).mul_mem hxn ((V : Subgroup G).inv_mem hg1)
  simpa using this

theorem padicCharactersFirstFiltrationStep_holds : PadicCharactersFirstFiltrationStep := by
  intro l _ G _ _ _ _ _ ι _ _ x i0 ch hA hne hsep
  refine ⟨fun hpro => ?_, existsConjugatorAtDepth_two_of_dualCharacter_eq l G ι x i0 ch hA hne, fun hCe => dualCharacter_conjugator_ratio_eq_of_inner_twist l G ι x i0 ch hA hCe⟩
  intro i m him z hz w hw hzw
  refine eq_one_of_mem_zpowersClosure_of_dualCharacter_eq_one hA hsep hpro hz ?_
  have h1 := ((hA.2.2 _).mp hzw) i
  rw [map_mul, dualCharacter_eq_one_of_mem_zpowersClosure_ne hA him hw, mul_one] at h1
  exact h1

end NrLE
end G
end PadicSections
