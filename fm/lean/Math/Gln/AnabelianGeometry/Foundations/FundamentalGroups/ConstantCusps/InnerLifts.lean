import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem actsInnerOn_of_actsTriviallyModulo_frattini (h2b : BurnsideFrattiniSeriesPower) (h3 : InnerOfProLPartInner) {l : ℕ} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {G : Type} [Group G] [TopologicalSpace G] {π : E →* G}
    (hl : l.Prime) (hcont : Continuous π) (hFg : isFinGenProL l π.ker)
    (hker : IsClosed ((π.ker : Subgroup E) : Set E)) (P : Set G) (hPc : IsClosed P) (k : E)
    (hzp : ∀ z : ℤ, π k ^ z ∈ P)
    (hP : ∀ e' : E, π e' ∈ P → (∀ N : Subgroup E, IsOpen (N : Set E) → ∃ a : ℕ, e' ^ (l ^ a) ∈ N) →
      actsInnerOn π.ker e')
    (h1 : actsTriviallyModulo π.ker (frattiniSeries l π.ker 1) k) : actsInnerOn π.ker k := by
  refine h3 l E π.ker hl π.normal_ker hker hFg k
    (h2b l E π.ker hl π.normal_ker hker hFg k h1) ?_
  intro e' he' hpro
  apply hP e' _ hpro
  have hsub : π '' ((Subgroup.zpowers k : Subgroup E) : Set E) ⊆ P := by
    rintro _ ⟨y, ⟨z, rfl⟩, rfl⟩
    simpa [map_zpow] using hzp z
  have hcl : π '' closure ((Subgroup.zpowers k : Subgroup E) : Set E) ⊆ P :=
    (image_closure_subset_closure_image hcont).trans (closure_minimal hsub hPc)
  exact hcl ⟨e', he', rfl⟩

theorem isClosed_setOf_mem_and_eq_one {G C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field C] (B0 : Subgroup G) (hB : IsClosed (B0 : Set G)) (X : G → C)
    (hmul : ∀ g ∈ B0, ∀ h ∈ B0, X (g * h) = X g * X h)
    (N : Subgroup G) (hN : IsOpen (N : Set G)) (hX : ∀ g ∈ B0, g ∈ N → X g = 1) :
    IsClosed {g | g ∈ B0 ∧ X g = 1} := by
  set V : Set G := ⋃ g ∈ {g | g ∈ B0 ∧ X g ≠ 1}, (fun y => g * y) '' (N : Set G) with hV
  have hVo : IsOpen V := by
    refine isOpen_biUnion fun g _ => ?_
    exact (Homeomorph.mulLeft g).isOpenMap _ hN
  have heq : {g | g ∈ B0 ∧ X g = 1} = (B0 : Set G) ∩ Vᶜ := by
    ext g'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hV, Set.mem_iUnion,
      Set.mem_image, SetLike.mem_coe, not_exists, not_and]
    constructor
    · rintro ⟨hg', hX1⟩
      refine ⟨hg', fun g hg y hy hyg => ?_⟩
      subst hyg
      have hyB : y ∈ B0 := by
        have := B0.mul_mem (B0.inv_mem hg.1) hg'
        simpa using this
      have := hmul g hg.1 y hyB
      rw [hX1, hX y hyB hy, mul_one] at this
      exact hg.2 this.symm
    · rintro ⟨hg', hno⟩
      refine ⟨hg', ?_⟩
      by_contra hne
      exact hno g' ⟨hg', hne⟩ 1 N.one_mem (mul_one g')
  rw [heq]
  exact hB.inter hVo.isClosed_compl

theorem map_one_eq_one_of_mul_on_subgroup_of_pow {G C : Type} [Group G] [Field C] (B0 : Subgroup G) (X : G → C)
    (hmul : ∀ g ∈ B0, ∀ h ∈ B0, X (g * h) = X g * X h) {m : ℕ} (hm : 1 ≤ m) (hpow : X 1 ^ m = 1) :
    X 1 = 1 := by
  have h := hmul 1 B0.one_mem 1 B0.one_mem
  rw [mul_one] at h
  have h0 : X 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  calc X 1 = X 1 * X 1 * (X 1)⁻¹ := by field_simp
    _ = 1 := by rw [← h, mul_inv_cancel₀ h0]

theorem zpow_mem_and_map_zpow_eq_one {G C : Type} [Group G] [Field C] (B0 : Subgroup G) (X : G → C)
    (hmul : ∀ g ∈ B0, ∀ h ∈ B0, X (g * h) = X g * X h) (h1 : X 1 = 1) {g : G} (hg : g ∈ B0)
    (hX : X g = 1) : ∀ z : ℤ, g ^ z ∈ B0 ∧ X (g ^ z) = 1 := by
  have hn : ∀ n : ℕ, g ^ n ∈ B0 ∧ X (g ^ n) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using B0.one_mem, by simpa using h1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact B0.mul_mem ih.1 hg, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ hg, ih.2, hX, mul_one]
  intro z
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hn n
  · have hb : (g ^ n)⁻¹ ∈ B0 := B0.inv_mem (hn n).1
    refine ⟨by simpa using hb, ?_⟩
    have := hmul _ hb _ (hn n).1
    rw [inv_mul_cancel, h1, (hn n).2, mul_one] at this
    simpa using this.symm

end HR
end G
end PadicSections
