import Mathlib
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_extend [RegularSpace X] {Z : Set X} (hZ : IsLindelof Z) (g : X → A) (h : ∀ z ∈ Z, ∀ᶠ x in 𝓝[Z] z, g x = g z) :
    ∃ f : X → A, Set.range f ⊆ Set.range g ∧ ∀ z ∈ Z, ∀ᶠ x in 𝓝 z, f x = g z := by
  classical
  rcases isEmpty_or_nonempty Z with e | _
  · exact ⟨g, le_rfl, fun z hz => e.elim ⟨z, hz⟩⟩
  choose U hU cl le using fun z : Z => exists_mem_nhds_isClosed_subset (eventually_nhdsWithin_iff.1 (h z z.2))
  obtain ⟨c, hc⟩ := hZ.indexed_countable_subcover (fun z => interior (U z)) (fun _ => isOpen_interior)
    fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hU ⟨z, hz⟩)⟩
  refine ⟨g ∘ fun x => if k : ∃ n, x ∈ U (c n) then c (Nat.find k) else x, Set.range_comp_subset_range _ _, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hc hz)
  have : ∀ᶠ x in 𝓝 z, ∀ n ∈ Set.Iic m, z ∉ U (c n) → x ∉ U (c n) :=
    (Set.finite_Iic m).eventually_all.2 fun n _ => eventually_imp_distrib_left.2 (cl _).compl_mem_nhds
  filter_upwards [this, mem_interior_iff_mem_nhds.1 hm] with x a b
  have k : ∃ n, x ∈ U (c n) := ⟨m, b⟩
  rw [Function.comp, dif_pos k]
  exact (le _ (not_imp_not.1 (a _ (Nat.find_le b)) (Nat.find_spec k)) hz).symm

theorem exists_descend [T2Space Y] [TopologicalSpace A] [Nonempty X] {C : Set X} (hC : IsCompact C) {π : X → Y} (hπ : Continuous π) {h : X → A}
    (hh : ContinuousOn h C) (e : ∀ x ∈ C, ∀ y ∈ C, π x = π y → h x = h y) :
    ∃ g : Y → A, Set.range g ⊆ Set.range h ∧ ContinuousOn g (π '' C) ∧ ∀ x ∈ C, g (π x) = h x := by
  have k : ∀ x ∈ C, h (π.invFunOn C (π x)) = h x := fun x hx => e _ (Function.invFunOn_apply_mem hx) x hx (Function.invFunOn_apply_eq hx)
  refine ⟨h ∘ π.invFunOn C, Set.range_comp_subset_range _ _, continuousOn_iff_isClosed.2 fun t ht => ?_, k⟩
  obtain ⟨u, hu, E⟩ := continuousOn_iff_isClosed.1 hh t ht
  refine ⟨_, ((hC.inter_left hu).image hπ).isClosed, ?_⟩
  rw [← E]; ext y; constructor
  · rintro ⟨a, x, hx, rfl⟩; exact ⟨⟨x, ⟨by simpa [k x hx] using a, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨a, hx⟩, rfl⟩, b⟩; exact ⟨by simpa [k x hx] using a, b⟩

theorem exists_descend_real [T35Space Y] [Nonempty X] {C : Set X} (hC : IsCompact C) {π : X → Y} (hπ : Continuous π) {h : X → ℝ}
    (hh : Continuous h) (e : ∀ x ∈ C, ∀ y ∈ C, π x = π y → h x = h y) : ∃ s : Y → ℝ, Continuous s ∧ ∀ x ∈ C, s (π x) = h x := by
  have c := continuous_stoneCechUnit.comp hπ
  obtain ⟨g, -, hg, k⟩ := exists_descend hC c hh.continuousOn fun x hx y hy E => e x hx y hy (injective_stoneCechUnit_of_t35Space E)
  obtain ⟨s, hs⟩ := ContinuousMap.exists_restrict_eq (hC.image c).isClosed ⟨_, hg.restrict⟩
  exact ⟨_, s.continuous.comp continuous_stoneCechUnit, fun x hx => (ContinuousMap.congr_fun hs ⟨_, x, hx, rfl⟩).trans (k x hx)⟩

theorem shrink {ι : Type} {C : Set X} (hC : IsCompact C) {s : ι → X → ℝ} (hs : ∀ i, Continuous (s i)) {P : X → Prop}
    (h : ∀ x ∈ C, (∀ i, s i x ≤ 0) → ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ C, (∀ i, s i x ≤ r) → P x := by
  refine nhdsWithin_le_nhds (hC.eventually_forall_of_forall_eventually fun x hx => ?_)
  by_cases! k : ∀ i, s i x ≤ 0
  · exact ((h x hx k).prod_inr_nhds 0).mono fun _ h _ => h
  · obtain ⟨i, hi⟩ := k
    exact ((isOpen_lt continuous_fst ((hs i).comp continuous_snd)).eventually_mem (x := (0, x)) hi).mono fun _ a b => absurd (b i) (not_le.2 a)

variable {J : Type} [Fintype J] (σ : J → A) (o : J → ℕ)
def Sorted (ρ : J → ℝ) : Prop := ∀ i j, σ i = σ j → o j < o i → ρ i ≤ ρ j

theorem exists_sorted (ρ : J → ℝ) : ∃ w : Equiv.Perm J, (∀ i, σ (w i) = σ i) ∧ Sorted σ o (ρ ∘ w) := by
  classical
  obtain ⟨w, hw, m⟩ := Set.exists_min_image {w : Equiv.Perm J | ∀ i, σ (w i) = σ i} (fun w => ∑ i, o i * ρ (w i)) (Set.toFinite _) ⟨1, fun _ => rfl⟩
  refine ⟨w, hw, fun i j e lt => ?_⟩
  have := m (w * Equiv.swap i j) fun k => (hw _).trans (Equiv.apply_swap_eq_self e k)
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, Fintype.sum_eq_add i j (by rintro rfl; omega)
    fun k hk => by simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]] at this
  have lt : (o j : ℝ) < o i := by exact_mod_cast lt
  simp at this ⊢
  nlinarith

noncomputable def sort (ρ : J → ℝ) : J → ℝ := ρ ∘ (exists_sorted σ o ρ).choose
theorem sorted_sort (ρ : J → ℝ) : Sorted σ o (sort σ o ρ) := (exists_sorted σ o ρ).choose_spec.2
theorem sort_eq (ρ : J → ℝ) : ∃ w : Equiv.Perm J, (∀ i, σ (w i) = σ i) ∧ sort σ o ρ = ρ ∘ w := ⟨_, (exists_sorted σ o ρ).choose_spec.1, rfl⟩

variable {σ o} (ho : o.Injective) {ρ ρ' : J → ℝ} {w : Equiv.Perm J} {ε : ℝ}
include ho
theorem Sorted.le (h : Sorted σ o ρ) (h' : Sorted σ o ρ') (w : Equiv.Perm J) (hw : ∀ i, σ (w i) = σ i) (le : ∀ i, ρ (w i) ≤ ρ' i + ε) (j) : ρ j ≤ ρ' j + ε := by
  have m : ∀ {ρ}, Sorted σ o ρ → ∀ i j, σ i = σ j → o j ≤ o i → ρ i ≤ ρ j := fun h i j e l => l.lt_or_eq.elim (h i j e) fun e => ho e ▸ le_rfl
  obtain ⟨i, a, b, c⟩ : ∃ i, σ i = σ j ∧ o j ≤ o i ∧ o (w i) ≤ o j := by
    by_contra! n
    obtain ⟨i, hi, e⟩ := (((Set.toFinite {i | σ i = σ j ∧ o j ≤ o i}).injOn_iff_bijOn_of_mapsTo (f := w)
      fun i hi => ⟨(hw i).trans hi.1, (n i hi.1 hi.2).le⟩).1 w.injective.injOn).2.2 ⟨rfl, le_rfl⟩
    exact (n i hi.1 hi.2).ne (by rw [e])
  linarith [m h' i j a b, m h j (w i) ((hw i).trans a).symm c, le i]

theorem Sorted.eq (h : Sorted σ o ρ) : sort σ o ρ = ρ := by
  obtain ⟨w, hw, e⟩ := sort_eq σ o ρ
  refine funext fun j => le_antisymm ?_ ?_
  · simpa using (sorted_sort σ o ρ).le ho h w.symm (ε := 0) (fun i => by rw [← hw]; simp) (by simp [e]) j
  · simpa using h.le ho (sorted_sort σ o ρ) w (ε := 0) hw (by simp [e]) j

theorem sort_le (w : Equiv.Perm J) (hw : ∀ i, σ (w i) = σ i) (le : ∀ i, ρ (w i) ≤ ρ' i + ε) (j) : sort σ o ρ j ≤ sort σ o ρ' j + ε := by
  obtain ⟨v, hv, e⟩ := sort_eq σ o ρ
  obtain ⟨v', hv', e'⟩ := sort_eq σ o ρ'
  exact (sorted_sort σ o ρ).le ho (sorted_sort σ o ρ') (v⁻¹ * w * v') (fun i => by rw [← hv]; simp [hw, hv']) (by simp [e, e', le]) j

theorem sort_comp (hw : ∀ i, σ (w i) = σ i) : sort σ o (ρ ∘ w) = sort σ o ρ := funext fun j => le_antisymm
  ((sort_le ho w.symm (ε := 0) (ρ' := ρ) (fun i => by rw [← hw]; simp) (by simp) j).trans_eq (add_zero _))
  ((sort_le ho w (ε := 0) (ρ' := ρ ∘ w) hw (by simp) j).trans_eq (add_zero _))

theorem continuous_sort (j) : Continuous fun ρ => sort σ o ρ j :=
  (LipschitzWith.of_le_add fun ρ ρ' => sort_le ho 1 (fun _ => rfl)
    (fun i => sub_le_iff_le_add'.1 ((le_abs_self _).trans (dist_le_pi_dist ρ ρ' i))) j).continuous
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
