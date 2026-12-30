import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Order

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

def LastPointFixedBase.cp (b c b' c' : ℕ) : Prop :=
  (b' ≤ b ∧ c ≤ c') ∨ (b ≤ b' ∧ c' ≤ c) ∨ c ≤ b' ∨ c' ≤ b

theorem LastPointFixedBase.seg_eq {P : Type} [Group P] (Y : ℕ → P) (p q : ℕ) (h : p ≤ q) :
    seg (fun i => Y i * (Y (i + 1))⁻¹) p q = Y p * (Y q)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold seg
  rw [Nat.add_sub_cancel_left]
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_concat, List.map_append, List.prod_append, ih]
    simp [mul_assoc, add_assoc]

theorem LastPointFixedBase.cover {P : Type} [Group P] (Y : ℕ → P) (V : Subgroup P) (m : ℕ)
    (L : List (ℕ × ℕ)) (hm : ∀ A ∈ L, A.2 ≤ m)
    (hl : ∀ A ∈ L, ∀ B ∈ L, LastPointFixedBase.cp A.1 A.2 B.1 B.2)
    (hV : ∀ q ≤ m, (∀ A ∈ L, ¬(A.1 < q ∧ q < A.2)) → Y q ∈ V) (i : ℕ) (hi : i < m) :
    Y i * (Y (i + 1))⁻¹ ∈ V ∨
      ∃ A ∈ L, FreeProfiniteGroupLemmas.InIndexRange A i ∧ seg (fun i => Y i * (Y (i + 1))⁻¹) A.1 A.2 ∈ V := by
  by_cases h : ∃ A ∈ L, FreeProfiniteGroupLemmas.InIndexRange A i
  · right
    obtain ⟨A, ⟨hA, hAi⟩, hmax⟩ := Set.exists_max_image {A | A ∈ L ∧ FreeProfiniteGroupLemmas.InIndexRange A i}
      (fun A => A.2 - A.1) ((List.finite_toSet L).subset fun _ h => h.1) h
    have h2 := hm A hA
    refine ⟨A, hA, hAi, ?_⟩
    unfold FreeProfiniteGroupLemmas.InIndexRange at hAi
    rw [LastPointFixedBase.seg_eq _ _ _ (by omega)]
    have key : ∀ q, q = A.1 ∨ q = A.2 → Y q ∈ V := fun q hq =>
      hV q (by omega) fun B hB hq' => by
        have h3 := hl A hA B hB
        unfold LastPointFixedBase.cp at h3
        have h4 : B.2 - B.1 ≤ A.2 - A.1 := hmax B ⟨hB, by unfold FreeProfiniteGroupLemmas.InIndexRange; omega⟩
        omega
    exact V.mul_mem (key _ (.inl rfl)) (V.inv_mem (key _ (.inr rfl)))
  · left
    have key : ∀ q, q = i ∨ q = i + 1 → Y q ∈ V := fun q hq =>
      hV q (by omega) fun B hB hq' => h ⟨B, hB, by unfold FreeProfiniteGroupLemmas.InIndexRange; omega⟩
    exact V.mul_mem (key _ (.inl rfl)) (V.inv_mem (key _ (.inr rfl)))

theorem LastPointFixedBase.core (hf : FreeProfiniteGroupLemmas.MultiTwistFixedPointsSphere) {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (n : ℕ)
    (t : ℕ → ℕ → P) (y : ℕ → P) (hy : ∀ i, y i = t i (n + 1) * (t i n)⁻¹) (hn : y n = 1)
    (hc : ∀ b c b' c', LastPointFixedBase.cp b c b' c' → Commute (t b c) (t b' c'))
    (hfree : Free fun i : Fin n => y i * (y (i + 1))⁻¹)
    (hin : ∀ b c i, b ≤ i → i < c → c ≤ n →
      Commute (t b c * seg (fun i => y i * (y (i + 1))⁻¹) b c) (y i * (y (i + 1))⁻¹))
    (L : List (ℕ × ℕ)) (hm : ∀ A ∈ L, A.1 < A.2 ∧ A.2 ≤ n + 1)
    (hl : ∀ A ∈ L, ∀ B ∈ L, LastPointFixedBase.cp A.1 A.2 B.1 B.2)
    (hp : (∀ A ∈ L, A.2 ≤ n) ∨ ∃ d < n, ∀ A ∈ L, (n < A.2 ↔ A.1 ≤ d ∧ d < A.2))
    (V : Subgroup P) (hcl : IsClosed (V : Set P))
    (hV : ∀ j ≤ n, (∀ A ∈ L, LastPointFixedBase.cp A.1 A.2 j (n + 1) ∧ LastPointFixedBase.cp A.1 A.2 j n) → y j ∈ V)
    (k : ℕ) (hk : 0 < k) (p : P) (hpm : p ∈ cl ((fun i => y i * (y (i + 1))⁻¹) '' Set.Iio n))
    (hcm : Commute ((L.map fun A => t A.1 A.2).prod ^ k) p) : p ∈ V := by
  let Y : ℕ → P := fun i => Nat.casesOn i 1 y
  let φ : ℕ × ℕ → ℕ × ℕ := fun A => if A.2 = n + 1 then (0, A.1 + 1) else (A.1 + 1, A.2 + 1)
  let T : ℕ × ℕ → P := fun A => if A.1 = 0 then t (A.2 - 1) (n + 1) else t (A.1 - 1) (A.2 - 1)
  have hφ : ∀ A, (A.2 = n + 1 ∧ (φ A).1 = 0 ∧ (φ A).2 = A.1 + 1) ∨
      (A.2 ≠ n + 1 ∧ (φ A).1 = A.1 + 1 ∧ (φ A).2 = A.2 + 1) := fun A => by
    by_cases h : A.2 = n + 1 <;> simp [φ, h]
  have hT : ∀ A, T (φ A) = t A.1 A.2 := fun A => by
    by_cases h : A.2 = n + 1 <;> simp [φ, T, h]
  have hY : ∀ b c q, (∀ j, q = j + 1 → LastPointFixedBase.cp b c j (n + 1) ∧ LastPointFixedBase.cp b c j n) →
      Commute (t b c) (Y q) := by
    intro b c q h
    cases q with
    | zero => exact Commute.one_right _
    | succ j =>
      change Commute _ (y j)
      rw [hy]
      exact (hc _ _ _ _ (h j rfl).1).mul_right (hc _ _ _ _ (h j rfl).2).inv_right
  have hle : ∀ A ∈ L.map φ, A.2 ≤ n + 1 := by
    simp only [List.forall_mem_map]
    intro A hA
    have := hm A hA; have := hφ A; omega
  have hl' : ∀ A ∈ L.map φ, ∀ B ∈ L.map φ, LastPointFixedBase.cp A.1 A.2 B.1 B.2 := by
    simp only [List.forall_mem_map]
    intro A hA B hB
    have := hm A hA; have := hφ A; have := hm B hB; have := hφ B; have := hl A hA B hB
    unfold LastPointFixedBase.cp at *
    omega
  have tw : FreeProfiniteGroupLemmas.CommutingIntervalTwists (n + 1) (fun i => Y i * (Y (i + 1))⁻¹) (L.map φ) T := by
    refine ⟨hle, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB
      unfold FreeProfiniteGroupLemmas.InIndexRange
      rcases hl' A hA B hB with h | h | h
      · exact .inl fun i _ => by omega
      · exact .inr (.inl fun i _ => by omega)
      · exact .inr (.inr fun i _ => by omega)
    · simp only [List.forall_mem_map, hT]
      exact fun A hA B hB => hc _ _ _ _ (hl A hA B hB)
    · simp only [List.forall_mem_map, hT]
      intro A hA i hi
      have := hm A hA
      unfold FreeProfiniteGroupLemmas.InIndexRange at hi
      rw [LastPointFixedBase.seg_eq _ _ _ (by omega)]
      rcases hφ A with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · rw [h1, h2] at hi ⊢
        have e : t A.1 A.2 * (Y 0 * (Y (A.1 + 1))⁻¹) = t A.1 n := by
          change _ * (1 * (y A.1)⁻¹) = _
          rw [h, hy, ((hc A.1 (n + 1) A.1 n (by unfold LastPointFixedBase.cp; omega)).inv_right).eq]
          have := (hc A.1 (n + 1) A.1 n (by unfold LastPointFixedBase.cp; omega))
          group
        rw [e]
        exact (hY _ _ _ fun j _ => by unfold LastPointFixedBase.cp; omega).mul_right
          (hY A.1 n (i + 1) fun j _ => by unfold LastPointFixedBase.cp; omega).inv_right
      · rw [h1, h2] at hi ⊢
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := hin A.1 A.2 j (by omega) (by omega) (by omega)
        rw [LastPointFixedBase.seg_eq _ _ _ (by omega)] at this
        exact this
    · simp only [List.forall_mem_map, hT]
      intro A hA i _ hi
      have := hm A hA
      have := hφ A
      unfold FreeProfiniteGroupLemmas.InIndexRange at hi
      exact (hY _ _ _ fun j _ => by unfold LastPointFixedBase.cp; omega).mul_right
        (hY A.1 A.2 (i + 1) fun j _ => by unfold LastPointFixedBase.cp; omega).inv_right
  obtain ⟨e, he, hpe⟩ : ∃ e ≤ n, ∀ A ∈ L.map φ, ¬FreeProfiniteGroupLemmas.InIndexRange A e := by
    simp only [List.forall_mem_map]
    unfold FreeProfiniteGroupLemmas.InIndexRange
    rcases hp with hp | ⟨d, hd, hp⟩
    · exact ⟨0, by omega, fun A hA => by have := hp A hA; have := hφ A; omega⟩
    · exact ⟨d + 1, hd, fun A hA => by
        have := hp A hA; have := hφ A; have := hm A hA; omega⟩
  refine hf P n (fun i => Y i * (Y (i + 1))⁻¹) (L.map φ) T V k e hfree ?_ tw hcl hk he hpe
    (fun i hi _ => LastPointFixedBase.cover Y V (n + 1) _ hle hl' ?_ i (by omega)) p ?_ ?_
  · rw [LastPointFixedBase.seg_eq _ _ _ (by omega)]
    change 1 * (y n)⁻¹ = 1
    simp [hn]
  · intro q hq h
    cases q with
    | zero => exact V.one_mem
    | succ j =>
      refine hV j (by omega) fun A hA => ?_
      have := h _ (List.mem_map_of_mem hA); have := hφ A; have := hm A hA
      unfold LastPointFixedBase.cp
      omega
  · refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) hpm
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i + 1, Nat.succ_le_of_lt hi, rfl⟩
  · rw [List.map_map, show T ∘ φ = fun A => t A.1 A.2 from funext hT]
    exact hcm

section
variable {I : Type} {n : ℕ} (e : Fin (n + 1) ≃ I)

def LastPointFixedBase.S (b c : ℕ) : Set I := e '' {k | b ≤ k.1 ∧ k.1 < c}

theorem LastPointFixedBase.mem (b c : ℕ) (i : I) :
    i ∈ LastPointFixedBase.S e b c ↔ b ≤ (e.symm i).1 ∧ (e.symm i).1 < c := by
  simp [LastPointFixedBase.S, Equiv.image_eq_preimage_symm]

theorem LastPointFixedBase.compatibleSets_of_compatibleIndices {b c b' c' : ℕ} (h : LastPointFixedBase.cp b c b' c') :
    AreCompatibleSets (LastPointFixedBase.S e b c) (LastPointFixedBase.S e b' c') := by
  rcases h with h | h | h
  · exact .inl fun i => by simp only [LastPointFixedBase.mem]; omega
  · exact .inr (.inl fun i => by simp only [LastPointFixedBase.mem]; omega)
  · exact .inr (.inr (Set.disjoint_left.2 fun i => by simp only [LastPointFixedBase.mem]; omega))

theorem LastPointFixedBase.compatibleIndices_of_compatibleSets {b c b' c' : ℕ} (h1 : b < c) (h2 : c ≤ n + 1) (h3 : b' < c') (h4 : c' ≤ n + 1)
    (h : AreCompatibleSets (LastPointFixedBase.S e b c) (LastPointFixedBase.S e b' c')) : LastPointFixedBase.cp b c b' c' := by
  unfold LastPointFixedBase.cp
  rw [AreCompatibleSets, Set.disjoint_left] at h
  rcases h with h | h | h <;>
  · have a1 := @h (e ⟨b, by omega⟩)
    have a2 := @h (e ⟨c - 1, by omega⟩)
    have a3 := @h (e ⟨b', by omega⟩)
    have a4 := @h (e ⟨c' - 1, by omega⟩)
    simp only [LastPointFixedBase.mem, Equiv.symm_apply_apply] at a1 a2 a3 a4
    omega

variable {o : I ↪ ℝ} (ho : ∀ i j, o i ≤ o j ↔ (e.symm i).1 ≤ (e.symm j).1)
include ho

theorem LastPointFixedBase.interval_indexSet (b c : ℕ) : Itv o (LastPointFixedBase.S e b c) := by
  intro i hi k hk j h1 h2
  simp only [LastPointFixedBase.mem, ho] at *
  omega

theorem LastPointFixedBase.ex {A : Set I} (hA : Itv o A) (hne : A.Nonempty) :
    ∃ b c, b < c ∧ c ≤ n + 1 ∧ A = LastPointFixedBase.S e b c := by
  have : Finite I := Finite.of_equiv _ e
  obtain ⟨i, hi, h1⟩ := Set.exists_min_image A (fun i => (e.symm i).1) A.toFinite hne
  obtain ⟨k, hk, h2⟩ := Set.exists_max_image A (fun i => (e.symm i).1) A.toFinite hne
  refine ⟨(e.symm i).1, (e.symm k).1 + 1, Nat.lt_succ_of_le (h1 k hk), (e.symm k).2, ?_⟩
  ext j
  rw [LastPointFixedBase.mem]
  exact ⟨fun h => ⟨h1 j h, Nat.lt_succ_of_le (h2 j h)⟩,
    fun h => hA i hi k hk j ((ho _ _).2 h.1) ((ho _ _).2 (Nat.le_of_lt_succ h.2))⟩

theorem LastPointFixedBase.list {P : Type} [Group P] (g : Set I → P)
    (hg : ∀ A : Set I, A.Subsingleton ∨ A = Set.univ → g A = 1) (L : List (Set I))
    (hL : ∀ A ∈ L, Itv o A) : ∃ L0 : List (ℕ × ℕ),
    (L0.map fun A => g (LastPointFixedBase.S e A.1 A.2)).prod = (L.map g).prod ∧
    (∀ B ∈ L0, (B.1 < B.2 ∧ B.2 ≤ n + 1) ∧ LastPointFixedBase.S e B.1 B.2 ∈ L ∧
      ¬((LastPointFixedBase.S e B.1 B.2).Subsingleton ∨ LastPointFixedBase.S e B.1 B.2 = Set.univ)) ∧
    ∀ A ∈ L, (A.Subsingleton ∨ A = Set.univ) ∨ ∃ B ∈ L0, A = LastPointFixedBase.S e B.1 B.2 := by
  induction L with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons A L ih =>
    obtain ⟨L0, h1, h2, h3⟩ := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have h2' := fun B hB => And.intro (h2 B hB).1
      (And.intro (List.mem_cons_of_mem A (h2 B hB).2.1) (h2 B hB).2.2)
    by_cases h : A.Subsingleton ∨ A = Set.univ
    · exact ⟨L0, by simp [h1, hg A h], h2', List.forall_mem_cons.2 ⟨.inl h, h3⟩⟩
    · obtain ⟨b, c, hb, hc, rfl⟩ := LastPointFixedBase.ex e ho (hL A List.mem_cons_self)
        (Set.not_subsingleton_iff.1 fun h' => h (.inl h')).nonempty
      refine ⟨(b, c) :: L0, by simp [h1],
        List.forall_mem_cons.2 ⟨⟨⟨hb, hc⟩, List.mem_cons_self, h⟩, h2'⟩,
        List.forall_mem_cons.2 ⟨.inr ⟨_, List.mem_cons_self, rfl⟩, fun A hA => ?_⟩⟩
      exact (h3 A hA).imp_right fun ⟨B, hB, h⟩ => ⟨B, List.mem_cons_of_mem _ hB, h⟩
end

theorem LastPointFixedBase.Cp_of_subsingleton_or_univ {I : Type} {A : Set I} (h : A.Subsingleton ∨ A = Set.univ) (B : Set I) :
    AreCompatibleSets A B := by
  rcases h with h | rfl
  · by_cases hd : Disjoint A B
    · exact .inr (.inr hd)
    · obtain ⟨i, hi, hB⟩ := Set.not_disjoint_iff.1 hd
      exact .inl fun j hj => h hi hj ▸ hB
  · exact .inr (.inl (Set.subset_univ _))

theorem LastPointFixedBase.last_point_fixed_base (H : PureBraidPremises) : LastPointFixedGroupBase := by
  intro I _ o L a g u k ⟨hg, hlam, hL⟩ hu hk hp p hpm hcm
  by_cases hI : Nat.card I ≤ 2
  · have h1 : p ∈ ProfiniteFundamentalGroup a := hpm.1
    rw [(H.on I a a).1 hI, Subgroup.mem_bot] at h1
    exact h1 ▸ Subgroup.one_mem _
  obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n + 1 := ⟨Nat.card I - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) ≃ I, StrictMono (o ∘ e) := hn ▸ FiniteOrderEnumeration.sort o
  have ho : ∀ i j, o i ≤ o j ↔ (e.symm i).1 ≤ (e.symm j).1 := fun i j => by
    have := he.le_iff_le (a := e.symm i) (b := e.symm j)
    simpa using this
  have hun : (e.symm u).1 = n := by
    have h1 := (ho _ _).1 (hu (e (Fin.last n)))
    have h2 := (e.symm u).2
    simp only [Equiv.symm_apply_apply, Fin.val_last] at h1
    omega
  have hiu : ∀ i, i = u ↔ (e.symm i).1 = n := fun i =>
    ⟨fun h => h ▸ hun, fun h => e.symm.injective (Fin.ext (h.trans hun.symm))⟩
  have hul : e (Fin.last n) = u := (hiu _).2 (by simp)
  have hg1 := ((H.fr I o a).2.2 g hg).2.1
  obtain ⟨s1, s2, s3, s4, -⟩ := H.sb I n e o a g (by omega) he hg
  obtain ⟨L0, h1, h2, h3⟩ := LastPointFixedBase.list e ho g hg1 L hL
  rw [hul] at s3
  rw [← s3] at hpm
  refine LastPointFixedBase.core H.h2.fx1 n (fun b c => g (LastPointFixedBase.S e b c))
    (fun i => g (LastPointFixedBase.S e i (n + 1)) * (g (LastPointFixedBase.S e i n))⁻¹) (fun _ => rfl) ?_
    (fun b c b' c' h => s1 _ _ (LastPointFixedBase.interval_indexSet e ho _ _) (LastPointFixedBase.interval_indexSet e ho _ _) (LastPointFixedBase.compatibleSets_of_compatibleIndices e h))
    s2 s4 L0 (fun A hA => (h2 A hA).1)
    (fun A hA B hB => LastPointFixedBase.compatibleIndices_of_compatibleSets e (h2 A hA).1.1 (h2 A hA).1.2 (h2 B hB).1.1 (h2 B hB).1.2
      (hlam _ (h2 A hA).2.1 _ (h2 B hB).2.1)) ?_ _ (Subgroup.isClosed_topologicalClosure _) ?_
    k hk p hpm (by rw [h1]; exact hcm)
  · have : ∀ c, g (LastPointFixedBase.S e n c) = 1 := fun c => hg1 _ (.inl fun i hi j hj => by
      rw [LastPointFixedBase.mem] at hi hj
      have := (e.symm i).2; have := (e.symm j).2
      exact e.symm.injective (Fin.ext (by omega)))
    simp [this]
  · rcases hp with hp | ⟨d, hd, hp⟩
    · refine .inl fun A hA => ?_
      obtain ⟨b1, b2, b3⟩ := h2 A hA
      by_contra hc
      refine b3 ((hp _ b2 (by rw [LastPointFixedBase.mem]; omega)).imp_left fun h => ?_)
      rw [h]; exact Set.subsingleton_singleton
    · have d1 := (e.symm d).2
      have d2 := mt (hiu d).2 hd
      refine .inr ⟨(e.symm d).1, by omega, fun A hA => ?_⟩
      obtain ⟨b1, b2, b3⟩ := h2 A hA
      have := hp _ b2 (Set.not_subsingleton_iff.1 fun h => b3 (.inl h))
      simp only [LastPointFixedBase.mem] at this
      omega
  · intro j hj h
    have hd : LastPointFixedBase.S e j (n + 1) \ {u} = LastPointFixedBase.S e j n := by
      ext i
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, LastPointFixedBase.mem, hiu]
      omega
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨LastPointFixedBase.S e j (n + 1), by rw [LastPointFixedBase.mem]; omega, LastPointFixedBase.interval_indexSet e ho _ _, fun A hA => ?_,
        by rw [hd]⟩)
    rw [hd]
    rcases h3 A hA with h4 | ⟨B, hB, rfl⟩
    · exact ⟨LastPointFixedBase.Cp_of_subsingleton_or_univ h4 _, LastPointFixedBase.Cp_of_subsingleton_or_univ h4 _⟩
    · exact ⟨LastPointFixedBase.compatibleSets_of_compatibleIndices e (h B hB).1, LastPointFixedBase.compatibleSets_of_compatibleIndices e (h B hB).2⟩

end PadicSections.GrothendieckTeichmullerTheory
end
