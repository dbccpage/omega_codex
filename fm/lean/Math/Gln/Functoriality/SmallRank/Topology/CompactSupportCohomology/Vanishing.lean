import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.CellOrientation
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.ClusterValuesTranslates
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CompactSupportVanishingBoxes
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting ArithmeticGroupCohomology.CoboundaryZigzag

theorem dir_mem {M T Λ : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] {A : Set T} (W : T → Submodule Λ M)
    {a : T} (ha : a ∈ A) (hd : ∀ s ∈ A, ∀ t ∈ A, ∃ r ∈ A, W s ≤ W r ∧ W t ≤ W r) {f : M}
    (hf : f ∈ ⨆ C ∈ A, W C) : ∃ C ∈ A, f ∈ W C := by
  let P : Submodule Λ M :=
    { carrier := {f | ∃ C ∈ A, f ∈ W C}
      add_mem' := by
        rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        obtain ⟨r, hr, h1, h2⟩ := hd s hs t ht
        exact ⟨r, hr, (W r).add_mem (h1 hx) (h2 hy)⟩
      zero_mem' := ⟨a, ha, (W a).zero_mem⟩
      smul_mem' := by
        rintro c x ⟨s, hs, hx⟩
        exact ⟨s, hs, (W s).smul_mem c hx⟩ }
  have h : (⨆ C ∈ A, W C) ≤ P := iSup₂_le fun C hC x hx => ⟨C, hC, hx⟩
  exact h hf

section fibre
variable {D Λ : Type} [CommRing Λ] [TopologicalSpace D]

def SuppIn {q : ℕ} (V : Set D) (f : AlexanderSpanierCochain₂ Unit D Λ q) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ V ∧ ∀ x, x ∉ K → VanishesNearDiagonal₂ f ((), x)

theorem mem_compactSupport_iff_suppIn {q : ℕ} {V : Set D} {f : AlexanderSpanierCochain₂ Unit D Λ q} : f ∈ compactSupportCochains Λ V q ↔ SuppIn V f := by
  constructor
  · intro hf
    obtain ⟨C, ⟨hC, hCV⟩, h⟩ := dir_mem (A := {C | IsCompact C ∧ C ⊆ V}) (fun C => locallyZeroCochains Λ Cᶜ q) (a := ∅)
      ⟨isCompact_empty, Set.empty_subset _⟩
      (fun s hs t ht => ⟨s ∪ t, ⟨hs.1.union ht.1, Set.union_subset hs.2 ht.2⟩,
        fun f hf p hp => hf p fun h => hp (Or.inl h), fun f hf p hp => hf p fun h => hp (Or.inr h)⟩) hf
    exact ⟨C, hC, hCV, fun x hx => h ((), x) hx⟩
  · rintro ⟨K, hK, hKV, h⟩
    have h' : f ∈ locallyZeroCochains Λ Kᶜ q := fun p hp => h p.2 hp
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | IsCompact C ∧ C ⊆ V}) => locallyZeroCochains Λ Cᶜ q) K ⟨hK, hKV⟩ le_rfl) h'

theorem compactSupport_mono {V V' : Set D} (h : V ⊆ V') {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} (hf : f ∈ compactSupportCochains Λ V q) :
    f ∈ compactSupportCochains Λ V' q := by
  obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 hf
  exact mem_compactSupport_iff_suppIn.2 ⟨K, hK, hKV.trans h, hv⟩

theorem differential_mem_compactSupport {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} (hf : f ∈ compactSupportCochains Λ V q) :
    dif q f ∈ compactSupportCochains Λ V (q + 1) := by
  obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 hf
  have h' : f ∈ van Λ {p : Unit × D | p.2 ∈ Kᶜ} q := fun p hp => hv p.2 hp
  exact mem_compactSupport_iff_suppIn.2 ⟨K, hK, hKV, fun x hx => dif_van h' ((), x) hx⟩

theorem mem_compactSupport_inter [T2Space D] {V₁ V₂ : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} (h₁ : f ∈ compactSupportCochains Λ V₁ q)
    (h₂ : f ∈ compactSupportCochains Λ V₂ q) : f ∈ compactSupportCochains Λ (V₁ ∩ V₂) q := by
  obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 h₁
  obtain ⟨L, hL, hLV, hw⟩ := mem_compactSupport_iff_suppIn.1 h₂
  refine mem_compactSupport_iff_suppIn.2 ⟨K ∩ L, hK.inter hL, Set.inter_subset_inter hKV hLV, fun x hx => ?_⟩
  by_cases h : x ∈ K
  · exact hw x fun h' => hx ⟨h, h'⟩
  · exact hv x h

theorem exists_add_of_mem_compactSupport_union [T2Space D] {V₁ V₂ : Set D} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂) {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q}
    (hf : f ∈ compactSupportCochains Λ (V₁ ∪ V₂) q) : ∃ a ∈ compactSupportCochains Λ V₁ q, ∃ b ∈ compactSupportCochains Λ V₂ q, f = a + b := by
  obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 hf
  have hdis : Disjoint (K \ V₂) (K \ V₁) := Set.disjoint_left.2 fun x h2 h1 =>
    (hKV h2.1).elim h1.2 h2.2
  obtain ⟨A, B, oA, oB, hA, hB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (hK.diff o₂) (hK.diff o₁) hdis
  refine ⟨cut (fun p => p.2 ∈ A) f, mem_compactSupport_iff_suppIn.2 ⟨K \ B, hK.diff oB, ?_, ?_⟩,
    cut (fun p => ¬ p.2 ∈ A) f, mem_compactSupport_iff_suppIn.2 ⟨K \ A, hK.diff oA, ?_, ?_⟩, cut_add _ f⟩
  · rintro x ⟨hx, hxB⟩
    by_contra h
    exact hxB (hB ⟨hx, h⟩)
  · intro x hx
    apply vanishesNearDiagonal_cut₂
    by_cases hxK : x ∈ K
    · have hxB : x ∈ B := by
        by_contra h
        exact hx ⟨hxK, h⟩
      right
      filter_upwards [oB.mem_nhds hxB] with y hy hyA
      exact Set.disjoint_left.1 hAB hyA hy
    · exact Or.inl (hv x hxK)
  · rintro x ⟨hx, hxA⟩
    by_contra h
    exact hxA (hA ⟨hx, h⟩)
  · intro x hx
    apply vanishesNearDiagonal_cut₂
    by_cases hxK : x ∈ K
    · have hxA : x ∈ A := by
        by_contra h
        exact hx ⟨hxK, h⟩
      right
      filter_upwards [oA.mem_nhds hxA] with y hy hyA
      exact hyA hy
    · exact Or.inl (hv x hxK)

variable (Λ) in
def Good (n : ℕ) (V : Set D) : Prop := ∀ m, n ≤ m → ∀ c : AlexanderSpanierCochain₂ Unit D Λ (m + 1), c ∈ compactSupportCochains Λ V (m + 1) →
  dif (m + 1) c = 0 → ∃ g ∈ compactSupportCochains Λ V m, dif m g = c

theorem good_union [T2Space D] {n : ℕ} {V₁ V₂ : Set D} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂) (h₁ : Good Λ n V₁)
    (h₂ : Good Λ n V₂) (h₁₂ : Good Λ n (V₁ ∩ V₂)) : Good Λ n (V₁ ∪ V₂) := by
  intro m hm c hc hd
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_compactSupport_union o₁ o₂ hc
  have hab : dif (m + 1) a = -dif (m + 1) b := by
    rw [map_add] at hd
    exact eq_neg_of_add_eq_zero_left hd
  have hda : dif (m + 1) a ∈ compactSupportCochains Λ (V₁ ∩ V₂) (m + 2) :=
    mem_compactSupport_inter (differential_mem_compactSupport ha) (by rw [hab]; exact Submodule.neg_mem _ (differential_mem_compactSupport hb))
  obtain ⟨e, he, hde⟩ := h₁₂ (m + 1) (by omega) (dif (m + 1) a) hda (dif_dif _ _)
  obtain ⟨a', ha', hda'⟩ := h₁ m hm (a - e) (Submodule.sub_mem _ ha (compactSupport_mono Set.inter_subset_left he))
    (by rw [map_sub, hde, sub_self])
  obtain ⟨b', hb', hdb'⟩ := h₂ m hm (b + e) (Submodule.add_mem _ hb (compactSupport_mono Set.inter_subset_right he))
    (by rw [map_add, hde, hab, add_neg_cancel])
  refine ⟨a' + b', Submodule.add_mem _ (compactSupport_mono Set.subset_union_left ha')
    (compactSupport_mono Set.subset_union_right hb'), ?_⟩
  rw [map_add, hda', hdb']
  abel

def IsBoxOrEmpty {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) (V : Set D) : Prop := IsBox e V ∨ V = ∅

theorem box_inter {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} {V W : Set D} (hV : IsBoxOrEmpty e V) (hW : IsBoxOrEmpty e W) :
    IsBoxOrEmpty e (V ∩ W) := by
  rcases hV with (rfl | ⟨a, b, hab, rfl⟩) | rfl
  · simpa using hW
  · rcases hW with (rfl | ⟨c, d, hcd, rfl⟩) | rfl
    · rw [Set.inter_univ]
      exact Or.inl (Or.inr ⟨a, b, hab, rfl⟩)
    · by_cases h : ∀ i, max (a i) (c i) < min (b i) (d i)
      · refine Or.inl (Or.inr ⟨_, _, h, ?_⟩)
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨h1, h2⟩ i
          exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
        · intro h
          exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
      · refine Or.inr (Set.eq_empty_of_forall_notMem ?_)
        rintro x ⟨h1, h2⟩
        apply h
        intro i
        exact (max_lt (h1 i).1 (h2 i).1).trans (lt_min (h1 i).2 (h2 i).2)
    · simp [IsBoxOrEmpty]
  · simp [IsBoxOrEmpty]

theorem box_open {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} {V : Set D} (hV : IsBoxOrEmpty e V) : IsOpen V := by
  rcases hV with (rfl | ⟨a, b, hab, rfl⟩) | rfl
  · exact isOpen_univ
  · rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).comp e.continuous)
  · exact isOpen_empty

theorem good_base {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} {I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ}
    (hO : IsOrientation e I₀) (hE : IsExactFamily₂ (van Λ (Set.univ : Set (Unit × D)))) {V : Set D} (hV : IsBoxOrEmpty e V) :
    Good Λ n V := by
  intro m hm c hc hd
  rcases hV with hV | rfl
  · obtain ⟨g, hg, h⟩ := hO.other V hV (m + 1) (by omega) ⟨hc, LinearMap.mem_ker.2 hd⟩
    exact ⟨g, hg, h⟩
  · obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 hc
    obtain rfl : K = ∅ := Set.subset_empty_iff.1 hKV
    obtain ⟨g, hg, h⟩ := hE (m + 1) ⟨fun p _ => hv p.2 (Set.notMem_empty _), LinearMap.mem_ker.2 hd⟩
    exact ⟨g, mem_compactSupport_iff_suppIn.2 ⟨∅, isCompact_empty, subset_rfl, fun x _ => hg ((), x) trivial⟩, h⟩

theorem good_list [T2Space D] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} (hb : ∀ V, IsBoxOrEmpty e V → Good Λ n V) (k : ℕ) :
    ∀ l : List (Set D), l.length = k → (∀ B ∈ l, IsBoxOrEmpty e B) → Good Λ n (⋃ B ∈ l, B) := by
  induction k with
  | zero =>
    intro l hl _
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa using hb ∅ (Or.inr rfl)
  | succ k ih =>
    intro l hl hB
    obtain ⟨B, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hBB : IsBoxOrEmpty e B := hB B (by simp)
    have ht : ∀ B' ∈ t, IsBoxOrEmpty e B' := fun B' h => hB B' (by simp [h])
    have hu : (⋃ B' ∈ B :: t, B') = B ∪ ⋃ B' ∈ t, B' := by
      ext x
      simp
    have hi : B ∩ (⋃ B' ∈ t, B') = ⋃ B' ∈ t.map (B ∩ ·), B' := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨h, B', h', hx⟩
        exact ⟨B ∩ B', ⟨B', h', rfl⟩, h, hx⟩
      · rintro ⟨_, ⟨B', h', rfl⟩, h, hx⟩
        exact ⟨h, B', h', hx⟩
    rw [hu]
    refine good_union (box_open hBB) (isOpen_iUnion fun B' => isOpen_iUnion fun h => box_open (ht B' h))
      (hb B hBB) (ih t (by simpa using hl) ht) ?_
    rw [hi]
    refine ih _ (by simpa using hl) ?_
    intro B' h
    obtain ⟨B'', h', rfl⟩ := List.mem_map.1 h
    exact box_inter hBB (ht B'' h')

theorem exists_box {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) {V : Set D} (hV : IsOpen V) {x : D} (hx : x ∈ V) :
    ∃ B, IsBoxOrEmpty e B ∧ B ∈ 𝓝 x ∧ B ⊆ V := by
  have ho : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho (e x) (by simpa using hx)
  have hB : IsBoxOrEmpty e {z : D | ∀ i, e z i ∈ Set.Ioo (e x i - r) (e x i + r)} :=
    Or.inl (Or.inr ⟨_, _, fun i => by linarith, rfl⟩)
  refine ⟨_, hB, (box_open hB).mem_nhds fun i => ⟨by linarith, by linarith⟩, fun z hz => ?_⟩
  have hz' : e z ∈ Metric.ball (e x) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  simpa using hball hz'

theorem good_open [T2Space D] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} (hb : ∀ V, IsBoxOrEmpty e V → Good Λ n V) {V : Set D}
    (hV : IsOpen V) : Good Λ n V := by
  intro m hm c hc hd
  obtain ⟨K, hK, hKV, hv⟩ := mem_compactSupport_iff_suppIn.1 hc
  have hx : ∀ x, ∃ B, x ∈ V → IsBoxOrEmpty e B ∧ B ∈ 𝓝 x ∧ B ⊆ V := fun x => by
    by_cases h : x ∈ V
    · obtain ⟨B, hB⟩ := exists_box e hV h
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose B hB using hx
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover B fun x h => (hB x (hKV h)).2.1
  have hl : ∀ B' ∈ t.toList.map B, IsBoxOrEmpty e B' ∧ B' ⊆ V := by
    intro B' h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := hB x (hKV (ht x (by simpa using hx)))
    exact ⟨this.1, this.2.2⟩
  have hW : K ⊆ ⋃ B' ∈ t.toList.map B, B' := by
    intro x h
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov h)
    exact Set.mem_iUnion₂.2 ⟨B y, List.mem_map.2 ⟨y, by simpa using hy, rfl⟩, hxy⟩
  obtain ⟨g, hg, h⟩ := good_list hb _ _ rfl (fun B' h => (hl B' h).1) m hm c (mem_compactSupport_iff_suppIn.2 ⟨K, hK, hW, hv⟩) hd
  exact ⟨g, compactSupport_mono (Set.iUnion₂_subset fun B' h => (hl B' h).2) hg, h⟩
end fibre
end ModularityOverCMFields.CompactSupportVanishingBoxes
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CompactSupportVanishingBoxes
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting

theorem exact_vanishing_univ_cell {D Λ : Type} [CommRing Λ] [TopologicalSpace D] (hA : Acyc) {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) :
    IsExactFamily₂ (van Λ (Set.univ : Set (Unit × D))) := by
  have : T2Space D := e.isEmbedding.t2Space
  have : LocallyCompactSpace D := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology D := e.isEmbedding.secondCountableTopology
  refine hA Unit D Λ Set.univ (fun _ => by simp) (fun _ => ⟨e.symm 0, trivial⟩) fun σ C hC _ => ?_
  obtain ⟨R, hR⟩ := (hC.image e.continuous).isBounded.subset_closedBall (0 : Fin n → ℝ)
  have h0 : (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) (max R 0) :=
    Metric.mem_closedBall_self (le_max_right _ _)
  refine ⟨e.symm '' Metric.closedBall 0 (max R 0), (isCompact_closedBall _ _).image e.symm.continuous,
    fun x hx => ⟨e x, Metric.closedBall_subset_closedBall (le_max_left _ _) (hR ⟨x, hx, rfl⟩), by simp⟩,
    fun _ _ => by simp, n, e, e.isEmbedding, e.symm 0, ⟨0, h0, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ z hz
  simp only [Homeomorph.apply_symm_apply] at hz
  exact ⟨e.symm z, ⟨z, (convex_closedBall _ _).segment_subset h0 hy hz, rfl⟩, by simp⟩
end ModularityOverCMFields.CompactSupportVanishingBoxes

namespace ArithmeticGroupCohomology.Top
open ModularityOverCMFields.CompactSupportVanishingBoxes ArithmeticGroupCohomology.DiagonalVanishingSplitting

theorem hcTop (hB : Box) (hA : Acyc) : HcTop := by
  intro S D Λ _ _ n ⟨e⟩ U hU q hq c hc
  obtain ⟨I₀, hO, -⟩ := hB D Λ n e
  have : T2Space D := e.isEmbedding.t2Space
  have hb : ∀ V, IsBoxOrEmpty e V → Good Λ n V := fun V hV => good_base hO (exact_vanishing_univ_cell hA e) hV
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨hcP, hcd⟩ := hc
  have hcd' := LinearMap.mem_ker.1 hcd
  obtain ⟨C, ⟨hC, hCU⟩, hv⟩ := dir_mem (A := {C : Set (S × D) | Cpc C ∧ C ⊆ U})
    (fun C => van Λ Cᶜ (m + 1)) (a := ∅) ⟨compactSupportSet_empty₂, Set.empty_subset _⟩
    (fun s hs t ht => ⟨s ∪ t, ⟨compactSupportSet_union₂ hs.1 ht.1, Set.union_subset hs.2 ht.2⟩,
      fun f hf p hp => hf p fun h => hp (Or.inl h), fun f hf p hp => hf p fun h => hp (Or.inr h)⟩) hcP
  let V : S → Set D := fun σ => {x | σ ∈ Prod.fst '' C ∧ (σ, x) ∈ U}
  have hVo : ∀ σ, IsOpen (V σ) := fun σ => by
    by_cases h : σ ∈ Prod.fst '' C
    · have hE : V σ = {x | (σ, x) ∈ U} := Set.ext fun x => ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
      rw [hE]
      exact hU σ
    · have hE : V σ = ∅ := Set.eq_empty_of_forall_notMem fun x a => h a.1
      rw [hE]
      exact isOpen_empty
  have key : ∀ σ, ∃ g : AlexanderSpanierCochain₂ Unit D Λ m, g ∈ compactSupportCochains Λ (V σ) m ∧ dif m g = fun _ => c σ := fun σ => by
    refine good_open hb (hVo σ) m (by omega) (fun _ => c σ)
      (mem_compactSupport_iff_suppIn.2 ⟨{x | (σ, x) ∈ C}, hC.2 σ, fun x hx => ⟨⟨_, hx, rfl⟩, hCU hx⟩, fun x hx => hv (σ, x) hx⟩) ?_
    funext u
    exact congrFun hcd' σ
  choose g hg hdg using key
  have hs := fun σ => mem_compactSupport_iff_suppIn.1 (hg σ)
  choose K hK hKV hKv using hs
  refine Submodule.mem_map.2 ⟨fun σ => g σ (), (le_iSup₂_of_le
    (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}) => van Λ Cᶜ m) {p | p.2 ∈ K p.1}
    ⟨⟨hC.1.subset ?_, fun σ => hK σ⟩, ?_⟩ le_rfl) ?_, ?_⟩
  · rintro σ ⟨p, hp, rfl⟩
    exact (hKV p.1 hp).1
  · intro p hp
    exact (hKV p.1 hp).2
  · intro p hp
    exact hKv p.1 p.2 hp
  · funext σ
    exact congrFun (hdg σ) ()
end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter ArithmeticGroupCohomology.Top
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CompactSupportGluing
variable {S D Λ : Type} [CommRing Λ] [TopologicalSpace D] {q : ℕ}

theorem mem_bsup {M ι : Type} [AddCommGroup M] [Module Λ M] (A : Set ι) (P : ι → Submodule Λ M)
    (hne : A.Nonempty) (hd : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, P a ≤ P c ∧ P b ≤ P c) {x : M}
    (hx : x ∈ ⨆ a ∈ A, P a) : ∃ a ∈ A, x ∈ P a := by
  rw [iSup_subtype'] at hx
  have : Nonempty A := hne.to_subtype
  obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc, h1, h2⟩ := hd a ha b hb
    exact ⟨⟨c, hc⟩, h1, h2⟩)).1 hx
  exact ⟨a, a.2, ha⟩

theorem van_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : van Λ V q ≤ van Λ U q :=
  fun _ hf p hp => hf p (h hp)

theorem compactSupportSet_empty : Cpc (∅ : Set (S × D)) := ⟨by simp, fun _ => by simp⟩

theorem compactSupportSet_union {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∪ C') :=
  ⟨by rw [Set.image_union]; exact h.1.union h'.1, fun σ => (h.2 σ).union (h'.2 σ)⟩

theorem mem_compactSupportCochains {c : AlexanderSpanierCochain₂ S D Λ q} : c ∈ compactCochains S D Λ q ↔ ∃ C : Set (S × D), Cpc C ∧ c ∈ van Λ Cᶜ q := by
  constructor
  · intro hc
    exact mem_bsup {C : Set (S × D) | Cpc C} (fun C => van Λ Cᶜ q) ⟨∅, compactSupportSet_empty⟩
      (fun a ha b hb => ⟨a ∪ b, compactSupportSet_union ha hb,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_left) q,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_right) q⟩) hc
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set (S × D)) (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ Cᶜ q)
      C hC le_rfl) h

theorem vanishing_compl_mono₂ {K K' : Set D} (h : K' ⊆ K) (q : ℕ) : locallyZeroCochains Λ K'ᶜ q ≤ locallyZeroCochains Λ Kᶜ q :=
  fun _ hf p hp => hf p fun hm => hp (h hm)

theorem mem_compactSupport_univ {c : AlexanderSpanierCochain₂ Unit D Λ q} :
    c ∈ compactSupportCochains Λ (Set.univ : Set D) q ↔ ∃ K : Set D, IsCompact K ∧ c ∈ locallyZeroCochains Λ Kᶜ q := by
  constructor
  · intro hc
    obtain ⟨K, hK, h⟩ := mem_bsup {C : Set D | IsCompact C ∧ C ⊆ Set.univ} (fun C => locallyZeroCochains Λ Cᶜ q)
      ⟨∅, isCompact_empty, Set.empty_subset _⟩
      (fun a ha b hb => ⟨a ∪ b, ⟨ha.1.union hb.1, Set.subset_univ _⟩,
        vanishing_compl_mono₂ Set.subset_union_left q, vanishing_compl_mono₂ Set.subset_union_right q⟩) hc
    exact ⟨K, hK.1, h⟩
  · rintro ⟨K, hK, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set D) (_ : C ∈ {C : Set D | IsCompact C ∧ C ⊆ Set.univ}) =>
      locallyZeroCochains Λ Cᶜ q) K ⟨hK, Set.subset_univ _⟩ le_rfl) h

def fb (c : AlexanderSpanierCochain₂ S D Λ q) (σ : S) : AlexanderSpanierCochain₂ Unit D Λ q := fun _ => c σ

theorem fb_mem_cpt0 {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (σ : S) : fb c σ ∈ compactSupportCochains Λ (Set.univ : Set D) q := by
  obtain ⟨C, hC, h⟩ := mem_compactSupportCochains.1 hc
  exact mem_compactSupport_univ.2 ⟨{x | (σ, x) ∈ C}, hC.2 σ, fun p hp => h (σ, p.2) hp⟩

theorem dif_fb_eq_zero {c : AlexanderSpanierCochain₂ S D Λ q} (hc : dif q c = 0) (σ : S) : dif q (fb c σ) = 0 := by
  funext _ x
  exact congrFun (congrFun hc σ) x

theorem fb_mem_cyc {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ cyc (compactCochains S D Λ) q) (σ : S) :
    fb c σ ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) q :=
  ⟨fb_mem_cpt0 hc.1 σ, LinearMap.mem_ker.2 (dif_fb_eq_zero (LinearMap.mem_ker.1 hc.2) σ)⟩

theorem fb_mem_van0 {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} (h : c ∈ van Λ Cᶜ q) {σ : S} (hσ : σ ∉ Prod.fst '' C) :
    fb c σ ∈ locallyZeroCochains Λ (Set.univ : Set D) q :=
  fun p _ => h (σ, p.2) fun hm => hσ ⟨_, hm, rfl⟩

theorem dif_congr {S' : Type} {c : AlexanderSpanierCochain₂ S D Λ q} {c' : AlexanderSpanierCochain₂ S' D Λ q} {σ : S} {σ' : S'} (h : c σ = c' σ') :
    dif q c σ = dif q c' σ' := by
  funext x
  simp [dif, h]

theorem exact_vanishing_univ_of_acyclic (hA : Acyc) {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) :
    IsExactFamily₂ (van Λ (Set.univ : Set (S × D))) := by
  have : T2Space D := e.isEmbedding.t2Space
  have : LocallyCompactSpace D := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology D := e.isEmbedding.secondCountableTopology
  refine hA S D Λ Set.univ (fun _ => by simp) (fun _ => ⟨e.symm 0, trivial⟩) fun σ C hC _ => ?_
  obtain ⟨R, hR, hs⟩ := (hC.image e.continuous).isBounded.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  have him : e '' (e ⁻¹' Metric.closedBall 0 R) = Metric.closedBall 0 R :=
    Set.image_preimage_eq _ e.surjective
  refine ⟨e ⁻¹' Metric.closedBall 0 R, ?_, fun x hx => hs ⟨x, hx, rfl⟩, fun _ _ => trivial, n, e,
    e.isEmbedding, e.symm 0, ?_, fun y hy => ?_⟩
  · rw [← e.image_symm]
    exact (isCompact_closedBall 0 R).image e.symm.continuous
  · simp [hR.le]
  · rw [him]
    exact (convex_closedBall 0 R).segment_subset (by simp [hR.le]) hy

theorem glue (hE : IsExactFamily₂ (van Λ (Set.univ : Set (S × D)))) {c : AlexanderSpanierCochain₂ S D Λ q}
    (hc : c ∈ cyc (compactCochains S D Λ) q)
    (hb : ∀ σ, fb c σ ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) q) : c ∈ coboundaryFamily₂ (compactCochains S D Λ) q := by
  cases q with
  | zero =>
    have : c = 0 := by
      funext σ
      exact congrFun (show fb c σ = 0 from hb σ) ()
    rw [this]; exact zero_mem _
  | succ q =>
    obtain ⟨C, hC, hv⟩ := mem_compactSupportCochains.1 hc.1
    have hker : dif (q + 1) c = 0 := LinearMap.mem_ker.1 hc.2
    set F : Set S := Prod.fst '' C with hF
    let c' : AlexanderSpanierCochain₂ S D Λ (q + 1) := fun σ => if σ ∈ F then 0 else c σ
    have hc' : c' ∈ cyc (van Λ (Set.univ : Set (S × D))) (q + 1) := by
      refine ⟨fun p _ => ?_, LinearMap.mem_ker.2 ?_⟩
      · by_cases hp : p.1 ∈ F
        · simp [c', hp]
        · simpa [c', hp] using hv p fun hm => hp ⟨_, hm, rfl⟩
      · funext σ
        by_cases hσ : σ ∈ F
        · have : c' σ = (0 : AlexanderSpanierCochain₂ S D Λ (q + 1)) σ := by simp [c', hσ]
          rw [dif_congr this, map_zero]
        · have : c' σ = c σ := by simp [c', hσ]
          rw [dif_congr this, hker]
    obtain ⟨b', hb', hdb'⟩ := hE (q + 1) hc'
    have hb2 : ∀ σ, ∃ B : AlexanderSpanierCochain₂ Unit D Λ q, ∃ K : Set D, IsCompact K ∧ B ∈ locallyZeroCochains Λ Kᶜ q ∧ dif q B = fb c σ := by
      intro σ
      obtain ⟨B, hB, h⟩ := hb σ
      obtain ⟨K, hK, hBK⟩ := mem_compactSupport_univ.1 hB
      exact ⟨B, K, hK, hBK, h⟩
    choose B K hK hBK hdB using hb2
    let b : AlexanderSpanierCochain₂ S D Λ q := fun σ => if σ ∈ F then B σ () else b' σ
    refine ⟨b, mem_compactSupportCochains.2 ⟨{p | p.1 ∈ F ∧ p.2 ∈ K p.1}, ⟨hC.1.subset ?_, fun σ => ?_⟩, fun p hp => ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.1
    · by_cases hσ : σ ∈ F
      · simpa [hσ] using hK σ
      · simp [hσ]
    · by_cases h : p.1 ∈ F
      · have : p.2 ∉ K p.1 := fun hm => hp ⟨h, hm⟩
        simpa [b, h] using hBK p.1 ((), p.2) this
      · simpa [b, h] using hb' p trivial
    · funext σ
      by_cases hσ : σ ∈ F
      · have : b σ = B σ () := by simp [b, hσ]
        rw [dif_congr this]
        exact congrFun (hdB σ) ()
      · have : b σ = b' σ := by simp [b, hσ]
        rw [dif_congr this, hdb']
        simp [c', hσ]

end ModularityOverCMFields.CompactSupportGluing
end
end
section
open Topology Filter ArithmeticGroupCohomology.Top ModularityOverCMFields.CompactSupportGluing
noncomputable section
namespace ModularityOverCMFields.CompactSupportGluing
variable {S D Λ : Type} [CommRing Λ] [TopologicalSpace D]

theorem fibreIntegral_eq₂ {n : ℕ} {I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ} {c : AlexanderSpanierCochain₂ S D Λ n} {σ : S}
    (h : fb c σ ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n) : fibreIntegral₂ I₀ c σ = I₀ ⟨fb c σ, h⟩ := dif_pos h

end ModularityOverCMFields.CompactSupportGluing
namespace ArithmeticGroupCohomology.Top

theorem fib_of (hA : Acyc) : Fib := by
  intro S D Λ _ _ n e I₀ hO
  have hE : IsExactFamily₂ (van Λ (Set.univ : Set (S × D))) := exact_vanishing_univ_of_acyclic hA e
  refine ⟨fun q hq c hc => glue hE hc fun σ => hO.other _ (Or.inl rfl) q hq (fb_mem_cyc hc σ),
    fun c hc h0 => glue hE hc fun σ => ?_, fun σ => ?_, fun c hc => ?_⟩
  · have h := fb_mem_cyc hc σ
    exact hO.inj _ (Or.inl rfl) _ h h.1 (by rw [← fibreIntegral_eq₂ h]; exact h0 σ)
  · classical
    obtain ⟨c₀, hc₀, hm, hI⟩ := hO.sur _ (Or.inl rfl)
    obtain ⟨K, hK, hv⟩ := mem_compactSupport_univ.1 (hc₀.1)
    let c : AlexanderSpanierCochain₂ S D Λ n := fun τ => if τ = σ then c₀ () else 0
    have hf : fb c σ = c₀ := by
      funext u
      simp [fb, c]
    have hcc : c ∈ cyc (compactCochains S D Λ) n := by
      refine ⟨mem_compactSupportCochains.2 ⟨{p | p.1 = σ ∧ p.2 ∈ K}, ⟨(Set.finite_singleton σ).subset ?_, fun τ => ?_⟩,
        fun p hp => ?_⟩, LinearMap.mem_ker.2 ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp.1
      · by_cases h : τ = σ
        · simpa [h] using hK
        · simp [h]
      · by_cases h : p.1 = σ
        · have hn : p.2 ∉ K := fun hm => hp ⟨h, hm⟩
          simpa [c, h] using hv ((), p.2) hn
        · simp [c, h]
      · funext τ
        by_cases h : τ = σ
        · rw [h]
          have : dif n (fb c σ) = 0 := by
            rw [hf]
            exact LinearMap.mem_ker.1 hc₀.2
          exact congrFun this ()
        · have : c τ = (0 : AlexanderSpanierCochain₂ S D Λ n) τ := by simp [c, h]
          rw [dif_congr this, map_zero]
    refine ⟨c, hcc, ?_, fun τ hτ => by simp [c, hτ]⟩
    rw [fibreIntegral_eq₂ (fb_mem_cyc hcc σ)]
    have : (⟨fb c σ, fb_mem_cyc hcc σ⟩ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) = ⟨c₀, hc₀⟩ := Subtype.ext hf
    rw [this]
    exact hI
  · obtain ⟨C, hC, hv⟩ := mem_compactSupportCochains.1 hc.1
    refine hC.1.subset fun σ hσ => ?_
    by_contra hn
    apply hσ
    have h := fb_mem_cyc hc σ
    rw [fibreIntegral_eq₂ h]
    exact hO.vanish _ h (fb_mem_van0 hv hn)

end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter CategoryTheory groupHomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top

section abs
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

theorem hom_sub (X : Rep.{0} Λ Γ) [Subsingleton X.V] (j : ℕ) : Subsingleton (groupHomology X j) := by
  have h : Limits.IsZero ((inhomogeneousChains X).X j) := by
    apply ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ h)

variable {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact)

def Lmap : groupHomology X.X₃ 1 →ₗ[Λ] X.X₁.ρ.Coinvariants :=
  (h0e X.X₁).toLinearMap ∘ₗ (δ hX 1 0 rfl).hom

theorem Lmap_inj (h1 : Subsingleton (groupHomology X.X₂ 1)) : Function.Injective (Lmap hX) :=
  (h0e X.X₁).injective.comp (delta_one_zero_injective hX h1)

theorem Lmap_range (y : X.X₁.ρ.Coinvariants) :
    Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom y = 0 ↔ ∃ x, Lmap hX x = y := by
  constructor
  · intro hy
    have h1 : (map (MonoidHom.id Γ) X.f 0).hom ((h0e X.X₁).symm y) = 0 := by
      rw [h0e_symm_naturality, hy, map_zero]
    obtain ⟨x, hx⟩ := exists_delta_one_zero_eq hX _ h1
    exact ⟨x, by simp [Lmap, hx]⟩
  · rintro ⟨x, rfl⟩
    have h1 := map_delta_one_zero hX x
    have h2 := h0e_naturality X.f ((δ hX 1 0 rfl).hom x)
    rw [h1, map_zero] at h2
    exact h2.symm

theorem Lmap_nat (m : X ⟶ X) (x : groupHomology X.X₃ 1) :
    Lmap hX ((map (MonoidHom.id Γ) m.τ₃ 1).hom x) =
      Representation.Coinvariants.map X.X₁.ρ X.X₁.ρ m.τ₁.hom (Lmap hX x) := by
  simp only [Lmap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [d_nat hX hX m 1 0 rfl x, h0e_naturality]

end abs

variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {n : ℕ} (d : Dat S D Λ Γ n)

theorem subsingleton_groupHomology_coboundaryRep (q : ℕ) (hq : q ≤ n) (j : ℕ) (hj : q ≤ j) : Subsingleton (groupHomology (CoboundaryRep d q) j) := by
  induction q generalizing j with
  | zero =>
    haveI : Subsingleton (CoboundaryRep d 0).V := by
      constructor
      intro x y
      obtain ⟨c, hc, rfl⟩ := qq_surjective₃ x
      obtain ⟨c', hc', rfl⟩ := qq_surjective₃ y
      exact (subquotientMk_eq_iff _ _).2 (Submodule.sub_mem _ hc hc')
    exact hom_sub _ j
  | succ q ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_groupHomology_succ_of_shortExact (seB_shortExact d (by omega : q ≠ n)) i (d.acC q (i + 1) (by omega)) (ih (by omega) i (by omega))

include d in
theorem subsingleton_groupHomology_ofMulAction (r : ℕ) (hr : n < r) : Subsingleton (groupHomology (Rep.ofMulAction Λ Γ S) r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  exact subsingleton_groupHomology_succ_of_shortExact (seA_shortExact₂ d) j (d.acZ n le_rfl (j + 1) (by omega)) (subsingleton_groupHomology_coboundaryRep d n le_rfl j (by omega))

theorem coinvariantClass_kernelOperator {φ : S → S → Λ} (hφ : IsKer Γ φ) {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    cB d (kernelOperator₂ φ c) (kernelOperator_mem_compactSupport φ hφ.row hφ.col hc) =
      Representation.Coinvariants.map _ _ (kB d hφ (q + 1)).hom (cB d c hc) :=
  congrArg _ (subquotientMk_congr (kernelOperator_differential φ hφ.row c).symm _ _)

include d in
theorem average_kernelOperator {φ : S → S → Λ} (hφ : IsKer Γ φ) {q : ℕ} {c z : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q)
    (h : d.av q c - z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q) :
    d.av q (kernelOperator₂ φ c) - kernelOperator₂ φ z ∈ ng (Λ := Λ) (Γ := Γ) (S := S) (D := D) q := by
  have h1 := d.avNat q φ hφ c hc
  have h2 := kop_mem_neg hφ h
  rw [← kernelOperatorLinear_apply φ hφ.row, map_sub, kernelOperatorLinear_apply, kernelOperatorLinear_apply] at h2
  convert Submodule.add_mem _ h1 h2 using 1
  abel

theorem base {M : Type} [AddCommGroup M] [Module Λ M] {p : ℕ} (hp : p ≠ n)
    (L : M →ₗ[Λ] (CoboundaryRep d (p + 1)).ρ.Coinvariants) (hi : Function.Injective L)
    (hr : ∀ y, y ∈ CoboundaryCoinvariantsKernel₂ d (p + 1) ↔ ∃ x, L x = y) :
    ∃ e : M ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p, ∀ (φ : S → S → Λ) (hφ : IsKer Γ φ) (f : M →ₗ[Λ] M),
      (∀ x, L (f x) = Representation.Coinvariants.map _ _ (kB d hφ (p + 1)).hom (L x)) →
      ∀ x z hz z' hz', z' = kernelOperator₂ φ z → e x = hmk z hz → e (f x) = hmk z' hz' := by
  obtain ⟨e₁, he₁⟩ := T1 d hp
  let L' : M →ₗ[Λ] CoboundaryCoinvariantsKernel₂ d (p + 1) := L.codRestrict _ fun x => (hr _).2 ⟨x, rfl⟩
  have hb : Function.Bijective L' := by
    refine ⟨fun a b h => hi (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr y.1).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨(LinearEquiv.ofBijective L' hb).trans e₁.symm, ?_⟩
  intro φ hφ f hf x z hz z' hz' hzz he
  subst hzz
  obtain ⟨c, hc, h⟩ := d.avSur p z hz.1
  have e1 : e₁ (hmk z hz) = L' x := by
    rw [← he]; simp
  have e2 : L x = cB d c hc := by
    rw [← he₁ c hc z hz h, e1]; rfl
  have e3 := he₁ _ (kernelOperator_mem_compactSupport φ hφ.row hφ.col hc) _ hz' (average_kernelOperator d hφ hc h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [e3, coinvariantClass_kernelOperator d hφ hc, ← e2, ← hf]
  rfl

def IsNaturalCoboundaryIso₂ {q j p : ℕ} (e : groupHomology (CoboundaryRep d q) j ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p) : Prop :=
  ∀ (φ : S → S → Λ) (hφ : IsKer Γ φ) x z hz z' hz', z' = kernelOperator₂ φ z → e x = hmk z hz →
    e ((map (MonoidHom.id Γ) (kB d hφ q) j).hom x) = hmk z' hz'

theorem W (j : ℕ) : ∀ m, m + (j + 1) + 1 ≤ n → ∃ e : groupHomology (CoboundaryRep d (m + (j + 1) + 1)) (j + 1) ≃ₗ[Λ]
    CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) m, IsNaturalCoboundaryIso₂ d e := by
  induction j with
  | zero =>
    intro m hm
    have hX := seB_shortExact d (q := m + 1) (by omega)
    obtain ⟨e, he⟩ := base d (p := m) (by omega) (Lmap hX) (Lmap_inj hX (d.acC (m + 1) 1 one_pos))
      (fun y => Lmap_range hX y)
    refine ⟨e, fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnCoboundarySeq d hφ (m + 1)) x) x z hz z' hz' hzz hx
  | succ j ih =>
    intro m hm
    obtain ⟨e', he'⟩ := ih m (by omega)
    have hX := seB_shortExact d (q := m + (j + 1) + 1) (by omega)
    have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acC _ (j + 2) (by omega)) (d.acC _ (j + 1) (by omega))
    refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    have e1 := d_nat hX hX (kernelOnCoboundarySeq d hφ (m + (j + 1) + 1)) (j + 2) (j + 1) rfl x
    have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
    have e2 := he' φ hφ _ z hz z' hz' hzz hx'
    exact (congrArg e' e1).trans e2

def IsNaturalPoincareDualityIso₂ {r p : ℕ} (e : groupHomology (Rep.ofMulAction Λ Γ S) r ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p) : Prop :=
  ∀ (φ : S → S → Λ) (F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S), IsKer Γ φ →
    (∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ) →
    ∀ x z z' (hz : z ∈ cyc (cpt Λ Γ Set.univ) p) (hz' : z' ∈ cyc (cpt Λ Γ Set.univ) p),
      z' = kernelOperator₂ φ z → e x = hmk z hz → e ((map (MonoidHom.id Γ) F r).hom x) = hmk z' hz'

include d in
theorem iso0 : ∃ e : groupHomology (Rep.ofMulAction Λ Γ S) 0 ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) n, IsNaturalPoincareDualityIso₂ e := by
  obtain ⟨e₂, he₂⟩ := T2 d
  refine ⟨(h0e _).trans e₂.symm, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  subst hzz
  obtain ⟨c, hc, h⟩ := zlift d z hz
  have e1 : e₂ (hmk z hz) = h0e _ x := by
    rw [← hx]; simp
  have e2 := he₂ _ (kernelOperator_mem_compactCocycles hφ hc) _ hz' (average_kernelOperator d hφ hc.1 h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq, e2, h0e_naturality, ← e1, he₂ c hc z hz h, cA, cA]
  have e3 := eps_nat d hφ hF (qq _ _ c hc)
  exact (congrArg (Representation.Coinvariants.mk _) e3).symm

include d in
theorem iso1 {p : ℕ} (hp : p + 1 = n) :
    ∃ e : groupHomology (Rep.ofMulAction Λ Γ S) 1 ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p, IsNaturalPoincareDualityIso₂ e := by
  subst hp
  have hX := seA_shortExact₂ d
  have hinj := coinvariants_map_injective₂ (seZ_shortExact d (p + 1)) (acB d (p + 1 + 1) (by omega) 1 one_pos)
  obtain ⟨e, he⟩ := base d (p := p) (by omega) (Lmap hX)
    (Lmap_inj hX (d.acZ _ le_rfl 1 one_pos)) (fun y => by
      refine Iff.trans ?_ (Lmap_range hX y)
      have comp : ∀ y, Representation.Coinvariants.map (CoboundaryRep d (p + 1)).ρ (CochainRep₂ d (p + 1)).ρ (iBC d (p + 1)).hom y =
          Representation.Coinvariants.map (CocycleRep₂ d (p + 1)).ρ (CochainRep₂ d (p + 1)).ρ (iZC d (p + 1)).hom
            (Representation.Coinvariants.map (CoboundaryRep d (p + 1)).ρ (CocycleRep₂ d (p + 1)).ρ (iBZ d (p + 1)).hom y) := by
        intro y
        obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
        obtain ⟨b, hb, rfl⟩ := qq_surjective₃ (hP := stB d (p + 1)) (hQ := d.stQ (p + 1)) u
        rfl
      constructor
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryRep d (p + 1)).ρ (CochainRep₂ d (p + 1)).ρ (iBC d (p + 1)).hom y = 0 := h
        rw [comp] at h1
        exact hinj (h1.trans (map_zero _).symm)
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryRep d (p + 1)).ρ (CocycleRep₂ d (p + 1)).ρ (iBZ d (p + 1)).hom y = 0 := h
        change Representation.Coinvariants.map (CoboundaryRep d (p + 1)).ρ (CochainRep₂ d (p + 1)).ρ (iBC d (p + 1)).hom y = 0
        rw [comp, h1, map_zero])
  refine ⟨e, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnAugmentationSeq d hφ hF) x) x z hz z' hz' hzz hx

include d in
theorem exists_natural_poincare_iso_add_two {j p : ℕ} (h : p + (j + 1) + 1 = n) :
    ∃ e : groupHomology (Rep.ofMulAction Λ Γ S) (j + 2) ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p, IsNaturalPoincareDualityIso₂ e := by
  subst h
  obtain ⟨e', he'⟩ := W d j p le_rfl
  have hX := seA_shortExact₂ d
  have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acZ _ le_rfl (j + 2) (by omega)) (d.acZ _ le_rfl (j + 1) (by omega))
  refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  have e1 := d_nat hX hX (kernelOnAugmentationSeq d hφ hF) (j + 2) (j + 1) rfl x
  have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
  have e2 := he' φ hφ _ z hz z' hz' hzz hx'
  exact (congrArg e' e1).trans e2

include d in
theorem exists_natural_poincare_iso (r p : ℕ) (h : r + p = n) :
    ∃ e : groupHomology (Rep.ofMulAction Λ Γ S) r ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) p, IsNaturalPoincareDualityIso₂ e := by
  match r, h with
  | 0, h =>
    have hp : p = n := by omega
    subst hp
    exact iso0 d
  | 1, h => exact iso1 d (by omega)
  | j + 2, h => exact exists_natural_poincare_iso_add_two d (by omega)

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top

theorem compactSupport_vanishing_of_box_fibre (hB : Box) (hF : Fib) (hI : Ind) (hA : Acyc) : PoincareDualityHomology₂ := by
  intro S D Λ Γ _ _ _ _ _ n hn hND r
  obtain ⟨e⟩ := hn.cell
  obtain ⟨I₀, hori, hsc⟩ := hB D Λ n e
  obtain ⟨f1, f2, f3, f4⟩ := hF S D Λ n e I₀ hori
  obtain ⟨av, H⟩ := hI S D Λ Γ n hn
  choose stC stQ stZ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using H
  have hV : IsExactFamily₂ (van Λ (Set.univ : Set (S × D))) := by
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_lc hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_sc hn
    exact exa_van_univ_of_homeomorph hA e
  let d : Dat S D Λ Γ n :=
    { I₀ := I₀, e := e, nice := hn, nd := hND, ori := hori, sca := hsc, exV := hV, exN := exa_neg_univ_of_nice hA hn,
      fib1 := f1, fib2 := f2, fib3 := f3, fib4 := f4, av := av, stC := stC, stQ := stQ, stZ := stZ,
      acC := h1, acZ := h2, avAdd := h3, avSmul := h4, avCpt := h5, average_translate_sub_mem := h6, avKer := h7, avSur := h8,
      avDif := h9, avNat := h10 }
  refine ⟨fun hr => subsingleton_groupHomology_ofMulAction d r hr, fun hr => ?_⟩
  obtain ⟨e', he'⟩ := exists_natural_poincare_iso d r (n - r) (by omega)
  exact ⟨e', fun φ F hφ hF x c c' hc hc' e1 e2 => he' φ F hφ hF x c c' hc hc' e1 e2⟩

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
noncomputable section
namespace ArithmeticGroupCohomology.Top

theorem poincareDualityHomology_of_ind (hI : Ind) : PoincareDualityHomology₂ := ArithmeticGroupCohomology.CochainClassMaps.compactSupport_vanishing_of_box_fibre box (fib_of acyc) hI acyc

end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting

theorem shortExact_of_injective_surjective {k G : Type} [CommRing k] [Group G] {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (h : ∀ b, g.hom b = 0 → ∃ a, f.hom a = b) : (ShortComplex.mk f g w).ShortExact where
  exact := by
    apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      have := congrArg (fun u => u.hom a) w
      exact this
    · intro hb
      obtain ⟨a, ha⟩ := h b hb
      exact ⟨a, ha⟩
  mono_f := (Rep.mono_iff_injective f).2 hf
  epi_g := (Rep.epi_iff_surjective g).2 hg

variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ}

def qMap {P P' Q Q' : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q)
    (hP' : Stab (Γ := Γ) P') (hQ' : Stab (Γ := Γ) Q') (hle : P ≤ P') (hQle : Q ≤ Q') :
    qRep Γ P Q hP hQ ⟶ qRep Γ P' Q' hP' hQ' :=
  Rep.ofHom ⟨Submodule.mapQ _ _ (Submodule.inclusion hle) fun _ hf => hQle hf, fun γ => by
    apply Submodule.linearMap_qext
    ext f : 1
    rfl⟩

theorem qMap_mk {P P' Q Q' : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q)
    (hP' : Stab (Γ := Γ) P') (hQ' : Stab (Γ := Γ) Q') (hle : P ≤ P') (hQle : Q ≤ Q') (f : P) :
    (qMap hP hQ hP' hQ' hle hQle).hom (Submodule.mkQ (Q.comap P.subtype) f) =
      Submodule.mkQ (Q'.comap P'.subtype) ⟨f.1, hle f.2⟩ := rfl

theorem qMap_inj {P P' Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q)
    (hP' : Stab (Γ := Γ) P') (hle : P ≤ P') :
    Function.Injective (qMap hP hQ hP' hQ hle le_rfl).hom := by
  intro a b h
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (Q.comap P.subtype) a
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective (Q.comap P.subtype) b
  have h' : Submodule.mkQ (Q.comap P'.subtype) ⟨f.1, hle f.2⟩ =
      Submodule.mkQ (Q.comap P'.subtype) ⟨g.1, hle g.2⟩ := h
  have h2 := (Submodule.Quotient.eq _).1 h'
  exact (Submodule.Quotient.eq _).2 h2

theorem seq_A {Z₀ Z₁ Z₂ Z₁₂ N : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (s0 : Stab (Γ := Γ) Z₀) (s1 : Stab (Γ := Γ) Z₁)
    (s2 : Stab (Γ := Γ) Z₂) (s12 : Stab (Γ := Γ) Z₁₂) (sN : Stab (Γ := Γ) N) (h01 : Z₀ ≤ Z₁)
    (h112 : Z₁ ≤ Z₁₂) (h02 : Z₀ ≤ Z₂) (hN2 : N ≤ Z₂) (hinf : ∀ c ∈ Z₁, c ∈ Z₂ → c ∈ Z₀)
    (hsurj : ∀ z ∈ Z₁₂, ∃ a ∈ Z₁, z - a ∈ Z₂) :
    ∃ w, (ShortComplex.mk (qMap s0 sN s1 sN h01 le_rfl) (qMap s1 sN s12 s2 h112 hN2) w).ShortExact := by
  have w : qMap s0 sN s1 sN h01 le_rfl ≫ qMap s1 sN s12 s2 h112 hN2 = 0 := by
    ext v
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₀.subtype) v
    exact (Submodule.Quotient.mk_eq_zero _).2 (h02 f.2)
  refine ⟨w, shortExact_of_injective_surjective _ _ w (qMap_inj s0 sN s1 h01) ?_ ?_⟩
  · intro v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Z₂.comap Z₁₂.subtype) v
    obtain ⟨a, ha, hza⟩ := hsurj z.1 z.2
    refine ⟨Submodule.mkQ (N.comap Z₁.subtype) ⟨a, ha⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    have := Submodule.neg_mem _ hza
    simpa using this
  · intro b hb
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₁.subtype) b
    have hb' : Submodule.mkQ (Z₂.comap Z₁₂.subtype) ⟨c.1, h112 c.2⟩ = 0 := hb
    have hc0 := (Submodule.Quotient.mk_eq_zero (Z₂.comap Z₁₂.subtype)).1 hb'
    have hc : c.1 ∈ Z₂ := hc0
    exact ⟨Submodule.mkQ (N.comap Z₀.subtype) ⟨c.1, hinf c.1 c.2 hc⟩, rfl⟩

theorem seq_B {Z₂ Z₁₂ N : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (s2 : Stab (Γ := Γ) Z₂) (s12 : Stab (Γ := Γ) Z₁₂)
    (sN : Stab (Γ := Γ) N) (h212 : Z₂ ≤ Z₁₂) (hN2 : N ≤ Z₂) :
    ∃ w, (ShortComplex.mk (qMap s2 sN s12 sN h212 le_rfl) (qMap s12 sN s12 s2 le_rfl hN2) w).ShortExact := by
  have w : qMap s2 sN s12 sN h212 le_rfl ≫ qMap s12 sN s12 s2 le_rfl hN2 = 0 := by
    ext v
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₂.subtype) v
    exact (Submodule.Quotient.mk_eq_zero _).2 f.2
  refine ⟨w, shortExact_of_injective_surjective _ _ w (qMap_inj s2 sN s12 h212) ?_ ?_⟩
  · intro v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Z₂.comap Z₁₂.subtype) v
    exact ⟨Submodule.mkQ (N.comap Z₁₂.subtype) z, rfl⟩
  · intro b hb
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₁₂.subtype) b
    have hb' : Submodule.mkQ (Z₂.comap Z₁₂.subtype) ⟨c.1, c.2⟩ = 0 := hb
    have hc0 := (Submodule.Quotient.mk_eq_zero (Z₂.comap Z₁₂.subtype)).1 hb'
    have hc : c.1 ∈ Z₂ := hc0
    exact ⟨Submodule.mkQ (N.comap Z₂.subtype) ⟨c.1, hc⟩, rfl⟩

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ}

theorem mv_step {Z₀ Z₁ Z₂ Z₁₂ N : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} (s0 : Stab (Γ := Γ) Z₀) (s1 : Stab (Γ := Γ) Z₁)
    (s2 : Stab (Γ := Γ) Z₂) (s12 : Stab (Γ := Γ) Z₁₂) (sN : Stab (Γ := Γ) N) (h01 : Z₀ ≤ Z₁)
    (h112 : Z₁ ≤ Z₁₂) (h02 : Z₀ ≤ Z₂) (h212 : Z₂ ≤ Z₁₂) (hN2 : N ≤ Z₂)
    (hinf : ∀ c ∈ Z₁, c ∈ Z₂ → c ∈ Z₀) (hsurj : ∀ z ∈ Z₁₂, ∃ a ∈ Z₁, z - a ∈ Z₂)
    (a0 : ∀ j, Subsingleton (groupHomology (qRep Γ Z₀ N s0 sN) (j + 1)))
    (a1 : ∀ j, Subsingleton (groupHomology (qRep Γ Z₁ N s1 sN) (j + 1)))
    (a2 : ∀ j, Subsingleton (groupHomology (qRep Γ Z₂ N s2 sN) (j + 1)))
    (hinj : Mono ((groupHomology.functor Λ Γ 0).map (qMap s0 sN s1 sN h01 le_rfl))) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ Z₁₂ N s12 sN) (j + 1)) := by
  obtain ⟨wA, hX⟩ := seq_A s0 s1 s2 s12 sN h01 h112 h02 hN2 hinf hsurj
  obtain ⟨wB, hY⟩ := seq_B s2 s12 sN h212 hN2
  have hz : ∀ {M : ModuleCat Λ}, Subsingleton M → IsZero M := fun h => ModuleCat.isZero_of_subsingleton _
  have hQ : ∀ j, IsZero (groupHomology (qRep Γ Z₁₂ Z₂ s12 s2) (j + 1)) := by
    intro j
    have E3 := groupHomology.mapShortComplex₃_exact hX (rfl : j + 1 = j + 1)
    have z1 : IsZero (groupHomology.mapShortComplex₃ hX (rfl : j + 1 = j + 1)).X₁ := hz (a1 j)
    have hg : (groupHomology.mapShortComplex₃ hX (rfl : j + 1 = j + 1)).g = 0 := by
      cases j with
      | zero =>
        have e := (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).zero
        have hm : Mono (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).g := hinj
        have e2 : (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).f = 0 :=
          (cancel_mono _).1 (e.trans zero_comp.symm)
        exact e2
      | succ j =>
        have z3 : IsZero (groupHomology.mapShortComplex₃ hX (rfl : j + 1 + 1 = j + 1 + 1)).X₃ := hz (a0 j)
        exact z3.eq_of_tgt _ _
    exact E3.isZero_X₂ (z1.eq_of_src _ _) hg
  have E2 := groupHomology.mapShortComplex₂_exact hY (j + 1)
  have y1 : IsZero (groupHomology.mapShortComplex₂ (ShortComplex.mk _ _ wB) (j + 1)).X₁ := hz (a2 j)
  have y3 : IsZero (groupHomology.mapShortComplex₂ (ShortComplex.mk _ _ wB) (j + 1)).X₃ := hQ j
  have := E2.isZero_X₂ (y1.eq_of_src _ _) (y3.eq_of_tgt _ _)
  exact ModuleCat.subsingleton_of_isZero this

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
section gen
variable {k G : Type} [CommRing k] [Group G]

theorem h0_mono {A B : Rep k G} (φ : A ⟶ B)
    (h : ∀ v : A, φ.hom v ∈ Representation.Coinvariants.ker B.ρ → v ∈ Representation.Coinvariants.ker A.ρ) :
    Mono ((groupHomology.functor k G 0).map φ) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (groupHomology.H0π A)).1 inferInstance x
  have e1 := ConcreteCategory.congr_hom (groupHomology.H0π_comp_map (MonoidHom.id G) φ) v
  have e2 : groupHomology.H0π B (φ.hom v) = 0 := by
    refine Eq.trans e1.symm ?_
    exact hx
  have e3 := ConcreteCategory.congr_hom (groupHomology.H0π_comp_H0Iso_hom B) (φ.hom v)
  have e4 : Representation.Coinvariants.mk B.ρ (φ.hom v) = 0 := by
    have : (ConcreteCategory.hom ((Rep.coinvariantsMk k G).app B)) (φ.hom v) = 0 := by
      rw [← e3, ConcreteCategory.comp_apply, e2, map_zero]
    exact this
  have e5 := h v ((Representation.Coinvariants.mk_eq_zero _).1 e4)
  have e6 : Representation.Coinvariants.mk A.ρ v = 0 := (Representation.Coinvariants.mk_eq_zero _).2 e5
  have e7 := ConcreteCategory.congr_hom (groupHomology.coinvariantsMk_comp_H0Iso_inv A) v
  have e8 : ((Rep.coinvariantsMk k G).app A) v = 0 := e6
  rw [← e7, ConcreteCategory.comp_apply, e8, map_zero]
  rfl

theorem dlim {B : Rep k G} {A : ℕ → Rep k G} (φ : ∀ m, A m ⟶ B)
    (hφ : ∀ m, Function.Injective (φ m).hom)
    (hcov : ∀ F : Finset B, ∃ m, ∀ b ∈ F, ∃ a, (φ m).hom a = b) (j : ℕ)
    (hz : ∀ m, Subsingleton (groupHomology (A m) (j + 1))) : Subsingleton (groupHomology B (j + 1)) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : groupHomology B (j + 1), x = 0 by rw [h x, h y]
  intro x
  induction x using groupHomology_induction_on with
  | h c =>
    set f : (Fin (j + 1) → G) →₀ B := groupHomology.iCycles B (j + 1) c with hf
    obtain ⟨m, hm⟩ := hcov (f.support.image f)
    have hm' : ∀ g, ∃ a, (φ m).hom a = f g := by
      intro g
      by_cases hg : g ∈ f.support
      · exact hm _ (Finset.mem_image_of_mem _ hg)
      · exact ⟨0, by rw [Finsupp.notMem_support_iff.1 hg, map_zero]⟩
    choose a ha using hm'
    have ha0 : ∀ g, g ∉ f.support → a g = 0 := fun g hg =>
      hφ m (by rw [ha, map_zero, Finsupp.notMem_support_iff.1 hg])
    let f' : (Fin (j + 1) → G) →₀ A m := Finsupp.onFinset f.support a (fun g hg => by
      by_contra hn
      exact hg (ha0 g hn))
    set Cm := groupHomology.chainsMap (MonoidHom.id G) (φ m) with hCm
    have e1 : Cm.f (j + 1) f' = f := by
      have em : Finsupp.mapDomain (fun x : Fin (j + 1) → G => x) f' = f' := Finsupp.mapDomain_id
      ext g
      simp only [hCm, groupHomology.chainsMap_f_hom]
      simp [em]
      exact ha g
    have hd : (groupHomology.inhomogeneousChains B).d (j + 1) j f = 0 := by
      have := ConcreteCategory.congr_hom ((groupHomology.inhomogeneousChains B).iCycles_d (j + 1) j) c
      simpa using this
    have hcomm := ConcreteCategory.congr_hom (Cm.comm (j + 1) j) f'
    have : Mono (φ m) := (Rep.mono_iff_injective _).2 (hφ m)
    have hmono : Function.Injective (Cm.f j) :=
      (ModuleCat.mono_iff_injective _).1 (groupHomology.chainsMap_id_f_map_mono (φ m) j)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e1, hd] at hcomm
    have hd' : (groupHomology.inhomogeneousChains (A m)).d (j + 1) j f' = 0 :=
      hmono (by rw [← hcomm, map_zero])
    let c' := groupHomology.cyclesMk (j + 1) j (by simp) f' hd'
    have e3 : HomologicalComplex.cyclesMap Cm (j + 1) c' = c := by
      apply (ModuleCat.mono_iff_injective (groupHomology.iCycles B (j + 1))).1 inferInstance
      have := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Cm (j + 1)) c'
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
      rw [this, groupHomology.iCycles_mk]
      exact e1
    have e4 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Cm (j + 1)) c'
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e3] at e4
    have e5 : groupHomology.π (A m) (j + 1) c' = 0 := (hz m).elim _ _
    have e6 : groupHomology.π B (j + 1) c = HomologicalComplex.homologyMap Cm (j + 1) (groupHomology.π (A m) (j + 1) c') := e4.symm
    rw [e6, e5]
    exact map_zero (HomologicalComplex.homologyMap Cm (j + 1)).hom

end gen
end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ} {σ₀ : S} {V : Set D}

theorem h0_small [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U U' : Set (S × D)}
    (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) (hUU' : U ⊆ U') (hUW : U' ⊆ sat Γ {p | chi σ₀ V p})
    (s0 : Stab (Γ := Γ) (compactSupportCocyclesIn Λ U q)) (s1 : Stab (Γ := Γ) (compactSupportCocyclesIn Λ U' q))
    (sN : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) :
    Mono ((groupHomology.functor Λ Γ 0).map (qMap s0 sN s1 sN (compactSupportCocyclesIn_mono hUU') le_rfl)) := by
  refine h0_mono _ fun v hv => ?_
  set Z₀ := compactSupportCocyclesIn Λ U q with hZ0
  set Z₁ := compactSupportCocyclesIn Λ U' q with hZ1
  set N := van Λ (Set.univ : Set (S × D)) q with hN
  let ρ₀ : Representation Λ Γ (Z₀ ⧸ N.comap Z₀.subtype) := (qRep Γ Z₀ N s0 sN).ρ
  let ρ₁ : Representation Λ Γ (Z₁ ⧸ N.comap Z₁.subtype) := (qRep Γ Z₁ N s1 sN).ρ
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₀.subtype) v
  have hv' : Submodule.mkQ (N.comap Z₁.subtype) ⟨c.1, compactSupportCocyclesIn_mono hUU' c.2⟩ ∈ Representation.Coinvariants.ker ρ₁ := hv
  set G : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
    (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'}) ⊔ N with hG
  let L : (Z₁ ⧸ N.comap Z₁.subtype) →ₗ[Λ] (AlexanderSpanierCochain₂ S D Λ q ⧸ G) :=
    Submodule.liftQ _ (G.mkQ ∘ₗ Z₁.subtype) (fun x hx => by
      have hx' : x.1 ∈ G := Submodule.mem_sup_right hx
      exact (Submodule.Quotient.mk_eq_zero _).2 hx')
  have hker : Representation.Coinvariants.ker ρ₁ ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨γ, x⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (N.comap Z₁.subtype) x
    have hm : Top.trans Λ Γ q γ z.1 - z.1 ∈ G :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨γ, z.1, mem_ccs_of_mem_zU z.2, rfl⟩)
    show L (ρ₁ γ (Submodule.mkQ (N.comap Z₁.subtype) z) - Submodule.mkQ (N.comap Z₁.subtype) z) = 0
    rw [map_sub]
    have e : L (ρ₁ γ (Submodule.mkQ (N.comap Z₁.subtype) z)) - L (Submodule.mkQ (N.comap Z₁.subtype) z) =
        G.mkQ (Top.trans Λ Γ q γ z.1 - z.1) := by
      rw [map_sub]
      rfl
    rw [e]
    exact (Submodule.Quotient.mk_eq_zero _).2 hm
  have hcG : c.1 ∈ G := by
    have h1 : L (Submodule.mkQ (N.comap Z₁.subtype) ⟨c.1, compactSupportCocyclesIn_mono hUU' c.2⟩) = 0 := hker hv'
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  have hav := (average_mem_neg_iff_mem_span_sup_van hs (mem_ccs_of_mem_zU c.2)).2 hcG
  have hinj := inj_small hs hV hU (hUU'.trans hUW) c.2 hav
  set M : Submodule Λ Z₀ := (Representation.Coinvariants.ker ρ₀).comap (Submodule.mkQ (N.comap Z₀.subtype)) with hM
  have hle : (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ Z₀, f = Top.trans Λ Γ q γ c' - c'}) ⊔ N ≤ M.map Z₀.subtype := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨γ, c', hc', rfl⟩
      refine ⟨⟨Top.trans Λ Γ q γ c' - c', Submodule.sub_mem _ (s0 γ c' hc') hc'⟩, ?_, rfl⟩
      have := Representation.Coinvariants.sub_mem_ker (ρ := ρ₀) γ (Submodule.mkQ (N.comap Z₀.subtype) ⟨c', hc'⟩)
      exact this
    · intro w hw
      refine ⟨⟨w, van_univ_le_zU U hw⟩, ?_, rfl⟩
      have e : Submodule.mkQ (N.comap Z₀.subtype) ⟨w, van_univ_le_zU U hw⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hw
      show Submodule.mkQ (N.comap Z₀.subtype) ⟨w, van_univ_le_zU U hw⟩ ∈ Representation.Coinvariants.ker ρ₀
      rw [e]
      exact Submodule.zero_mem _
  obtain ⟨c'', hc'', e⟩ := hle hinj
  have : c'' = c := Subtype.ext e
  rw [this] at hc''
  exact hc''

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem small_nbhd {n : ℕ} (hN : Nice S D Γ n) (σ : S) (x : D) : ∃ V, x ∈ V ∧ Small Γ σ V := by
  have := hN.cts
  have := nice_t2 hN
  have := nice_lc hN
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have hF := hN.prop K hK σ σ
  have hsep : ∀ γ : Γ, ∃ t : Set D, IsOpen t ∧ x ∈ t ∧
      (γ • σ = σ → γ ≠ 1 → ∀ y ∈ t, γ • y ∉ t) := by
    intro γ
    by_cases h : γ • σ = σ ∧ γ ≠ 1
    · have hne : x ≠ γ • x := fun e => h.2 (hN.free γ σ x h.1 e.symm)
      obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation hne
      refine ⟨u ∩ (fun y => γ • y) ⁻¹' v, hu.inter (hv.preimage (continuous_const_smul γ)),
        ⟨hxu, hxv⟩, fun _ _ y hy hy' => ?_⟩
      exact Set.disjoint_left.1 huv hy'.1 hy.2
    · refine ⟨Set.univ, isOpen_univ, trivial, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose t ht hxt htt using hsep
  refine ⟨interior K ∩ ⋂ γ ∈ {γ : Γ | (∃ y ∈ K, γ • y ∈ K) ∧ γ • σ = σ}, t γ,
    ⟨mem_interior_iff_mem_nhds.2 hKx, Set.mem_iInter₂.2 fun γ _ => hxt γ⟩,
    isOpen_interior.inter (hF.isOpen_biInter fun γ _ => ht γ), fun γ hγ ⟨y, hy, hy'⟩ => ?_⟩
  by_contra h1
  have hmem : γ ∈ {γ : Γ | (∃ y ∈ K, γ • y ∈ K) ∧ γ • σ = σ} :=
    ⟨⟨y, interior_subset hy.1, interior_subset hy'.1⟩, hγ⟩
  exact htt γ hγ h1 y (Set.mem_iInter₂.1 hy.2 γ hmem) (Set.mem_iInter₂.1 hy'.2 γ hmem)

theorem small_mono {σ : S} {V V' : Set D} (h : Small Γ σ V) (hV : IsOpen V') (hs : V' ⊆ V) :
    Small Γ σ V' :=
  ⟨hV, fun γ hγ ⟨y, hy, hy'⟩ => h.2 γ hγ ⟨y, hs hy, hs hy'⟩⟩

theorem small_cover {n : ℕ} (hN : Nice S D Γ n) [Nonempty S] :
    ∃ f : ℕ → S × Set D, (∀ k, Small Γ (f k).1 (f k).2) ∧ ∀ p : S × D, ∃ k, (f k).1 = p.1 ∧ p.2 ∈ (f k).2 := by
  have := nice_sc hN
  have := hN.cnt
  obtain ⟨e⟩ := hN.cell
  have hne : Nonempty D := ⟨e.symm 0⟩
  set I : Set (S × Set D) := {a | a.2 ∈ TopologicalSpace.countableBasis D ∧ Small Γ a.1 a.2} with hI
  have hc : I.Countable := Set.Countable.mono
    (fun a (ha : a ∈ I) => (⟨trivial, ha.1⟩ : a ∈ (Set.univ : Set S) ×ˢ TopologicalSpace.countableBasis D))
    ((Set.countable_univ (α := S)).prod (TopologicalSpace.countable_countableBasis D))
  have hmem : ∀ p : S × D, ∃ a ∈ I, a.1 = p.1 ∧ p.2 ∈ a.2 := by
    intro p
    obtain ⟨V, hx, hV⟩ := small_nbhd hN p.1 p.2
    obtain ⟨b, hb, hxb, hbV⟩ := (TopologicalSpace.isBasis_countableBasis D).exists_subset_of_mem_open hx hV.1
    exact ⟨(p.1, b), ⟨hb, small_mono hV ((TopologicalSpace.isBasis_countableBasis D).isOpen hb) hbV⟩, rfl, hxb⟩
  have hne' : I.Nonempty := by
    obtain ⟨a, ha, -⟩ := hmem (Classical.arbitrary S, Classical.arbitrary D)
    exact ⟨a, ha⟩
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne'
  refine ⟨f, fun k => ?_, fun p => ?_⟩
  · have : f k ∈ I := by rw [hf]; exact ⟨k, rfl⟩
    exact this.2
  · obtain ⟨a, ha, h1, h2⟩ := hmem p
    rw [hf] at ha
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k, h1, h2⟩

theorem isInvariantOpen_saturation_of_small [ContinuousConstSMul Γ D] {σ₀ : S} {V : Set D} (hV : Small Γ σ₀ V) :
    IsInvariantOpen Γ (sat Γ {p : S × D | chi σ₀ V p}) := by
  refine ⟨fun τ => ?_, fun γ p hp => sat_smul γ hp⟩
  have e : {x | (τ, x) ∈ sat Γ {p : S × D | chi σ₀ V p}} =
      ⋃ γ : Γ, {x | chi σ₀ V (γ • (τ, x))} := by
    ext x
    simp [sat]
  rw [e]
  refine isOpen_iUnion fun γ => ?_
  by_cases h : γ • τ = σ₀
  · have e2 : {x : D | chi σ₀ V (γ • (τ, x))} = (fun x => γ • x) ⁻¹' V := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩
    rw [e2]
    exact hV.1.preimage (continuous_const_smul _)
  · have e2 : {x : D | chi σ₀ V (γ • (τ, x))} = ∅ := by
      ext x
      exact ⟨fun hx => h hx.1, fun hx => hx.elim⟩
    rw [e2]
    exact isOpen_empty

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ}

def unionU (W : ℕ → Set (S × D)) : ℕ → Set (S × D)
  | 0 => W 0
  | m + 1 => W (m + 1) ∪ unionU W m

theorem isInvariantOpen_union {W : ℕ → Set (S × D)} (hW : ∀ k, IsInvariantOpen Γ (W k)) (m : ℕ) : IsInvariantOpen Γ (unionU W m) := by
  induction m with
  | zero => exact hW 0
  | succ m ih =>
    refine ⟨fun σ => ((hW (m + 1)).1 σ).union (ih.1 σ), fun γ p hp => ?_⟩
    rcases hp with hp | hp
    · exact Or.inl ((hW (m + 1)).2 γ p hp)
    · exact Or.inr (ih.2 γ p hp)

theorem unionU_mono (W : ℕ → Set (S × D)) : Monotone (unionU W) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_right

theorem subset_unionU (W : ℕ → Set (S × D)) (k : ℕ) : W k ⊆ unionU W k := by
  cases k with
  | zero => exact subset_rfl
  | succ k => exact Set.subset_union_left

theorem compact_in {U : ℕ → Set (S × D)} (hU : Monotone U) (ho : ∀ m, IsFibrewiseOpen (U m))
    (hc : ∀ p, ∃ m, p ∈ U m) {C : Set (S × D)} (hC : Cpc C) : ∃ m, C ⊆ U m := by
  have exists_place_above₆ : ∀ σ, ∃ m, {x | (σ, x) ∈ C} ⊆ {x | (σ, x) ∈ U m} := by
    intro σ
    refine (hC.2 σ).elim_directed_cover (fun m => {x | (σ, x) ∈ U m}) (fun m => ho m σ) ?_ ?_
    · intro x _
      obtain ⟨m, hm⟩ := hc (σ, x)
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    · intro a b
      exact ⟨max a b, fun x hx => hU (le_max_left a b) hx, fun x hx => hU (le_max_right a b) hx⟩
  choose m hm using exists_place_above₆
  refine ⟨hC.1.toFinset.sup m, fun p hp => ?_⟩
  have h1 : m p.1 ≤ hC.1.toFinset.sup m :=
    Finset.le_sup (f := m) (by simpa using ⟨_, hp⟩)
  exact hU h1 (hm p.1 hp)

theorem acyclic_compactSupportCocycles_of_isEmpty [IsEmpty S] (hZ : Stab (Γ := Γ) (compactCocycles S D Λ q))
    (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ (compactCocycles S D Λ q) (van Λ Set.univ q) hZ hQ) (j + 1)) := by
  refine acyc_q _ _ hZ hQ 0 (fun f _ => Submodule.zero_mem _) (fun f _ => Submodule.zero_mem _)
    ?_ ?_ ?_ j
  · intro f _
    simp
  · intro γ _ f _
    simp
  · intro f _
    refine ⟨∅, fun γ _ => by simp, ?_⟩
    have : f = 0 := by
      funext σ
      exact isEmptyElim σ
    simp [this]

theorem acyc_union [ContinuousConstSMul Γ D] [T2Space D] {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop)
    (hs : IsSec Γ s) (hq : n ≤ q) {f : ℕ → S × Set D} (hf : ∀ k, Small Γ (f k).1 (f k).2)
    (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) (m : ℕ)
    (hm : Stab (Γ := Γ) (compactSupportCocyclesIn Λ (unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ (compactSupportCocyclesIn Λ (unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m) q)
      (van Λ Set.univ q) hm hQ) (j + 1)) := by
  have hWo : ∀ k, IsInvariantOpen Γ (sat Γ {p : S × D | chi (f k).1 (f k).2 p}) := fun k => isInvariantOpen_saturation_of_small (hf k)
  induction m generalizing j with
  | zero => exact acyc_base (hf 0) subset_rfl hm hQ j
  | succ m ih =>
    have hUo := isInvariantOpen_union hWo m
    have hW := hWo (m + 1)
    have hi : ∀ (γ : Γ) p, p ∈ sat Γ {p : S × D | chi (f (m + 1)).1 (f (m + 1)).2 p} ∩
        unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m → γ • p ∈
          sat Γ {p : S × D | chi (f (m + 1)).1 (f (m + 1)).2 p} ∩
            unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m :=
      fun γ p hp => ⟨hW.2 γ p hp.1, hUo.2 γ p hp.2⟩
    refine mv_step (stab_zU_of_smul_mem hi) (stab_zU_of_smul_mem hW.2) (stab_zU_of_smul_mem hUo.2) hm hQ
      (compactSupportCocyclesIn_mono Set.inter_subset_left) (compactSupportCocyclesIn_mono Set.subset_union_left)
      (compactSupportCocyclesIn_mono Set.inter_subset_right) (compactSupportCocyclesIn_mono Set.subset_union_right) (van_univ_le_zU _)
      (fun c h1 h2 => mem_zU_inter h1 h2) (fun z hz => surj_split hN hH hW.1 hUo.1 hq hz)
      (fun j => acyc_base (hf (m + 1)) Set.inter_subset_left _ hQ j)
      (fun j => acyc_base (hf (m + 1)) subset_rfl _ hQ j)
      (fun j => ih (stab_zU_of_smul_mem hUo.2) j)
      (h0_small hs (hf (m + 1)) hi Set.inter_subset_left subset_rfl _ _ _) j

theorem acyclic_compactSupportCocycles [ContinuousConstSMul Γ D] [T2Space D] {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop)
    (hs : IsSec Γ s) (hq : n ≤ q) (hZ : Stab (Γ := Γ) (compactCocycles S D Λ q))
    (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ (compactCocycles S D Λ q) (van Λ Set.univ q) hZ hQ) (j + 1)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact acyclic_compactSupportCocycles_of_isEmpty hZ hQ j
  obtain ⟨f, hf, hc⟩ := small_cover hN
  have hWo : ∀ k, IsInvariantOpen Γ (sat Γ {p : S × D | chi (f k).1 (f k).2 p}) := fun k => isInvariantOpen_saturation_of_small (hf k)
  have hU := isInvariantOpen_union hWo
  have hmono := unionU_mono (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p})
  have hcov : ∀ p, ∃ m, p ∈ unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) m := by
    intro p
    obtain ⟨k, h1, h2⟩ := hc p
    refine ⟨k, subset_unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) k ⟨1, ?_⟩⟩
    show chi (f k).1 (f k).2 ((1 : Γ) • p)
    rw [one_smul]
    exact ⟨h1.symm, h2⟩
  have hle : ∀ m, compactSupportCocyclesIn Λ (unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) m) q ≤ compactCocycles S D Λ q :=
    fun m => by
      rw [← zU_univ_eq_zcs]
      exact compactSupportCocyclesIn_mono (Set.subset_univ _)
  refine dlim (fun m => qMap (stab_zU_of_smul_mem (hU m).2) hQ hZ hQ (hle m) le_rfl)
    (fun m => qMap_inj _ _ _ _) ?_ j (fun m => acyc_union hN hH hs hq hf hQ m _ j)
  intro F
  have key : ∀ b : qRep Γ (compactCocycles S D Λ q) (van Λ Set.univ q) hZ hQ, ∃ m, ∀ m', m ≤ m' → ∃ a,
      (qMap (stab_zU_of_smul_mem (hU m').2) hQ hZ hQ (hle m') le_rfl).hom a = b := by
    intro b
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective
      ((van Λ (Set.univ : Set (S × D)) q).comap (compactCocycles S D Λ q).subtype) b
    obtain ⟨C, hC, hzC⟩ := mem_compactlySupportedCochains_iff.1 z.2.1
    obtain ⟨m, hm⟩ := compact_in hmono (fun m => (hU m).1) hcov hC
    exact ⟨m, fun m' hmm => ⟨Submodule.mkQ _ ⟨z.1, ⟨⟨C, hC, hm.trans (hmono hmm), hzC⟩, z.2.2⟩⟩, rfl⟩⟩
  choose m hm using key
  exact ⟨F.sup m, fun b hb => hm b _ (Finset.le_sup hb)⟩

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
open ArithmeticGroupCohomology.QuotientChainShortExact ArithmeticGroupCohomology.DiagonalVanishingSplitting

theorem ind_of (hH : HcTop) : Ind := by
  intro S D Λ Γ _ _ _ _ _ n hN
  obtain ⟨s, hs⟩ := secEx S D Γ n hN
  have := hN.cts
  have := nice_t2 hN
  refine ⟨fun q => avS s, fun q => ⟨fun γ f hf => trans_mem_ccs hs hf γ, stab_van, stab_zcs_of_isSec hs, ?_, ?_,
    fun c hc c' hc' => avS_add_sub_mem_neg hs hc hc', fun x c hc => avS_smul_sub_mem_neg hs x hc, fun c hc => average_mem_cpt_of_mem_ccs hs hc,
    fun c hc γ => average_trans_sub_average_mem_neg hs hc γ, fun c hc => average_mem_neg_iff_mem_span_sup_van hs hc, fun f hf => exists_average_sub_mem_neg hs hf,
    fun c hc => average_dif_sub_dif_mem_neg hs hc, fun φ hφ c hc => average_kernelOperator_sub_mem_neg hs hφ hc⟩⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact acyclic_compactlySupportedCochains hs _ _ j
  · intro hq i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact acyclic_compactSupportCocycles hN hH hs hq _ _ j

theorem ind : Ind := ind_of (hcTop box acyc)

end ArithmeticGroupCohomology.Top
end
end
