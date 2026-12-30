import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.LayerAnnihilation

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers.Room.Contacts

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set
open QuaternionForms hiding len
open Grand.Variety (ev od tens_subset mul_mem_tens finite_tens)
open Submodule (subset_span span_le span_mono)
open scoped ENNReal Pointwise

local infixr:70 " ⊠ " => Grand.Variety.tens

variable {R J : Type} [OpField R] {M : Room R} (C : M.Contacts) {B : J → Set R} {N Z : Set R} {H δ t ε : ℝ} {c c' : ℝ≥0∞}

structure IsFlag (B : J → Set R) (H δ t : ℝ) (c : ℝ≥0∞) (n : ℕ) (g : ℕ → Set R) (j : ℕ → J) : Prop where
  finite (i) : (g i).Finite
  tot (i) : g i ⊆ C.tot H
  faint : C.Faint 1 δ (g n)
  small : ∑ i ∈ .range n, M.G (M.mul (B (j i) ⊠ g i) t) (M.ideal (od '' ⋃ k ∈ Ioc i n, g k)) ≤ c

variable [Inhabited J] {l : List J}

def Flags (B : J → Set R) (H δ t : ℝ) (c : ℝ≥0∞) (l : List J) (N : Set R) : Prop :=
  ∃ g, C.IsFlag B H δ t c l.length g l.getI ∧ N ⊆ M.span (⋃ k ≤ l.length, g k)

variable {C}

theorem ideal_odd_image_le (l : N ⊆ M.span Z) : M.ideal (od '' N) ≤ M.ideal (od '' Z) := M.ideal_le (M.hom_span od (fun _ => M.copy_poly _) l)

theorem Flags.mono (le : c ≤ c') (k : Z ⊆ M.span N) : C.Flags B H δ t c l N → C.Flags B H δ t c' l Z
  | ⟨g, h, s⟩ => ⟨g, ⟨h.1, h.2, h.3, h.4.trans le⟩, k.trans (span_le.2 s)⟩

theorem Flags.cons (h : C.Flags B H δ t c l N) (f : Z.Finite) (z : Z ⊆ C.tot H) (i : J) : ∃ g, g 0 = Z ∧
    C.IsFlag B H δ t (c + M.G (M.mul (B i ⊠ Z) t) (M.ideal (od '' N))) (l.length + 1) g (i :: l).getI ∧ Z ∪ N ⊆ M.span (⋃ k ≤ l.length + 1, g k) := by
  obtain ⟨g, h, s⟩ := h
  refine ⟨(·.casesOn Z g), rfl, ⟨(·.casesOn f h.1), (·.casesOn z h.2), h.3, ?_⟩, union_subset (fun _ m => subset_span (mem_iUnion₂.2 ⟨0, Nat.zero_le _, m⟩))
    (s.trans (span_mono (iUnion₂_subset fun k l => subset_iUnion₂_of_subset (k + 1) (by simpa) le_rfl)))⟩
  rw [Finset.sum_range_succ']
  refine add_le_add (h.4.trans' (Finset.sum_le_sum fun _ _ => M.G.anti_right (M.ideal_mono (image_mono ?_)))) (M.G.anti_right (ideal_odd_image_le (s.trans (span_mono ?_)))) <;>
    exact iUnion₂_subset fun k l => subset_iUnion₂_of_subset (k + 1) (by simpa using l) le_rfl

theorem Flags.divide (h : C.Flags B H δ t c l N) {Z : J → Set R} {H'} (f : ∀ j, (Z j).Finite) (z : ∀ j, Z j ⊆ C.tot H) (b : ∀ j, B j ⊆ C.tot H') (s : List J) :
    C.Flags B H δ t (c + M.G (M.mul (⋃ j ∈ s, B j ⊠ Z j) t) (M.ideal (od '' N))) (s ++ l) ((⋃ j ∈ s, Z j) ∪ N) := by
  induction s with
  | nil => exact h.mono le_self_add (by simp)
  | cons i s ih =>
    obtain ⟨g, -, k⟩ := ih.cons (f i) (z i) i
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left, union_assoc]
    refine Flags.mono (l := i :: (s ++ l)) ?_ subset_span ⟨g, k⟩
    rw [M.mul_union, sup_comm, M.G.sup_left, add_assoc]
    gcongr
    refine sup_le (M.le_ideal (iUnion₂_subset fun j _ => (C.tot.tens (b j) (z j)).trans (C.tot_le _).choose_spec) (iUnion₂_subset fun j m => tens_subset.2 fun x p y q => ?_))
      (by gcongr; simp)
    rw [(Grand.Variety.commute_evenEmbedding_oddEmbedding x y).eq]
    exact M.mul_mem (subset_span (mem_image_of_mem _ (.inl (mem_iUnion₂.2 ⟨j, m, q⟩)))) (M.copy_poly _ (tot_poly (b j p)))

theorem exists_isFlag (h : M.Rules) (fin : C.mult 1 ≠ ∞) (pos : 0 < ε) : ∃ H, ∃ ε' > 0, ∀ (J : Type) [Fintype J] [Inhabited J], ∀ θ > 0, ∃ n j,
    ∀ ⦃B : J → Set R⦄ ⦃p : J → R⦄ ⦃H' t δ⦄, (∀ j, (B j).Finite) → (∀ j, B j ⊆ C.tot H') → (∀ j, p j ∈ C.tot 1) → 1 ∈ M.span (range p) →
      C.Faint θ ε' (⋃ j, B j ⊠ {p j}) → 0 < t → 0 < δ → ∃ g, g 0 = 1 ∧ C.IsFlag B H δ t (.ofReal ε) n g j := by
  obtain ⟨H, ε', p', chain⟩ := exists_chain h fin pos
  refine ⟨1 + |H|, ε', p', fun J _ _ θ pθ => ?_⟩
  obtain ⟨n, chain⟩ := chain θ pθ
  let i : J := default
  refine ⟨((Finset.univ.toList ++ ·)^[n] ([] : List J)).length + 1, (i :: (Finset.univ.toList ++ ·)^[n] []).getI, fun B p H' t δ f b low unit faint pt pδ => ?_⟩
  have finite := finite_iUnion fun j => finite_tens (f j) (finite_singleton (p j))
  obtain ⟨g, first, last, rows, small⟩ := chain ⟨finite, iUnion_subset fun j => C.tot.tens (b j) (singleton_subset_iff.2 (low j)), faint⟩ pt pδ
  have main (a) (l : a ≤ n) : C.Flags B (1 + |H|) δ t (∑ a ∈ .Ico a n, M.G (M.mul ((⋃ j, B j ⊠ {p j}) ⊠ g a) t) (M.ideal (od '' g (a + 1))))
      ((Finset.univ.toList ++ ·)^[n - a] []) (od '' g a) := by
    induction l using Nat.decreasingInduction with
    | self =>
      have k := ((Rel.mk (rows n le_rfl).1 (rows n le_rfl).2 last).moved TestsBoundedBy.odd).mono (H' := 1 + |H|) (by linarith [le_abs_self H]) le_rfl le_rfl
      rw [Nat.sub_self]
      exact ⟨fun _ => od '' g n, ⟨fun _ => k.1, fun _ => k.2, k.3, by simp⟩, fun _ m => subset_span (mem_iUnion₂.2 ⟨0, le_rfl, m⟩)⟩
    | of_succ a l ih =>
      obtain ⟨x, y⟩ := rows a l.le
      rw [show n - a = n - (a + 1) + 1 by omega, Function.iterate_succ_apply']
      refine (ih.divide (fun j => finite_tens (finite_singleton (p j)) x) (fun j => C.tot.tens (singleton_subset_iff.2 (low j)) (y.trans (C.tot.mono (le_abs_self H)))) b Finset.univ.toList).mono ?_ ?_
      · rw [Finset.sum_eq_sum_Ico_succ_bot l, add_comm]
        obtain ⟨γ, e⟩ := Grand.Variety.exists_assoc
        refine add_le_add (le_trans (le_of_eq ?_) (M.copy_le γ (finite_tens finite x) ((rows _ l).1.image od))) le_rfl
        simp [Grand.Variety.tens_eq, image2_iUnion_left, image_iUnion, image_image2, image2_image_left, image2_image_right, image_image, smul_mul', e, mul_assoc]
      · rw [← Grand.Variety.one_tens]
        refine (M.tens_span (one_subset.2 unit) subset_span).trans (span_mono (tens_subset.2 (forall_mem_range.2 fun j _ m => .inl ?_)))
        exact mem_iUnion₂.2 ⟨j, by simp, mul_mem_tens (mem_singleton _) m⟩
  obtain ⟨g', e, flag, -⟩ := (main 0 n.zero_le).cons finite_one (one_subset.2 (C.tot.one (by positivity))) i
  refine ⟨g', e, flag.1, flag.2, flag.3, flag.4.trans ?_⟩
  have sub := C.tot.tens (b i) Rel.one.2
  rwa [M.G.eq_zero (M.le_ideal (sub.trans (C.tot_le _).choose_spec) fun z m => one_mul z ▸ M.mul_mem (subset_span (by simp [first])) (tot_poly (sub m))),
    add_zero, ← Finset.range_eq_Ico]

end FormsAsCovers.Summit.Diagonal.Layers.Room.Contacts
