import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Finset Pointwise

theorem n1_orb {G X M : Type} [AddGroup G] [Fintype G] [AddAction G X] [DecidableEq X] [AddCommMonoid M] (f : X → M) (T : Finset X)
    (hT : ∀ (g : G), ∀ s ∈ T, g +ᵥ s ∈ T) (hf : ∀ (g : G), ∀ s ∈ T, g +ᵥ s = s → g = 0) :
    ∃ R ⊆ T, ∑ s ∈ T, f s = ∑ s ∈ R, ∑ g : G, f (g +ᵥ s) := by
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨∅, subset_rfl, by simp⟩
  have hO : univ.image (fun g : G => g +ᵥ s) ⊆ T := by
    intro t ht
    obtain ⟨g, -, rfl⟩ := mem_image.1 ht
    exact hT g s hs
  have h0 : s ∈ univ.image (fun g : G => g +ᵥ s) := mem_image.2 ⟨0, mem_univ _, zero_vadd _ _⟩
  obtain ⟨R, hR, e⟩ := ih (T \ univ.image (fun g : G => g +ᵥ s)) (sdiff_ssubset hO ⟨s, h0⟩)
    (fun g t ht => by
      rw [mem_sdiff] at ht ⊢
      refine ⟨hT g t ht.1, fun h => ht.2 ?_⟩
      obtain ⟨k, -, hk⟩ := mem_image.1 h
      exact mem_image.2 ⟨-g + k, mem_univ _, by rw [add_vadd, hk, neg_vadd_vadd]⟩)
    (fun g t ht => hf g t (mem_sdiff.1 ht).1)
  have hs' : s ∉ R := fun h => (mem_sdiff.1 (hR h)).2 h0
  refine ⟨insert s R, insert_subset hs (hR.trans sdiff_subset), ?_⟩
  rw [sum_insert hs', ← e, ← sum_sdiff hO, add_comm, sum_image]
  intro g _ k _ h
  have h1 : (-g + k) +ᵥ s = s := by
    have h2 : g +ᵥ s = k +ᵥ s := h
    rw [add_vadd, ← h2, neg_vadd_vadd]
  exact neg_add_eq_zero.1 (hf _ s hs h1)

theorem n1_free {p : ℕ} [Fact p.Prime] (j : ZMod p) (S : Finset (ZMod p)) (h1 : S.Nonempty) (h2 : S ≠ univ) (h : j +ᵥ S = S) : j = 0 := by
  by_contra hj
  obtain ⟨s, hs⟩ := h1
  have key : ∀ n : ℕ, (n : ZMod p) * j + s ∈ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      have : j +ᵥ ((n : ZMod p) * j + s) ∈ j +ᵥ S := vadd_mem_vadd_finset ih
      rw [h] at this
      convert this using 1
      simp only [vadd_eq_add]; push_cast; ring
  refine h2 (eq_univ_of_forall fun t => ?_)
  have := key ((t - s) / j).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hj, sub_add_cancel] at this

theorem n1_prod {p : ℕ} [NeZero p] {M : Type} [CommMonoid M] (f : ℕ → M) : ∏ i ∈ range p, f i = ∏ j : ZMod p, f j.val :=
  prod_nbij' (fun i => (i : ZMod p)) ZMod.val (by simp) (by simpa using ZMod.val_lt) (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi))
    (fun j _ => ZMod.natCast_zmod_val j) (fun i hi => by rw [ZMod.val_cast_of_lt (mem_range.1 hi)])

theorem n1_sum {p : ℕ} [NeZero p] {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ i ∈ range p, f i = ∑ j : ZMod p, f j.val :=
  n1_prod (M := Multiplicative M) f

theorem n1_norm {p : ℕ} [Fact p.Prime] (g : G0 p) (z : Qb p) : ‖g z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv g z).symm

theorem n1_split {p : ℕ} [hp : Fact p.Prime] {M : Type} [CommRing M] (a : ZMod p → M) :
    ∏ j, (1 + a j) = 1 + (∑ j, a j + ∑ S ∈ univ.filter (fun S : Finset (ZMod p) => 2 ≤ S.card ∧ S ≠ univ), ∏ j ∈ S, a j) + ∏ j, a j := by
  have hc : 2 ≤ (univ : Finset (ZMod p)).card := by rw [card_univ, ZMod.card]; exact hp.out.two_le
  have e : (univ : Finset (ZMod p)).powerset = insert ∅ (insert univ ((univ.image fun j : ZMod p => ({j} : Finset (ZMod p))) ∪
      univ.filter (fun S : Finset (ZMod p) => 2 ≤ S.card ∧ S ≠ univ))) := by
    ext S
    simp only [mem_powerset, subset_univ, mem_insert, mem_union, mem_image, mem_univ, mem_filter, true_and, true_iff]
    by_cases h : S = univ
    · exact .inr (.inl h)
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card) with h0 | h0 | h0
    · exact .inl (card_eq_zero.1 h0)
    · obtain ⟨j, rfl⟩ := card_eq_one.1 h0
      exact .inr (.inr (.inl ⟨j, rfl⟩))
    · exact .inr (.inr (.inr ⟨h0, h⟩))
  rw [prod_one_add, e, sum_insert, sum_insert, sum_union, sum_image (fun i _ j _ h => singleton_injective h)]
  · simp only [prod_empty, prod_singleton]; ring
  · rw [disjoint_left]
    intro S h1 h2
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1
    simp at h2
  · rw [mem_union, not_or]
    refine ⟨fun h1 => ?_, by simp⟩
    obtain ⟨j, -, h⟩ := mem_image.1 h1
    rw [← h] at hc; simp at hc
  · rw [mem_insert, mem_union, not_or, not_or]
    refine ⟨fun h => ?_, by simp, by simp⟩
    rw [← h] at hc; simp at hc

theorem n1_holds : N1 := by
  intro p hp σ x hx h1
  have per : ∀ n, (σ ^ (n % p)) x = (σ ^ n) x := by
    intro n
    have : ∀ k, (σ ^ (p * k)) x = x := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, hx, ih]
    conv_rhs => rw [← Nat.mod_add_div n p, pow_add, AlgEquiv.mul_apply, this]
  let a : ZMod p → Qb p := fun j => (σ ^ j.val) x
  have ha : ∀ i j : ZMod p, (σ ^ i.val) (a j) = a (i + j) := fun i j => by
    simp only [a]
    rw [ZMod.val_add, per, pow_add, AlgEquiv.mul_apply]
  obtain ⟨R, hR, e⟩ := n1_orb (G := ZMod p) (fun S : Finset (ZMod p) => ∏ j ∈ S, a j) (univ.filter (fun S : Finset (ZMod p) => 2 ≤ S.card ∧ S ≠ univ))
    (fun g S h => by
      simp only [mem_filter, mem_univ, true_and, ne_eq, ← card_eq_iff_eq_univ, card_vadd_finset] at h ⊢
      exact h)
    (fun g S h => n1_free g S (card_pos.1 (by have := (mem_filter.1 h).2.1; omega)) (mem_filter.1 h).2.2)
  refine ⟨∑ S ∈ R, ∏ j ∈ S, a j, sum_mem fun S _ => prod_mem fun j _ => Subring.subset_closure ⟨_, rfl⟩, ?_, ?_⟩
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun S hS => ?_
    simp only [norm_prod, a, n1_norm, prod_const]
    exact pow_le_pow_of_le_one (norm_nonneg _) h1 (mem_filter.1 (hR hS)).2.1
  · rw [n1_prod, n1_prod, n1_sum]
    simp only [map_add, map_one, map_sum, map_prod, ha, sum_add_distrib]
    rw [n1_split a, e, sum_comm]
    congr 3
    refine sum_congr rfl fun i _ => sum_congr rfl fun S _ => ?_
    exact prod_image (g := fun s => i + s) (fun s _ t _ h => add_left_cancel h)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
