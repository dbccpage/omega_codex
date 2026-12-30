import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.AutomorphismImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.OneLevelTrees

namespace AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

open Classical in
theorem sum_ite_fixed_mul_eq_of_iterate {Q I : Type} [Fintype Q] [Fintype I] {l : ℕ} (hl : l.Prime) (τ : Q → Q)
    (hτ : ∀ q : Q, τ^[l] q = q) (r : I → Q) (f : Q → ℤ) (finv : ∀ q : Q, f (τ q) = f q)
    (cov : ∀ q : Q, f q ≠ 0 → ∃ (i : I) (k : ℕ), q = τ^[k] (r i))
    (inj : ∀ (i j : I) (k : ℕ), r i = τ^[k] (r j) → i = j) :
    ∑ q : Q, (if τ q = q then (l : ℤ) else 1) * f q = l * ∑ i : I, f (r i) := by
  have : Fact l.Prime := ⟨hl⟩
  have per : ∀ q : Q, Function.IsPeriodicPt τ l q := hτ
  have fk : ∀ (k : ℕ) (q : Q), f (τ^[k] q) = f q := fun k q => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', finv, ih]
  have back : ∀ (k : ℕ) (q : Q), τ^[(l - 1) * k] (τ^[k] q) = q := fun k q => by
    rw [← Function.iterate_add_apply, show (l - 1) * k + k = l * k by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne_zero
      simp [Nat.succ_mul]]
    exact (per q).mul_const k
  let O : I → Finset Q := fun i => (Finset.range l).image fun k : ℕ => τ^[k] (r i)
  have mO : ∀ (i : I) (q : Q), q ∈ O i ↔ ∃ k : ℕ, q = τ^[k] (r i) := fun i q => by
    simp only [O, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨k, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k % l, Nat.mod_lt _ hl.pos, by
      rw [h, (per _).iterate_mod_apply]⟩⟩
  have dj : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) O := fun i _ j _ hij => by
    refine Finset.disjoint_left.2 fun q h1 h2 => hij ?_
    obtain ⟨k, h1⟩ := (mO i q).1 h1
    obtain ⟨k', h2⟩ := (mO j q).1 h2
    refine inj i j ((l - 1) * k + k') ?_
    rw [Function.iterate_add_apply, ← h2, h1, back]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion O)) fun q _ hq => by
    by_contra h
    obtain ⟨i, hi⟩ := cov q (right_ne_zero_of_mul h)
    exact hq (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (mO i q).2 hi⟩), Finset.sum_biUnion dj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : τ (r i) = r i
  · have : O i = {r i} := by
      ext q
      rw [mO, Finset.mem_singleton]
      exact ⟨fun ⟨k, e⟩ => e.trans (Function.iterate_fixed h k), fun e => ⟨0, e⟩⟩
    rw [this, Finset.sum_singleton, if_pos h]
  · have hm : Function.minimalPeriod τ (r i) = l := Function.minimalPeriod_eq_prime (per _) h
    rw [Finset.sum_image fun a ha b hb e => Function.iterate_injOn_Iio_minimalPeriod (f := τ) (x := r i)
      (by simpa [hm] using ha) (by simpa [hm] using hb) e, Finset.sum_congr rfl (g := fun _ : ℕ => f (r i))]
    · simp
    · intro k _
      rw [if_neg, one_mul, fk]
      intro e
      apply h
      rw [← back k (r i), ← Function.iterate_succ_apply' τ, Function.iterate_succ_apply, e]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_mul_pow_inv_mem_of_mem_zpowers_sup {M : Subgroup F} {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M) (hl : 0 < l) (h : c ^ l ∈ M) {s : F}
    (hs : s ∈ Subgroup.zpowers c ⊔ M) : ∃ k : ℕ, s * (c ^ k)⁻¹ ∈ M := by
  obtain ⟨o, ho, i, hi⟩ := Ba.exists_mul_mem_of_mem_sup_of_le_normaliser ((Subgroup.zpowers_le).2 hc) hs
  have h0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i h0)
  refine ⟨k, ?_⟩
  have e : s * (c ^ k)⁻¹ = o⁻¹ * (c ^ l) ^ (i / l) := by
    have hi' : c ^ i = o * s := hi
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← hk, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hi', ← zpow_neg,
      ← zpow_add]
    congr 1
    have := Int.mul_ediv_add_emod i l
    omega
  rw [e]
  exact M.mul_mem (M.inv_mem ho) (M.zpow_mem h _)

theorem zpowers_sup_le_normalizer {M : Subgroup F} {c : F} (hc : c ∈ SubgroupNormaliser M) : Subgroup.zpowers c ⊔ M ≤ SubgroupNormaliser M :=
  sup_le ((Subgroup.zpowers_le).2 hc) (le_normaliser_self M)

theorem relIndex_zpowers_sup_eq_prime {M : Subgroup F} {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M) (hl : l.Prime) (h : c ^ l ∈ M) (hn : c ∉ M) :
    M.relIndex (Subgroup.zpowers c ⊔ M) = l := by
  have : Fact l.Prime := ⟨hl⟩
  have hN : (M.subgroupOf (Subgroup.zpowers c ⊔ M)).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    exact conj_mem_of_mem_normaliser₃ (zpowers_sup_le_normalizer hc g.2) hu⟩
  let c' : (Subgroup.zpowers c ⊔ M : Subgroup F) := ⟨c, Subgroup.mem_sup_left (Subgroup.mem_zpowers c)⟩
  let x : (Subgroup.zpowers c ⊔ M : Subgroup F) ⧸ M.subgroupOf (Subgroup.zpowers c ⊔ M) := QuotientGroup.mk c'
  have h1 : orderOf x = l := orderOf_eq_prime (by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact h) (by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hn)
  rw [← h1]
  refine (orderOf_eq_card_of_forall_mem_zpowers fun y => ?_).symm
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨k, hk⟩ := exists_mul_pow_inv_mem_of_mem_zpowers_sup hc hl.pos h s.2
  refine ⟨k, ?_⟩
  show x ^ (k : ℤ) = _
  rw [zpow_natCast, ← QuotientGroup.mk_pow, eq_comm, ← mul_inv_eq_one, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hk

open Classical in
theorem sum_ite_fixed_mul_eq_of_zpowers_sup {Q I : Type} [Fintype Q] [Fintype I] {M : Subgroup F} {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M)
    (hl : l.Prime) (h : c ^ l ∈ M) (A : F → Q → Q)
    (hm : ∀ g ∈ SubgroupNormaliser M, ∀ h ∈ SubgroupNormaliser M, ∀ v : Q, A (g * h) v = A g (A h v)) (hN : ∀ u ∈ M, ∀ v : Q, A u v = v)
    (r : I → Q) (f : Q → ℤ) (finv : ∀ q : Q, f (A c q) = f q)
    (cov : ∀ q : Q, f q ≠ 0 → ∃ i : I, ∃ s ∈ Subgroup.zpowers c ⊔ M, q = A s (r i))
    (inj : ∀ i j : I, ∀ s ∈ Subgroup.zpowers c ⊔ M, r i = A s (r j) → i = j) :
    ∑ q : Q, (if A c q = q then (l : ℤ) else 1) * f q = l * ∑ i : I, f (r i) := by
  have it : ∀ (k : ℕ) (q : Q), (A c)^[k] q = A (c ^ k) q := fun k q => by
    induction k with
    | zero => rw [pow_zero, hN 1 M.one_mem]; rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', hm c hc _ ((SubgroupNormaliser M).pow_mem hc k)]
  refine sum_ite_fixed_mul_eq_of_iterate hl (A c) (fun q => by rw [it, hN _ h]) r f finv (fun q hq => ?_) fun i j k e => ?_
  · obtain ⟨i, s, hs, e⟩ := cov q hq
    obtain ⟨k, hk⟩ := exists_mul_pow_inv_mem_of_mem_zpowers_sup hc hl.pos h hs
    refine ⟨i, k, ?_⟩
    rw [it, ← hN _ hk (A (c ^ k) (r i)), ← hm _ (le_normaliser_self M hk) _ ((SubgroupNormaliser M).pow_mem hc k), inv_mul_cancel_right, e]
  · exact inj i j (c ^ k) (Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers c)) k) (by rw [e, it])

end
end AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
