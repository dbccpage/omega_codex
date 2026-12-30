import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement

namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem relIndex_mul_le_card_of_disjoint {G α : Type} [Group G] [Fintype α] (H K : Subgroup G) (S : G → Finset α) (T : Finset α)
    (N : ℕ) (hN : ∀ r ∈ K, N ≤ (S r).card) (hT : ∀ r ∈ K, S r ⊆ T)
    (hd : ∀ r ∈ K, ∀ r' ∈ K, ∀ x, x ∈ S r → x ∈ S r' → r⁻¹ * r' ∈ H) :
    H.relIndex K * N ≤ T.card := by
  classical
  rcases Nat.eq_zero_or_pos (H.relIndex K) with h0 | hpos
  · simp [h0]
  have hfin : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero hpos.ne'
  letI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  have hc : H.relIndex K = Fintype.card (K ⧸ H.subgroupOf K) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  let f : (K ⧸ H.subgroupOf K) → Finset α := fun c => S ((Quotient.out c : K) : G)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (K ⧸ H.subgroupOf K))) f := by
    intro c _ c' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    have h1 := hd _ (Quotient.out c).2 _ (Quotient.out c').2 x hx hx'
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using h1)
  calc H.relIndex K * N = ∑ _c : K ⧸ H.subgroupOf K, N := by simp [hc]
    _ ≤ ∑ c : K ⧸ H.subgroupOf K, (f c).card := Finset.sum_le_sum fun c _ => hN _ (Quotient.out c).2
    _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => hT _ (Quotient.out c).2)

variable {X : Ctx p} {A : Arith X} (Φ : Fam A)

def ancestorAtLevel₄ {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel₄ x (j + 1) (by omega))
termination_by m - j

theorem ancestor_self_level {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel₄ Φ x m h = x := by
  rw [ancestorAtLevel₄]; simp

theorem ancestor_eq_parent_ancestor_succ {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel₄ Φ x j hj.le = Φ.par j (ancestorAtLevel₄ Φ x (j + 1) hj) := by
  rw [ancestorAtLevel₄]; simp [hj.ne]

theorem ancestor_map_comm {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel₄ Φ (T m x) j hj = T j (ancestorAtLevel₄ Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestor_self_level, ancestor_self_level]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestor_eq_parent_ancestor_succ Φ _ j hlt, ancestor_eq_parent_ancestor_succ Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end
end AbsoluteGrothendieck.W77.ChainCounting
