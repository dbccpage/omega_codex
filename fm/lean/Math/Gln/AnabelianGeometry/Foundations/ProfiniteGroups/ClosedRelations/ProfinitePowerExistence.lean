import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

namespace PadicSections
namespace G

theorem exists_nat_pow_mem_of_mem_zpowers {G : Type} [Group G] (N : Subgroup G) [N.Normal] (hN : 0 < N.index)
    (x y : G) (h : (QuotientGroup.mk x : G ⧸ N) ∈ Subgroup.zpowers (QuotientGroup.mk y : G ⧸ N)) :
    ∃ k : ℕ, x⁻¹ * y ^ k ∈ N := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  set m : ℤ := (N.index : ℤ) with hmdef
  have hm0 : 0 < m := by simp [hmdef, hN]
  have hym : (QuotientGroup.mk y : G ⧸ N) ^ N.index = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact N.pow_index_mem y
  have hymz : (QuotientGroup.mk y : G ⧸ N) ^ m = 1 := by
    rw [hmdef, zpow_natCast, hym]
  refine ⟨(k % m).toNat, ?_⟩
  rw [← QuotientGroup.eq, QuotientGroup.mk_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg k hm0.ne'), ← hk]
  conv_lhs => rw [← Int.mul_ediv_add_emod k m]
  rw [zpow_add, zpow_mul, hymz, one_zpow, one_mul]

end G
end PadicSections

namespace PadicSections
namespace G

theorem exists_isProfinitePow_of_mem_zpowers {G : Type} [Group G] [TopologicalSpace G] (x y : G)
    (h : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → 0 < N.index →
      (QuotientGroup.mk x : G ⧸ N) ∈ Subgroup.zpowers (QuotientGroup.mk y : G ⧸ N)) :
    ∃ i : ProfiniteInteger, IsProfinitePow y i x := by
  let I := {N : Subgroup G // IsOpenNormalSubgroup N ∧ 0 < N.index}
  let P := ∀ n : ℕ+, ZMod n
  let compat : Set P := {a | ∀ (m n : ℕ+) (hd : (m : ℕ) ∣ n), ZMod.castHom hd (ZMod m) (a n) = a m}
  let T : I → Set P := fun i => compat ∩
    {a | ∃ k : ℕ, (k : ZMod i.1.index) = a ⟨i.1.index, i.2.2⟩ ∧ x⁻¹ * y ^ k ∈ i.1}
  have hcl : IsClosed compat := by
    have e : compat = ⋂ m : ℕ+, ⋂ n : ℕ+, ⋂ hd : (m : ℕ) ∣ n,
        {a : P | ZMod.castHom hd (ZMod m) (a n) = a m} := by
      ext a; simp only [compat, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun hd => ?_
    exact isClosed_eq ((continuous_of_discreteTopology (f := ZMod.castHom hd (ZMod m))).comp
      (continuous_apply n : Continuous fun a : P => a n))
      (continuous_apply m : Continuous fun a : P => a m)
  have hTcl : ∀ i, IsClosed (T i) := by
    intro i
    refine hcl.inter ?_
    let j : ℕ+ := ⟨i.1.index, i.2.2⟩
    exact (isClosed_discrete {z : ZMod (j : ℕ) | ∃ k : ℕ, (k : ZMod (j : ℕ)) = z ∧
      x⁻¹ * y ^ k ∈ i.1}).preimage
      (continuous_apply j : Continuous fun a : P => a j)
  have hTne : ∀ i, (T i).Nonempty := by
    intro i
    have := i.2.1.2
    obtain ⟨k, hk⟩ := exists_nat_pow_mem_of_mem_zpowers i.1 i.2.2 x y (h i.1 i.2.1.1 i.2.2)
    exact ⟨(ProfiniteInteger.ofNat k).1, (ProfiniteInteger.ofNat k).2, k, rfl, hk⟩
  have hdir : Directed (· ⊇ ·) T := by
    intro i j
    have := i.2.1.2
    have := j.2.1.2
    have hne : (i.1 ⊓ j.1).index ≠ 0 :=
      Subgroup.index_inf_ne_zero (Nat.pos_iff_ne_zero.mp i.2.2) (Nat.pos_iff_ne_zero.mp j.2.2)
    let k : I := ⟨i.1 ⊓ j.1, ⟨by rw [Subgroup.coe_inf]; exact i.2.1.1.inter j.2.1.1, inferInstance⟩,
      Nat.pos_of_ne_zero hne⟩
    have key : ∀ l : I, k.1 ≤ l.1 → T k ⊆ T l := by
      intro l hl a ha
      obtain ⟨hc, k0, hk0, hm⟩ := ha
      refine ⟨hc, k0, ?_, hl hm⟩
      have hd : ((⟨l.1.index, l.2.2⟩ : ℕ+) : ℕ) ∣ ((⟨k.1.index, k.2.2⟩ : ℕ+) : ℕ) :=
        Subgroup.index_dvd_of_le hl
      rw [← hc _ _ hd, ← hk0]
      exact (map_natCast (ZMod.castHom hd _) k0).symm
    exact ⟨k, key i inf_le_left, key j inf_le_right⟩
  have : Nonempty I := ⟨⟨⊤, ⟨by rw [Subgroup.coe_top]; exact isOpen_univ, inferInstance⟩,
    by rw [Subgroup.index_top]; exact Nat.one_pos⟩⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir hTne
    (fun i => (hTcl i).isCompact) hTcl
  have hmem : ∀ i, a ∈ T i := Set.mem_iInter.mp ha
  refine ⟨⟨a, (hmem (Classical.arbitrary I)).1⟩, ?_⟩
  intro N hN hidx
  exact (hmem ⟨N, hN, hidx⟩).2

end G
end PadicSections
