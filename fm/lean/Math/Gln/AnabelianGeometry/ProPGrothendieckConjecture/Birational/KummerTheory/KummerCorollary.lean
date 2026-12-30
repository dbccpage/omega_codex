import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Finset

theorem proLRootFixing_of_charactersAreKummer (_ku : CharactersAreKummer) (hy : RootFixingSubgroupProperties) : ProLRootFixingOverClosedSubfield := by
  intro l _ F Ω _ _ _ _ _ k _ y pr cy h a ha
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have fo : ∀ a, ∃ n, (y ^ l ^ n) a = a := fun a => by
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Ω ≃ₐ[F] Ω) (stabilizer_isOpen_of_isIntegral (K := F) a) (one_mem _)
    obtain ⟨n, m⟩ := pr V
    exact ⟨n, hV m⟩
  have l0 : 0 < l := (Fact.out : l.Prime).pos
  have H := hy l Ω y.toRingEquiv ⊤ (fun a => by
    obtain ⟨n, e⟩ := fo a
    exact ⟨l ^ n, pow_pos l0 n, by rwa [AlgEquiv.coe_pow] at e⟩) cy
  obtain ⟨n, e⟩ := fo a
  have N0 : l ^ n ≠ 0 := (pow_pos l0 n).ne'
  have : NeZero (l ^ n) := ⟨N0⟩
  have : NeZero ((l ^ n : ℕ) : k) := ⟨Nat.cast_ne_zero.2 N0⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (l ^ n)
  have hw : IsPrimitiveRoot (ω : Ω) (l ^ n) := hω.map_of_injective (f := k.subtype) Subtype.val_injective
  have mk : ∀ i : ℕ, (y ^ i) a ∈ k := fun i => by
    induction i with
    | zero => exact ha
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply]; exact (h _ ih).1
  have fx : ∀ z ∈ k, z ^ l ^ n = 1 → y (∑ i ∈ range (l ^ n), z ^ i * (y ^ i) a) = ∑ i ∈ range (l ^ n), z ^ i * (y ^ i) a := fun z m o => by
    have mb : ∑ i ∈ range (l ^ n), z ^ i * (y ^ i) a ∈ k := sum_mem fun i _ => mul_mem (pow_mem m i) (mk i)
    have q : z * y (∑ i ∈ range (l ^ n), z ^ i * (y ^ i) a) = ∑ i ∈ range (l ^ n), z ^ i * (y ^ i) a := by
      have := (sum_range_succ (fun i => z ^ i * (y ^ i) a) (l ^ n)).symm.trans (sum_range_succ' _ _)
      rw [o, e, pow_zero, pow_zero, AlgEquiv.one_apply, add_left_inj] at this
      conv_rhs => rw [this]
      rw [map_sum, mul_sum]
      exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, cy n z o, pow_succ' y, AlgEquiv.mul_apply]; ring
    refine (H _).2.2.1 ?_ (h _ (pow_mem mb (l ^ n))).2 n _ rfl
    conv_rhs => rw [← q, mul_pow, o, one_mul]
    exact map_pow y _ _
  have s : ∑ j ∈ range (l ^ n), ∑ i ∈ range (l ^ n), ((ω : Ω) ^ j) ^ i * (y ^ i) a = (l ^ n : ℕ) * a := by
    rw [sum_comm, sum_eq_single 0 (fun i m o => ?_) fun o => absurd (mem_range.2 (pow_pos l0 n)) o]
    · simp
    · have := geom_sum_mul ((ω : Ω) ^ i) (l ^ n)
      rw [pow_right_comm, hw.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, or_iff_left (hw.pow_ne_one_of_pos_of_lt o (mem_range.1 m))] at this
      simp only [pow_right_comm _ _ i]
      rw [← sum_mul, this, zero_mul]
  have t := congrArg y s
  rw [map_sum, sum_congr rfl fun j _ => fx _ (pow_mem ω.2 j) (by rw [pow_right_comm, hw.pow_eq_one, one_pow]), s, map_mul, map_natCast] at t
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 N0) t).symm
end ProPGrothendieck.Birational₂
