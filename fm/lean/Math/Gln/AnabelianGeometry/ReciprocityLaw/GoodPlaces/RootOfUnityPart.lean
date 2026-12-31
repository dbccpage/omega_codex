import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open Matrix Module Filter Topology

section field
variable {k : Type} [Field k] {N : ℕ} {A B : Matrix (Fin N) (Fin N) k} {x : Fin N → k}

theorem mem_maxGenEigenspace_one :
    x ∈ End.maxGenEigenspace (toLin' A) 1 ↔ ∃ m : ℕ, (A - 1) ^ m *ᵥ x = 0 := by
  simp only [End.mem_maxGenEigenspace, one_smul, ← toLin'_apply, toLin'_pow, map_sub, toLin'_one,
    End.one_eq_id]

theorem pow_sub_one_pow (A : Matrix (Fin N) (Fin N) k) (n m : ℕ) :
    (A ^ n - 1) ^ m = (∑ i ∈ .range n, A ^ i) ^ m * (A - 1) ^ m := by
  rw [← Commute.mul_pow ((geom_sum_mul A n).trans (mul_geom_sum A n).symm), geom_sum_mul]

theorem pow_sub_one_pow_mulVec {m : ℕ} (h : (A - 1) ^ m *ᵥ x = 0) (n : ℕ) :
    (A ^ n - 1) ^ m *ᵥ x = 0 := by
  rw [pow_sub_one_pow, ← mulVec_mulVec, h, mulVec_zero]

theorem mem_rootPart : x ∈ rootPart A ↔ ∃ n ≠ 0, ∃ m : ℕ, (A ^ n - 1) ^ m *ᵥ x = 0 := by
  rw [rootPart, Submodule.mem_iSup_of_directed]
  · simp only [mem_maxGenEigenspace_one]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n.ne_zero, h⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, Nat.pos_of_ne_zero hn⟩, h⟩⟩
  · refine fun a b => ⟨a * b, fun y => ?_, fun y => ?_⟩ <;>
      simp only [mem_maxGenEigenspace_one, PNat.mul_coe] <;> refine Exists.imp fun m h => ?_
    · exact pow_mul A a b ▸ pow_sub_one_pow_mulVec h b
    · exact pow_mul' A a b ▸ pow_sub_one_pow_mulVec h a

theorem rootPart_pow (A : Matrix (Fin N) (Fin N) k) {n : ℕ} (hn : n ≠ 0) :
    rootPart (A ^ n) = rootPart A := by
  ext x
  simp only [mem_rootPart]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨n * a, mul_ne_zero hn ha, pow_mul A n a ▸ h⟩,
    fun ⟨a, ha, m, h⟩ => ⟨a, ha, m, pow_right_comm A a n ▸ pow_sub_one_pow_mulVec h n⟩⟩

theorem map_mem_rootPart {M : ℕ} {C : Matrix (Fin M) (Fin M) k} (f : (Fin N → k) →ₗ[k] Fin M → k)
    (hf : ∀ y, f (A *ᵥ y) = C *ᵥ f y) (hx : x ∈ rootPart A) : f x ∈ rootPart C := by
  have pow {A C} (h : ∀ y, f (A *ᵥ y) = C *ᵥ f y) (n : ℕ) (y) : f (A ^ n *ᵥ y) = C ^ n *ᵥ f y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, h, ih, mulVec_mulVec]
  obtain ⟨n, hn, m, h⟩ := mem_rootPart.1 hx
  refine mem_rootPart.2 ⟨n, hn, m, ?_⟩
  rw [← pow (A := A ^ n - 1) fun y => by simp [sub_mulVec, pow hf], h, map_zero]

theorem mulVec_mem_rootPart {P : Matrix (Fin N) (Fin N) k} (h : P * A = B * P)
    (hx : x ∈ rootPart A) : P *ᵥ x ∈ rootPart B :=
  map_mem_rootPart P.mulVecLin (fun y => by simp [h]) hx

theorem rootPart_eq_bot_iff : rootPart A = ⊥ ↔ ∀ n ≠ 0, (A ^ n - 1).det ≠ 0 := by
  simp only [Submodule.eq_bot_iff, mem_rootPart]
  refine ⟨fun h n hn h0 => ?_, fun h x ⟨n, hn, m, hx⟩ => ?_⟩
  · obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact hx (h x ⟨n, hn, 1, by simpa using h0⟩)
  · exact eq_zero_of_mulVec_eq_zero (det_pow (A ^ n - 1) m ▸ pow_ne_zero m (h n hn)) hx

theorem rootPart_eq_ker (h : ∀ n ≠ 0, IsUnit (∑ i ∈ .range n, A ^ i)) {m : ℕ} (hm : N ≤ m) :
    rootPart A = LinearMap.ker (toLin' ((A - 1) ^ m)) := by
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    mem_rootPart.2 ⟨1, one_ne_zero, m, by rwa [pow_one]⟩
  obtain ⟨n, hn, a, hx⟩ := mem_rootPart.1 hx
  rw [pow_sub_one_pow, ← mulVec_mulVec] at hx
  rw [toLin'_pow, End.ker_pow_eq_ker_pow_finrank_of_le (by simpa)]
  refine End.ker_pow_le_ker_pow_finrank _ a ?_
  rw [← toLin'_pow]
  exact eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 ((h n hn).pow a)).ne_zero hx

end field

variable {ℓ N : ℕ} [Fact ℓ.Prime]

theorem exists_nhds_isUnit_geom_sum : ∃ U ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) ℚ_[ℓ]),
    ∀ A, (∀ i : ℕ, A ^ i ∈ U) → ∀ n ≠ 0, IsUnit (∑ i ∈ .range n, A ^ i) := by
  have hℓ : 0 < ‖(ℓ : ℚ_[ℓ])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  refine ⟨{A | ∀ a b, ‖(A - 1) a b‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ / 2}, ?_, fun A hA n => ?_⟩
  · refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    exact (((continuous_sub_right 1).matrix_elem a b).norm.tendsto' 1 0 (by simp)).eventually
      (eventually_le_nhds (half_pos hℓ))
  induction n using induction_on_primes generalizing A with
  | zero => simp
  | one => simp
  | prime_mul p n hp ih =>
    intro hn
    have split (n : ℕ) : ∑ i ∈ .range (p * n), A ^ i =
        (∑ i ∈ .range n, (A ^ p) ^ i) * ∑ i ∈ .range p, A ^ i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]
        simp only [pow_add, pow_mul, Finset.mul_sum]
    rw [split]
    refine (ih _ (fun i => pow_mul A p i ▸ hA _) (right_ne_zero_of_mul hn)).mul ?_
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨x, hx, h⟩
    have hle : ‖(ℓ : ℚ_[ℓ])‖ ≤ ‖(p : ℚ_[ℓ])‖ := by
      obtain rfl | hne := eq_or_ne ℓ p
      · rfl
      · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hne)]
        exact Padic.norm_p_lt_one.le
    have key : ‖(∑ i ∈ .range p, (A ^ i - 1)) *ᵥ x‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ / 2 * ‖x‖ := by
      have h0 : 0 ≤ ‖(ℓ : ℚ_[ℓ])‖ / 2 * ‖x‖ := by positivity
      refine (pi_norm_le_iff_of_nonneg h0).2 fun a => ?_
      rw [mulVec, dotProduct]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun b _ => ?_
      refine norm_mul_le_of_le ?_ (norm_le_pi_norm x b)
      simp only [Matrix.sum_apply]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun i _ => hA i a b
    rw [Finset.sum_sub_distrib, sub_mulVec, h, zero_sub, norm_neg, Finset.sum_const,
      Finset.card_range, smul_mulVec, one_mulVec, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], norm_smul] at key
    nlinarith [norm_pos_iff.2 hx]

theorem eventually_rootPart_eq_ker {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (ρ : G →ₜ* GL (Fin N) ℚ_[ℓ]) :
    ∀ᶠ g in 𝓝 1, ∀ m ≥ N,
      rootPart (ρ g).val = LinearMap.ker (toLin' (((ρ g).val - 1) ^ m)) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_isUnit_geom_sum (ℓ := ℓ) (N := N)
  obtain ⟨W, hWU, hW, h1⟩ := mem_nhds_iff.1
    ((Units.continuous_val.comp (map_continuous ρ)).tendsto' 1 1 (by simp) hU)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  filter_upwards [H.toOpenSubgroup.mem_nhds_one] with g hg m
  exact rootPart_eq_ker (h _ fun i => by simpa using hWU (hH (H.pow_mem hg i)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
