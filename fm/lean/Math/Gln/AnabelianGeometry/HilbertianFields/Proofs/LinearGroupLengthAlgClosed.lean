import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem abelianSimpleLength_add_of_index_le (hX : HilbertianFields.AbelianSimpleLengthExtension) (hM : HilbertianFields.AbelianSimpleLengthElementaryBounds) {G : Type} [Group G] [Finite G] (B : Subgroup G) (hB : B.Normal) {m r : ℕ}
    (hm : B.index ≤ m) (hr : AbelianSimpleLengthLE r B) : AbelianSimpleLengthLE (m + r) G := by
  refine hX G (G ⧸ B) (QuotientGroup.mk' B) m r ?_ ((hM (G ⧸ B)).1 _ _ hm (hM (G ⧸ B)).2.1) ?_
  · rw [MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective B)]
    infer_instance
  · rw [QuotientGroup.ker_mk']
    exact hr

theorem exists_abelian_normal_of_commute_conjugates {G : Type} [Group G] (y : G) (h : ∀ g, g * y * g⁻¹ * y = y * (g * y * g⁻¹)) :
    ∃ C : Subgroup G, C.Normal ∧ y ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := by
  have hZ : (Subgroup.centralizer (Set.range fun g : G => g * y * g⁻¹)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_centralizer_iff] at hn ⊢
    rintro _ ⟨u, rfl⟩
    have h1 : g⁻¹ * u * y * (g⁻¹ * u)⁻¹ * n = n * (g⁻¹ * u * y * (g⁻¹ * u)⁻¹) := hn _ ⟨g⁻¹ * u, rfl⟩
    calc u * y * u⁻¹ * (g * n * g⁻¹) = g * (g⁻¹ * u * y * (g⁻¹ * u)⁻¹ * n) * g⁻¹ := by group
      _ = g * (n * (g⁻¹ * u * y * (g⁻¹ * u)⁻¹)) * g⁻¹ := by rw [h1]
      _ = g * n * g⁻¹ * (u * y * u⁻¹) := by group⟩
  have hy : y ∈ Subgroup.centralizer (Set.range fun g : G => g * y * g⁻¹) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    exact h u
  have hy' : ∀ z ∈ Subgroup.centralizer (Set.range fun g : G => g * y * g⁻¹), z * y = y * z := fun z hz =>
    (Subgroup.mem_centralizer_iff.1 hz y ⟨1, by simp⟩).symm
  generalize Subgroup.centralizer (Set.range fun g : G => g * y * g⁻¹) = Z at hZ hy hy'
  refine ⟨Z ⊓ Subgroup.centralizer (Z : Set G), ⟨fun n hn g => ⟨hZ.conj_mem n hn.1 g, ?_⟩⟩,
    ⟨hy, Subgroup.mem_centralizer_iff.2 hy'⟩, fun a ha b hb => Subgroup.mem_centralizer_iff.1 hb.2 a ha.1⟩
  refine Subgroup.mem_centralizer_iff.2 fun z hz => ?_
  have h1 : g⁻¹ * z * g⁻¹⁻¹ * n = n * (g⁻¹ * z * g⁻¹⁻¹) := Subgroup.mem_centralizer_iff.1 hn.2 _ (hZ.conj_mem z hz g⁻¹)
  calc z * (g * n * g⁻¹) = g * (g⁻¹ * z * g⁻¹⁻¹ * n) * g⁻¹ := by group
    _ = g * (n * (g⁻¹ * z * g⁻¹⁻¹)) * g⁻¹ := by rw [h1]
    _ = g * n * g⁻¹ * z := by group

theorem abelianSimpleLength_of_nonscalar_commute_conjugates (hE : HilbertianFields.BoundedIndexReducibleOfAbelianNormal) (hR : HilbertianFields.ReducibleLinearGroupLength) (hX : HilbertianFields.AbelianSimpleLengthExtension) (hM : HilbertianFields.AbelianSimpleLengthElementaryBounds) {k G V : Type} [Field k] [IsAlgClosed k] [Group G]
    [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) {n c : ℕ} (hL : FiniteLinearGroupsLengthLE k n c)
    (hi : Function.Injective ρ) (hn : Module.finrank k V ≤ n + 1) (y : G) (h : ∀ g, g * y * g⁻¹ * y = y * (g * y * g⁻¹))
    (hy : ¬ ActsByScalar₅ ρ y) : AbelianSimpleLengthLE ((n + 1).factorial + (c + (c + 1))) G := by
  obtain ⟨C, hC, hyC, hc⟩ := exists_abelian_normal_of_commute_conjugates y h
  obtain ⟨B, hB, hidx, W, h0, h1, hW⟩ := hE k G V ρ C hc ⟨y, hyC, hy⟩
  refine abelianSimpleLength_add_of_index_le hX hM B hB (hidx.trans (Nat.factorial_le hn)) ?_
  exact hR k B V (MonoidHom.comp ρ B.subtype) n c hL (fun a b hab => Subtype.ext (hi hab)) hn
    ⟨W, h0, h1, fun g _ v hv => hW g g.2 v hv⟩

theorem linearGroupLengthAlgClosed_of_frattiniArgument (hF : HilbertianFields.FrattiniArgumentModuloCenter) (hE : HilbertianFields.BoundedIndexReducibleOfAbelianNormal) (hC : HilbertianFields.ScalarCommutatorsBoundedIndex) (hR : HilbertianFields.ReducibleLinearGroupLength) (hX : HilbertianFields.AbelianSimpleLengthExtension) (hM : HilbertianFields.AbelianSimpleLengthElementaryBounds) : HilbertianFields.LinearGroupLengthAlgClosed := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, fun k _ _ G V _ _ _ _ _ ρ hi hn => (hM G).2.2.1 fun a b => hi ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.1 (Nat.le_zero.1 hn)
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨((n + 1) ^ 2).factorial + ((n + 1).factorial + (c + (c + 1))) + 2, fun k _ _ G V _ _ _ _ _ ρ hi hn => ?_⟩
    by_cases hab : ∃ a b : G, a * b ≠ b * a
    swap
    · refine (hM G).1 1 _ (by omega) ((hM G).2.2.1 fun a b => ?_)
      by_contra h
      exact hab ⟨a, b, h⟩
    by_cases hz : ∃ y ∈ Subgroup.center G, ¬ ActsByScalar₅ ρ y
    · obtain ⟨y, hy, hs⟩ := hz
      exact (hM G).1 _ _ (by omega) (abelianSimpleLength_of_nonscalar_commute_conjugates hE hR hX hM ρ (hc k) hi hn y
        (fun g => Subgroup.mem_center_iff.1 hy _) hs)
    have hz' : ∀ y ∈ Subgroup.center G, ActsByScalar₅ ρ y := fun y hy => by
      by_contra h
      exact hz ⟨y, hy, h⟩
    obtain ⟨G', A, hA, hN, hnc, hcm, hlen⟩ := hF G hab
    refine hlen _ ?_
    obtain ⟨y, hyA, hyc⟩ := SetLike.not_le_iff_exists.1 hnc
    have hys : ¬ ActsByScalar₅ ρ y := by
      rintro ⟨s, hs⟩
      refine hyc (Subgroup.mem_center_iff.2 fun g => hi ?_)
      rw [map_mul, map_mul]
      refine LinearMap.ext fun v => ?_
      change ρ g (ρ y v) = ρ y (ρ g v)
      rw [hs, hs, map_smul]
    have hA' : (A.subgroupOf G').Normal := ⟨fun u hu g => hN g g.2 u hu⟩
    have hi' : Function.Injective (MonoidHom.comp ρ G'.subtype) := fun a b h => Subtype.ext (hi h)
    obtain ⟨B, hB, hidx, hAB, hcj⟩ := hC k G' V (MonoidHom.comp ρ G'.subtype) (A.subgroupOf G') hi' (fun a ha b hb =>
      hz' ((a : G) * b * (a : G)⁻¹ * (b : G)⁻¹) (hcm (Subgroup.commutator_mem_commutator ha hb)))
    refine abelianSimpleLength_add_of_index_le hX hM B hB (hidx.trans (Nat.factorial_le (Nat.pow_le_pow_left hn 2))) ?_
    have hy' : (⟨y, hA hyA⟩ : G') ∈ A.subgroupOf G' := hyA
    exact abelianSimpleLength_of_nonscalar_commute_conjugates hE hR hX hM (MonoidHom.comp (MonoidHom.comp ρ G'.subtype) B.subtype) (hc k)
      (fun a b h => Subtype.ext (hi' h)) hn ⟨⟨y, hA hyA⟩, hAB hy'⟩ (fun g => Subtype.ext (hcj g g.2 _ hy')) hys

end HilbertianFields.HilbertianProofs
