import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.CommonKernel

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section

theorem lt_index_ker_characterEval {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [TotallyDisconnectedSpace F] {p : ℕ} [Fact p.Prime] {r : ℕ} {e : Fin (r + 1) → F} (he : FreeAll e)
    {N : Subgroup F} (hN : IsOpen (N : Set F)) {w : F} (hn : w ∈ SubgroupNormaliser N) (hw : w ∉ N) {c : ℕ} (hc : w ^ p ^ c ∈ N)
    (j : ℕ) : j < (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩).ker.index := by
  have hp : p.Prime := Fact.out
  obtain ⟨V, hV, hwV, ψ, h1, h2⟩ := exists_character_full_order_on_coset (l := p) (j := c + j) he hN hn hw
    (by rw [pow_add, pow_mul]; exact N.pow_mem hc _)
  let χ : gr_H N (cyclicPrimePowerGroup p (c + j)) := ⟨ψ.comp (Subgroup.inclusion hV),
    h1.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  rw [Subgroup.index_ker]
  set R := (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩).range
  have h3 : (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩ χ) ^ Nat.card R = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (G := R) (x := ⟨_, χ, rfl⟩))
  have h4 := h2 1 N.one_mem (p ^ c * Nat.card R) (by
    have h6 : ψ ⟨1 * w, V.mul_mem (hV N.one_mem) hwV⟩ ^ p ^ c = characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩ χ := by
      rw [← map_pow]
      exact congrArg ψ (Subtype.ext (show (1 * w) ^ p ^ c = w ^ p ^ c by rw [one_mul]))
    rw [pow_mul, h6, h3])
  have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos c) ((pow_add p c j).symm.dvd.trans h4)
  exact (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd Nat.card_pos h5)

theorem characterKernelSetup_holds (p : ℕ) [Fact p.Prime] : CharacterKernelSetup p := by
  intro F _ _ _ _ _ _ r e N0 T he hT
  have hp : p.Prime := Fact.out
  obtain ⟨N, a1, a2, a3, ⟨c, a4⟩, a5⟩ := exists_open_pPower_relIndex_avoiding hp (N0 : Subgroup F) N0.isOpen T fun t ht => (hT t ht).2
  obtain ⟨S, s1, s2⟩ := exists_finset_conjugacy_representatives a1 a2 a3 T fun t ht => ⟨(hT t ht).1, a5 t ht⟩
  have hpw : ∀ w ∈ (N0 : Subgroup F), w ^ p ^ c ∈ N := fun w hw => a4 ▸ pow_relIndex_mem_of_normalizer a2 a3 hw
  let C := cyclicPrimePowerGroup p (c + (2 * S.card + 1))
  have := finite_characters_of_free N C he a1
  let H : S → Subgroup (gr_H N C) := fun w => (characterEval N C ⟨_, hpw w (s1 w w.2).1⟩).ker
  have hH : ∀ w : S, 2 * S.card + 1 < (H w).index := fun w =>
    lt_index_ker_characterEval he a1 (a3 (s1 w w.2).1) (s1 w w.2).2 _ _
  have hout : ∀ (B : OpenSubgroup F), (∀ w : S, ∃ χ : gr_H N C, χ ∉ H w ∧ (B : Subgroup F) ≤ QuotientKernel χ.1) →
      Out N0 ⟨N, a1⟩ B T := fun B hB t ht m hm => by
    refine ⟨p ^ c, hpw _ (mul_mem (mul_mem hm (hT t ht).1) (inv_mem hm)), fun h => ?_⟩
    obtain ⟨w, hw, n, hn, hwn⟩ := s2 t ht m hm
    obtain ⟨χ, h1, h2⟩ := hB ⟨w, hw⟩
    have h3 := conj_mem_characterKernel χ.1 n⁻¹ (N.inv_mem hn) _ (h2 h)
    rw [hwn, conj_pow] at h3
    have h4 : w ^ p ^ c ∈ QuotientKernel χ.1 := by simpa [mul_assoc] using h3
    exact h1 ((mem_characterKernel_iff _ _).1 h4).2
  have hA := characterKernel_le₂ (allCharactersHom N C)
  refine ⟨⟨N, a1⟩, ⟨QuotientKernel (allCharactersHom N C), all_open N C a1⟩, ⟨a2, a3⟩,
    ⟨hA.trans a2, le_normalizer_of_forall_conj_mem fun g hg => all_norm N C g (a3 hg)⟩, hA, ?_, commutator_mem_characterKernel N _ _, hout _ fun w => ?_,
    fun y hy hyA => ?_⟩
  · have h := relIndex_characterKernel_dvd_card (allCharactersHom N C) le_rfl
    rw [Nat.card_fun, gr_card_A, ← pow_mul] at h
    obtain ⟨a, ha⟩ := gr_pow_of_dvd hp h
    refine ⟨a + c, ?_⟩
    show (QuotientKernel (allCharactersHom N C)).relIndex N0 = _
    rw [← Subgroup.relIndex_mul_relIndex _ N _ hA a2, ha, a4, pow_add]
  · have h : H w ≠ ⊤ := fun h => by
      have := hH w
      rw [h, Subgroup.index_top] at this
      omega
    obtain ⟨χ, -, hχ⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 h)
    exact ⟨χ, hχ, fun f hf => (mem_kernel_allCharactersHom_iff N C f).1 hf χ⟩
  · obtain ⟨χ, h1, h2⟩ := exists_not_mem_of_large_index_cover S.attach (characterEval N C ⟨y, hy⟩).ker H (fun h => hyA ((mem_kernel_allCharactersHom_iff N C y).2 fun χ =>
      (mem_characterKernel_iff _ _).2 ⟨hy, (h ▸ Subgroup.mem_top χ : χ ∈ (characterEval N C ⟨y, hy⟩).ker)⟩))
      fun w _ => by rw [Finset.card_attach]; exact (Nat.lt_succ_self _).trans (hH w)
    exact ⟨⟨QuotientKernel χ.1, isOpen_characterKernel a1 χ.1 χ.2⟩, fun f hf => (mem_kernel_allCharactersHom_iff N C f).1 hf χ, characterKernel_le₂ χ.1,
      fun h => h1 ((mem_characterKernel_iff _ _).1 h).2, exists_zpowers_sup_characterKernel_eq N C χ.1,
      hout _ fun w => ⟨χ, h2 w (Finset.mem_attach _ w), le_rfl⟩⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
