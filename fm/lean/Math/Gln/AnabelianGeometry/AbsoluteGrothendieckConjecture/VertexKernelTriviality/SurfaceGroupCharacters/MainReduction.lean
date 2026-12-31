import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.MovedClasses

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels Filter
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll QuotientKernel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem surfaceGroupSetup_of_openSubgroups (hT0 : OpenSubgroupsAreSurfaceGroups) (p : ℕ) [Fact p.Prime] : LeglessGraphSystems.InvariantOpenTripleExists p := by
  intro F _ _ _ _ _ _ g α β φ B0 T hg he hφ hT hS
  have hp : p.Prime := Fact.out
  obtain ⟨N, a1, a2, a3, ⟨c, a4⟩, a5⟩ := exists_open_pPower_relIndex_avoiding hp (B0 : Subgroup F) B0.isOpen T fun t ht => (hT t ht).2
  obtain ⟨S, s1, s2⟩ := exists_finset_conjugacy_representatives a1 a2 a3 T fun t ht => ⟨(hT t ht).1, a5 t ht⟩
  have hpw : ∀ w ∈ (B0 : Subgroup F), w ^ p ^ c ∈ N := fun w hw => a4 ▸ pow_relIndex_mem_of_normalizer a2 a3 hw
  obtain ⟨j, hj⟩ := hφ.2 ⟨N, a1⟩
  have kN : PreservesSubgroup (φ ^ p ^ j) N := preserves_of_apply_mul_inv_mem₂ hj
  have kB : PreservesSubgroup (φ ^ p ^ j) B0 := preserves_of_apply_mul_inv_mem₂ fun f => a2 (hj f)
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N a1
  refine ⟨j, ⟨N, a1⟩, fun b => ?_⟩
  have hcB : ∀ t ∈ T, ∀ m ∈ B0, m * t * m⁻¹ ∈ (B0 : Subgroup F) := fun t ht m hm =>
    mul_mem (mul_mem hm (hT t ht).1) (inv_mem hm)
  have hev : ∀ᶠ K : ℕ in atTop, ∀ t ∈ T, ∀ q : F ⧸ N, q.out ∈ B0 → ∀ y ∈ N, ∀ x : F,
      x = y * (q.out * t * q.out⁻¹) ^ p ^ c * y⁻¹ → x ^ p ^ b ∉ QuotientKernel (allCharactersHom N (cyclicPrimePowerGroup p (c + K))) ∧
        (φ ^ (p ^ j * p ^ b)) x * x⁻¹ ∉ QuotientKernel (allCharactersHom N (cyclicPrimePowerGroup p (c + K))) := by
    refine (eventually_all_finset T).2 fun t ht => eventually_all.2 fun q => ?_
    by_cases hq : q.out ∈ B0
    · have h1 := hcB t ht _ hq
      refine (su0_key hT0 hg he a1 (a3 h1) (fun h => a5 t ht ?_) (hpw _ h1) hφ.1
        (mul_pos (pow_pos hp.pos j) (pow_pos hp.pos b)) (by rw [pow_mul]; exact preserves_aut_pow kN _)
        (hS ⟨N, a1⟩ ⟨a2, a3⟩ ⟨c, a4⟩ t ht _ hq _ (hpw _ h1)) b).mono fun K h _ => h
      simpa [mul_assoc] using conj_mem_of_mem_normalizer (a3 ((B0 : Subgroup F).inv_mem hq)) h
    · exact Eventually.of_forall fun K h => absurd h hq
  obtain ⟨K, hK, hK2⟩ := (hev.and (eventually_ge_atTop (2 * S.card + 1))).exists
  let C := cyclicPrimePowerGroup p (c + K)
  have := finite_characters_openSubgroup hT0 hg he a1 C
  let H : S → Subgroup (gr_H N C) := fun w => (characterEval N C ⟨_, hpw w (s1 w w.2).1⟩).ker
  have hH : ∀ w : S, 2 * S.card + 1 < (H w).index := fun w =>
    hK2.trans_lt (lt_index_ker_character_evaluation hT0 hg he a1 (a3 (s1 w w.2).1) (s1 w w.2).2 _ _)
  have hout : ∀ (B : OpenSubgroup F), (∀ w : S, ∃ χ : gr_H N C, χ ∉ H w ∧ (B : Subgroup F) ≤ QuotientKernel χ.1) →
      Out B0 ⟨N, a1⟩ B T := fun B hB t ht m hm => by
    refine ⟨p ^ c, hpw _ (mul_mem (mul_mem hm (hT t ht).1) (inv_mem hm)), fun h => ?_⟩
    obtain ⟨w, hw, n, hn, hwn⟩ := s2 t ht m hm
    obtain ⟨χ, h1, h2⟩ := hB ⟨w, hw⟩
    have h3 := conj_mem_characterKernel χ.1 n⁻¹ (N.inv_mem hn) _ (h2 h)
    rw [hwn, conj_pow] at h3
    have h4 : w ^ p ^ c ∈ QuotientKernel χ.1 := by simpa [mul_assoc] using h3
    exact h1 ((mem_characterKernel_iff _ _).1 h4).2
  have hA := characterKernel_le₂ (allCharactersHom N C)
  refine ⟨⟨QuotientKernel (allCharactersHom N C), all_open N C a1⟩, ⟨⟨a2, a3⟩,
    ⟨hA.trans a2, le_normalizer_of_forall_conj_mem fun g hg => all_norm N C g (a3 hg)⟩, hA, ?_, commutator_mem_characterKernel N _ _, kB, kN,
    preserves_commonKernel_characters (continuous_mulAut_pow₃ hφ.1 _) kN⟩, fun t ht m hm => ?_, fun y hy hyA => ?_⟩
  · have h := relIndex_characterKernel_dvd_card (allCharactersHom N C) le_rfl
    rw [Nat.card_fun, gr_card_A, ← pow_mul] at h
    obtain ⟨a, ha⟩ := gr_pow_of_dvd hp h
    refine ⟨a + c, ?_⟩
    show (QuotientKernel (allCharactersHom N C)).relIndex B0 = _
    rw [← Subgroup.relIndex_mul_relIndex _ N _ hA a2, ha, a4, pow_add]
  · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N m
    have hq : ((m : F) : F ⧸ N).out ∈ B0 := by rw [hn]; exact mul_mem hm (a2 n.2)
    have h := hK t ht _ hq (m * (n : F)⁻¹ * m⁻¹) (conj_mem_of_mem_normalizer (a3 hm) (N.inv_mem n.2)) ((m * t * m⁻¹) ^ p ^ c)
      (by rw [hn, conj_pow, conj_pow]; group)
    rw [pow_mul] at h
    exact ⟨p ^ c, hpw _ (hcB t ht m hm), h⟩
  · obtain ⟨χ, h1, h2⟩ := exists_not_mem_of_large_index_cover S.attach (characterEval N C ⟨y, hy⟩).ker H (fun h => hyA ((mem_kernel_allCharactersHom_iff N C y).2 fun χ =>
      (mem_characterKernel_iff _ _).2 ⟨hy, (h ▸ Subgroup.mem_top χ : χ ∈ (characterEval N C ⟨y, hy⟩).ker)⟩))
      fun w _ => by rw [Finset.card_attach]; exact (Nat.lt_succ_self _).trans (hH w)
    exact ⟨⟨QuotientKernel χ.1, isOpen_characterKernel a1 χ.1 χ.2⟩, fun f hf => (mem_kernel_allCharactersHom_iff N C f).1 hf χ, characterKernel_le₂ χ.1,
      fun h => h1 ((mem_characterKernel_iff _ _).1 h).2, exists_zpowers_sup_characterKernel_eq N C χ.1,
      hout _ fun w => ⟨χ, h2 w (Finset.mem_attach _ w), le_rfl⟩⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
