import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem tw_free {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hn : 1 ≤ n)
    (h3 : 3 ≤ 2 * g + n) (h : ProfiniteSurfaceGroupLocal.PreAll α β x) : ∃ e : Fin (2 * g + n - 2 + 1) → F, ProfiniteSurfaceGroupLocal.FreeAll e := by
  rw [show 2 * g + n - 2 + 1 = 2 * g + n - 1 by omega]
  exact ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr F g n α β x hn h

omit [Fact p.Prime] in
theorem tw_comm {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {M : Subgroup F} {k y d : F}
    (hy : y ∈ SubgroupNormaliser M) (hd : d ∈ SubgroupNormaliser M) (h1 : k * y * k⁻¹ * y⁻¹ ∈ M)
    (h2 : (d⁻¹ * k * d) * y * (d⁻¹ * k * d)⁻¹ * y⁻¹ ∈ M) :
    k * (d * y * d⁻¹ * y⁻¹) * k⁻¹ * (d * y * d⁻¹ * y⁻¹)⁻¹ ∈ M := by
  have h3 := conj_mem_of_mem_normaliser₃ hd h2
  have h4 := conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser M).mul_mem ((SubgroupNormaliser M).mul_mem ((SubgroupNormaliser M).mul_mem hd hy) ((SubgroupNormaliser M).inv_mem hd)) ((SubgroupNormaliser M).inv_mem hy))
    (M.inv_mem h1)
  have := M.mul_mem h3 h4
  convert this using 1
  group

theorem tw_two (hZ : Z_Cut p) (hC : CentraliserTheorem) (hA : CommonVertexKernelTrivial p) (hB : VertexGroupsMeetQuotient p) : VertexKernelSecondStep p := by
  intro l _ F _ _ _ _ _ _ g n α β x S N A hl hn h3 hP hS hAN hp hab hN1 w hw M0 hM0 v0 hv0 k0 hk0 hk0N
  by_contra hk0M
  obtain ⟨e, he⟩ := tw_free hn h3 hP
  have hfin : Finite (F ⧸ (A : Subgroup F)) := Subgroup.quotient_finite_of_isOpen _ A.isOpen
  have hq : ∀ q : F ⧸ (A : Subgroup F), ∃ M : OpenSubgroup F, Lam l N A M ∧ ∀ y ∈ N, y ∉ A → (y : F ⧸ (A : Subgroup F)) = q →
      ∃ N1 N' : OpenSubgroup F, A ≤ N1 ∧ N1 ≤ N ∧ y ∉ N1 ∧ Cyq N N1 ∧ DartsAndLegsFixed S x N A N1 ∧ Fpf l N N1 N' ∧
        Tight ((N : Subgroup F).index * (2 * g + n - 2)) N N1 N' ∧ M ≤ N' := by
    intro q
    by_cases hex : ∃ y ∈ N, y ∉ A ∧ (y : F ⧸ (A : Subgroup F)) = q
    · obtain ⟨y0, hy0, hy0A, rfl⟩ := hex
      obtain ⟨N1, a1, a2, a3, a4, a5⟩ := hN1 y0 hy0 hy0A
      have hn1 := normalIn_of_abelian_quotient hab a1 a2
      have hp1 : HasPrimePowerIndex p N1 N := (Pp_iff_forall_pow_mem hn1.2).2 fun s hs => by
        obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem hAN.2).1 hp s hs
        exact ⟨a, a1 ha⟩
      obtain ⟨N', b1, b2⟩ := hZ l F _ e N N1 hl he hn1 hp1 a4
      refine ⟨A ⊓ N', levelRelation_lam_inf hAN.1 a1 a2 (levelRelation_lam_self hAN) b1.1, fun y hy _ hyq => ⟨N1, N', a1, a2, fun h => a3 ?_,
        a4, a5, b1, b2, inf_le_right⟩⟩
      have := N1.toSubgroup.mul_mem h (a1 (QuotientGroup.eq.1 hyq))
      simpa using this
    · exact ⟨A, levelRelation_lam_self hAN, fun y hy hyA hyq => absurd ⟨y, hy, hyA, hyq⟩ hex⟩
  choose Mq hMq1 hMq2 using hq
  obtain ⟨M2, hM2, hM2q⟩ := levelRelation_lam_fin hAN Mq hMq1
  have hM1 := levelRelation_lam_inf hAN.1 le_rfl hAN.1 hM0 hM2
  obtain ⟨M, hM, hMM, hcent⟩ := hC l F _ e N A (M0 ⊓ M2) he hAN hM1
  obtain ⟨v, hv, y, hyN, hyA, descentField1⟩ := hw M hM
  obtain ⟨N1, N', a1, a2, a3, a4, a5, b1, b2, b3⟩ := hMq2 _ y hyN hyA rfl
  have hn1 := normalIn_of_abelian_quotient hab a1 a2
  have hM1N' : M0 ⊓ M2 ≤ N' := le_trans inf_le_right (le_trans (hM2q _) b3)
  have hMN' : M ≤ N' := le_trans hMM hM1N'
  have hMM0 : M ≤ M0 := le_trans hMM inf_le_left
  have hta := hA l F g n x S N A N1 N' M w v y hl hS hAN hn1 a1 hp a4 a5 b1 hM hMN' hv hyN a3 descentField1
  have htb := hB l F g n x S N A N1 N' hl hn hS hAN hn1 a1 hp a4 a5 b1 b2 hta
  have hAN1 : Nle A N1 := normalIn_of_le_of_le hAN a1 a2
  have hMA : Nle M A := normalIn_of_le_of_le hM.1 hM.2.1 hAN.1
  have hMN1 : Nle M N1 := normalIn_of_le_of_le hM.1 (le_trans hM.2.1 a1) a2
  have hN'N1 : Nle N' N1 := normalIn_of_le_of_le b1.1.1 b1.1.2.1 a2
  have hMN'n : Nle M N' := normalIn_of_le_of_le hM.1 hMN' b1.1.1.1
  obtain ⟨u, hu⟩ := ((hS.2.1 A N1 hAN1).2.2.2.2.2.1 fun v' _ _ k hk hk1 => by
    obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem hAN.2).1 hp k (a2 hk1)
    exact mem_of_pow_prime_pow_mem_of_mem_K (hS.1 A) le_rfl hk ha).1 w
  obtain ⟨v', hvv', -⟩ := (hS.2.2.1 M N' N1 hMN'n hN'N1 hMN1 v u).1 ((hS.2.2.1 M A N1 hMA hAN1 hMN1 v u).2 ⟨w, hv, hu⟩)
  obtain ⟨d', hd'S, hd'1, hd'N⟩ := htb v'
  have hP' := hS.2.1 M N' hMN'n
  have hd'M : d' ∈ SubgroupNormaliser (M : Subgroup F) := hMN1.2 hd'1
  have h1 := hP'.2.2.1 d' ⟨hd'M, hd'S.1⟩ v v' hvv'
  rw [hd'S.2] at h1
  obtain ⟨u0, hu0, hu0v⟩ := hP'.2.2.2.1 _ v v' h1 hvv'
  have hd1 : u0 * d' ∈ N1 := N1.toSubgroup.mul_mem (hN'N1.1 hu0) hd'1
  have hdN' : u0 * d' ∉ N' := fun h => hd'N (by simpa using N'.toSubgroup.mul_mem (N'.toSubgroup.inv_mem hu0) h)
  have hdS : u0 * d' ∈ (S.X M).VertexStabiliser v := ⟨hMN1.2 hd1, by rw [(S.X M).vertexActionMul u0 (hMN'n.2 hu0) d' hd'M, hu0v]⟩
  generalize u0 * d' = d at hd1 hdN' hdS
  have hM0A : Nle M0 A := normalIn_of_le_of_le hM0.1 hM0.2.1 hAN.1
  have hMM0n : Nle M M0 := normalIn_of_le_of_le hM.1 hMM0 hM0.1.1
  obtain ⟨v1, hvv1, hv1⟩ := (hS.2.2.1 M M0 A hMM0n hM0A hMA v w).1 hv
  obtain ⟨u1, hu1, hu1v⟩ := (hS.2.1 M0 A hM0A).2.2.2.1 v0 v1 w hv0 hv1
  have hk1 := ((hS.1 M0).2.2.2.2.2.1 v0).2.2.2 u1 (hM0A.2 hu1) k0 hk0
  rw [hu1v] at hk1
  have hk1N : u1 * k0 * u1⁻¹ ∈ N :=
    N.toSubgroup.mul_mem (N.toSubgroup.mul_mem (hAN.1 hu1) hk0N) (N.toSubgroup.inv_mem (hAN.1 hu1))
  obtain ⟨u2, hu2, hk⟩ := ((hS.2.1 M M0 hMM0n).2.2.2.2.1 v v1 hvv1 _ ⟨hM.1.2 hk1N, hM0.1.2 hk1N⟩).1 hk1
  have hkN : u2 * (u1 * k0 * u1⁻¹) ∈ N := N.toSubgroup.mul_mem (hM0.1.1 hu2) hk1N
  have hkM : u2 * (u1 * k0 * u1⁻¹) ∉ M0 ⊓ M2 := fun h => hk0M (by
    have h5 := conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser (M0 : Subgroup F)).inv_mem (hM0A.2 hu1))
      (M0.toSubgroup.mul_mem (M0.toSubgroup.inv_mem hu2) h.1)
    simpa [mul_assoc] using h5)
  generalize u2 * (u1 * k0 * u1⁻¹) = k at hk hkN hkM
  have hkA : k ∈ A := by
    obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem hAN.2).1 hp k hkN
    exact mem_of_pow_prime_pow_mem_of_mem_K (hS.1 M) hM.2.1 hk ha
  have hdN : d ∈ N := a2 hd1
  have hk' := ((hS.1 M).2.2.2.2.2.1 v).2.2.2 d⁻¹ ((SubgroupNormaliser (M : Subgroup F)).inv_mem hdS.1) k hk
  rw [(((S.X M).VertexStabiliser v).inv_mem hdS).2, inv_inv] at hk'
  have hz : d * y * d⁻¹ * y⁻¹ ∈ A := hab d hdN y hyN
  have h6 := hcent y hyN k hkA _ hz hkM (descentField1.2 k hk hkN) (tw_comm (hM.1.2 hyN) hdS.1 (descentField1.2 k hk hkN)
    (descentField1.2 _ hk' (N.toSubgroup.mul_mem (N.toSubgroup.mul_mem (N.toSubgroup.inv_mem hdN) hkN) hdN)))
  have h7 := b1.2.2 y hyN a3 _ (a1 hz) (by
    have := N'.toSubgroup.inv_mem (hM1N' h6)
    refine (congrArg (fun t : F => t ∈ (N' : Subgroup F)) ?_).mp this
    group)
  refine hdN' (b1.2.2 y hyN a3 d hd1 ?_)
  have := N'.toSubgroup.inv_mem h7
  refine (congrArg (fun t : F => t ∈ (N' : Subgroup F)) ?_).mp this
  group

end
end AbsoluteGrothendieck.VertexKernelTriviality
