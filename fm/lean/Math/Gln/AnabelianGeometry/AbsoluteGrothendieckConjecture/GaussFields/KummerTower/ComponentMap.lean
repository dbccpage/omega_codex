import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.AverageBound

open scoped BigOperators Topology

open Filter

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC]

section setting

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) {m0 : ℕ}
  {s : Fin S.g → isometricAutFixing S.FF} (hs : isKummerDualGenerators S κ m0 s)

include h in
theorem ite_epsilon_one_mem_gaussField (k : ℕ) (i j : Fin S.g) : (if i = j then ε k else 1) ∈ S.FF := by
  split_ifs
  · exact eps_mem_FF S h k
  · exact S.FF.one_mem

include h hs in
theorem galoisMultiPowerMean_shift (k : ℕ) (j : Fin S.g) : ∀ a ∈ rootTowerLevel S r (m0 + k),
    galoisMultiPowerMean p k s ((s j).1 a) = galoisMultiPowerMean p k s a := by
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hε1 := isCompatibleRootsOfUnity_pow_eq_one h.1 k
  intro a ha
  have key : ∀ b : Fin S.g → Fin (p ^ k),
      (galoisMultiPower s b).1 ((s j).1 a) = (galoisMultiPower s (b + Pi.single j 1)).1 a := by
    intro b
    refine G_eq_on (galoisMultiPower s b * s j) (galoisMultiPower s (b + Pi.single j 1))
      ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + k))) ?_ a ha
    rintro z (hz | ⟨i, rfl⟩)
    · rw [isometricAutFixing_fix _ hz, isometricAutFixing_fix _ hz]
    · show (galoisMultiPower s b).1 ((s j).1 (r i (m0 + k))) =
        (galoisMultiPower s (b + Pi.single j 1)).1 (r i (m0 + k))
      rw [(dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs j).2 i k, map_mul, galoisMultiPower_r S h hs k,
        galoisMultiPower_r S h hs k, isometricAutFixing_fix _ (ite_epsilon_one_mem_gaussField S h k i j), ← mul_assoc]
      congr 1
      rw [Pi.add_apply, Fin.val_add, pow_mod_eq_of_pow_eq_one₄ hε1, pow_add]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, if_pos rfl, Fin.val_one', pow_mod_eq_of_pow_eq_one₄ hε1, pow_one, mul_comm]
      · rw [Pi.single_eq_of_ne hij, if_neg hij]
        simp
  unfold galoisMultiPowerMean
  congr 1
  rw [Finset.sum_congr rfl (fun b _ => key b)]
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun b => rfl)

end setting

theorem componentMapOfInputsAt_thm [CompleteSpace CC] (S : gaussFieldSetting p CC) : ComponentMapOfInputsAt S := by
  classical
  intro hI hD hE ε r κ h
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, hs⟩ := (kummerDualGeneratorsOfIndexBoundAt_thm S).2 ε r κ h (hI ε r κ h).1 (hI ε r κ h).2
  have hs' : isKummerDualGenerators S κ (Nat.log p S.F.natDegree) s := hs
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  set m0 := Nat.log p S.F.natDegree with hm0
  set D : ℕ → Set CC := fun k => rootTowerLevel S r (m0 + k) with hDdef
  set Tk : ℕ → Subfield CC := fun k =>
    (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + k)))).topologicalClosure
    with hTk
  have hDT : ∀ k, D k = (Tk k : Set CC) := fun k => rfl
  have hDmono : ∀ k k', k ≤ k' → D k ⊆ D k' := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact subset_rfl
    | succ k' _ ih => exact ih.trans (rootTowerLevel_mono₂ S hr (m0 + k'))
  have hcomp : ∀ k k', k ≤ k' → ∀ a ∈ D k, galoisMultiPowerMean p k' s a = galoisMultiPowerMean p k s a := by
    intro k k' hkk' a ha
    induction k', hkk' using Nat.le_induction with
    | base => rfl
    | succ k' hk ih => rw [galoisMultiPowerMean_succ S h hs' hD hE k' (hDmono k k' hk ha), ih]
  set Dset := ⋃ k, D k with hDset
  have hcommon : ∀ a ∈ Dset, ∀ b ∈ Dset, ∃ k, a ∈ D k ∧ b ∈ D k := by
    intro a ha b hb
    obtain ⟨k1, h1⟩ := Set.mem_iUnion.1 ha
    obtain ⟨k2, h2⟩ := Set.mem_iUnion.1 hb
    exact ⟨max k1 k2, hDmono _ _ (le_max_left _ _) h1, hDmono _ _ (le_max_right _ _) h2⟩
  obtain ⟨RD, hRD⟩ : ∃ RD : CC → CC, ∀ k, ∀ a ∈ D k, RD a = galoisMultiPowerMean p k s a := by
    refine ⟨fun a => if hh : ∃ k, a ∈ D k then galoisMultiPowerMean p (Nat.find hh) s a else 0, ?_⟩
    intro k a ha
    have hh : ∃ k, a ∈ D k := ⟨k, ha⟩
    dsimp only
    rw [dif_pos hh]
    exact (hcomp _ _ (Nat.find_min' hh ha) a (Nat.find_spec hh)).symm
  have hRDadd : ∀ a ∈ Dset, ∀ b ∈ Dset, RD (a + b) = RD a + RD b := by
    intro a ha b hb
    obtain ⟨k, h1, h2⟩ := hcommon a ha b hb
    rw [hRD k _ ((Tk k).add_mem h1 h2), hRD k a h1, hRD k b h2, galoisMultiPowerMean_add]
  have hRDsub : ∀ a ∈ Dset, ∀ b ∈ Dset, RD (a - b) = RD a - RD b := by
    intro a ha b hb
    obtain ⟨k, h1, h2⟩ := hcommon a ha b hb
    rw [hRD k _ ((Tk k).sub_mem h1 h2), hRD k a h1, hRD k b h2, sub_eq_add_neg, galoisMultiPowerMean_add,
      galoisMultiPowerMean_neg, ← sub_eq_add_neg]
  have hRDmem : ∀ a ∈ Dset, RD a ∈ Dset := by
    intro a ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
    rw [hRD k a hk]
    exact Set.mem_iUnion.2 ⟨k, galoisMultiPowerMean_maps S h hs' k a hk⟩
  have hRDbound : ∀ a ∈ Dset, ‖S.de * RD a‖ ≤ ‖a‖ := by
    intro a ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
    rw [hRD k a hk]
    exact galoisMultiPowerMean_bound S h hs' hD hE k hk
  have hde : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero S)
  have hRDlip : ∀ a ∈ Dset, ∀ b ∈ Dset, ‖RD a - RD b‖ ≤ ‖S.de‖⁻¹ * ‖a - b‖ := by
    intro a ha b hb
    obtain ⟨k, h1, h2⟩ := hcommon a ha b hb
    have hab : a - b ∈ Dset := Set.mem_iUnion.2 ⟨k, (Tk k).sub_mem h1 h2⟩
    rw [← hRDsub a ha b hb, le_inv_mul_iff₀ hde, ← norm_mul]
    exact hRDbound _ hab
  have hRDinv : ∀ j k, ∀ a ∈ D k, (s j).1 a ∈ D k ∧ RD ((s j).1 a) = RD a := by
    intro j k a ha
    have hm := maps_rootTowerLevel_of_mul_root S (s j) r (m0 + k)
      (fun i => ⟨_, ite_epsilon_one_mem_gaussField S h k i j, (dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs' j).2 i k⟩) a ha
    exact ⟨hm, by rw [hRD k _ hm, hRD k a ha, galoisMultiPowerMean_shift S h hs' k j a ha]⟩
  have hRDfix : ∀ a ∈ S.FF, a ∈ D 0 ∧ RD a = a := by
    intro a ha
    have h0 : a ∈ D 0 := subset_closure (Subfield.subset_closure (Or.inl ha))
    exact ⟨h0, by rw [hRD 0 a h0, galoisMultiPowerMean_fix 0 s ha]⟩
  have hDFF : Dset ⊆ rootsAdjoinClosure S r := by
    intro y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    refine closure_mono (SetLike.coe_mono (Subfield.closure_mono ?_)) hk
    apply Set.union_subset_union_right
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, m0 + k), rfl⟩
  set W : ℕ → Subfield CC := fun k =>
    Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + k))) with hW
  have hWmono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hW]
    dsimp only
    rw [Subfield.closure_le]
    rintro a (ha | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ha)
    · have h1 : r i (m0 + k + 1) ∈
          Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + (k + 1)))) :=
        Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      have h2 := pow_mem h1 p
      rwa [(hr i).2 (m0 + k)] at h2
  have hle : Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) ≤
      ⨆ k, W k := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨⟨i, n⟩, rfl⟩)
    · exact (le_iSup W 0) (Subfield.subset_closure (Or.inl ha))
    · apply le_iSup W n
      have h1 : r i (m0 + n) ∈ W n := Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      have h2 := pow_mem h1 (p ^ m0)
      rwa [Nat.add_comm, gaussVariableRoot_add_pow S hr i n m0] at h2
  have hFFD : rootsAdjoinClosure S r ⊆ closure Dset := by
    intro a ha
    refine closure_mono ?_ ha
    intro y hy
    have hy' := hle hy
    rw [← SetLike.mem_coe, Subfield.coe_iSup_of_directed hWmono.directed_le,
      Set.mem_iUnion] at hy'
    obtain ⟨k, hk⟩ := hy'
    exact Set.mem_iUnion.2 ⟨k, subset_closure hk⟩
  have hcauchy : ∀ a ∈ closure Dset, ∃ x, Tendsto RD (𝓝[Dset] a) (𝓝 x) := by
    intro a ha
    have := mem_closure_iff_nhdsWithin_neBot.1 ha
    apply cauchy_map_iff_exists_tendsto.1
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map this _, ?_⟩
    intro e he
    have hδ : 0 < e * ‖S.de‖ / 2 := by positivity
    refine ⟨RD '' (Dset ∩ Metric.ball a (e * ‖S.de‖ / 2)), ?_, ?_⟩
    · exact Filter.mem_map.2 (Filter.mem_of_superset
        (inter_mem_nhdsWithin Dset (Metric.ball_mem_nhds a hδ)) (fun y hy => ⟨y, hy, rfl⟩))
    · rintro _ ⟨y, ⟨hyD, hyb⟩, rfl⟩ _ ⟨z, ⟨hzD, hzb⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hyb hzb
      rw [dist_eq_norm]
      calc ‖RD y - RD z‖ ≤ ‖S.de‖⁻¹ * ‖y - z‖ := hRDlip y hyD z hzD
        _ < ‖S.de‖⁻¹ * (2 * (e * ‖S.de‖ / 2)) := by
          gcongr
          calc ‖y - z‖ ≤ ‖y - a‖ + ‖a - z‖ := norm_sub_le_norm_sub_add_norm_sub y a z
            _ < e * ‖S.de‖ / 2 + e * ‖S.de‖ / 2 := by
              rw [norm_sub_rev a z]
              exact add_lt_add hyb hzb
            _ = 2 * (e * ‖S.de‖ / 2) := by ring
        _ = e := by field_simp
  obtain ⟨R, hRT⟩ : ∃ R : CC → CC, ∀ a ∈ closure Dset, Tendsto RD (𝓝[Dset] a) (𝓝 (R a)) :=
    ⟨fun a => limUnder (𝓝[Dset] a) RD, fun a ha => tendsto_nhds_limUnder (hcauchy a ha)⟩
  have hRon : ∀ a ∈ Dset, R a = RD a := by
    intro a ha
    have h2 : Tendsto RD (𝓝[Dset] a) (𝓝 (RD a)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro e he
      refine ⟨e * ‖S.de‖, by positivity, fun y hy hya => ?_⟩
      rw [dist_eq_norm] at hya ⊢
      calc ‖RD y - RD a‖ ≤ ‖S.de‖⁻¹ * ‖y - a‖ := hRDlip y hy a ha
        _ < ‖S.de‖⁻¹ * (e * ‖S.de‖) := by gcongr
        _ = e := by field_simp
    have := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure ha)
    exact tendsto_nhds_unique (hRT a (subset_closure ha)) h2
  refine ⟨s, R, hs, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro a ha
    have ha' := hFFD ha
    have := mem_closure_iff_nhdsWithin_neBot.1 ha'
    exact isClosed_closure.mem_of_tendsto (hRT a ha')
      (eventually_nhdsWithin_of_forall fun y hy => hDFF (hRDmem y hy))
  ·
    intro a ha b hb
    have ha' := hFFD ha
    have hb' := hFFD hb
    have hab' : a + b ∈ closure Dset := hFFD
      ((Subfield.closure ((S.FF : Set CC) ∪
        Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))).topologicalClosure.add_mem ha hb)
    have := mem_closure_iff_nhdsWithin_neBot.1 ha'
    have := mem_closure_iff_nhdsWithin_neBot.1 hb'
    have hl : Dset ×ˢ Dset ∈ (𝓝[Dset] a ×ˢ 𝓝[Dset] b) :=
      prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
    have hsum : Tendsto (fun q : CC × CC => q.1 + q.2) (𝓝[Dset] a ×ˢ 𝓝[Dset] b)
        (𝓝[Dset] (a + b)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_fst.mono_right nhdsWithin_le_nhds).add
        (tendsto_snd.mono_right nhdsWithin_le_nhds), ?_⟩
      filter_upwards [hl] with q hq
      obtain ⟨k, h1, h2⟩ := hcommon q.1 hq.1 q.2 hq.2
      exact Set.mem_iUnion.2 ⟨k, (Tk k).add_mem h1 h2⟩
    have hA := (hRT (a + b) hab').comp hsum
    have hB := ((hRT a ha').comp tendsto_fst).add ((hRT b hb').comp tendsto_snd)
    refine tendsto_nhds_unique (hA.congr' ?_) hB
    filter_upwards [hl] with q hq
    exact hRDadd q.1 hq.1 q.2 hq.2
  ·
    intro j a ha
    have ha' := hFFD ha
    have := mem_closure_iff_nhdsWithin_neBot.1 ha'
    have hmap : Tendsto (s j).1 (𝓝[Dset] a) (𝓝[Dset] ((s j).1 a)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((continuous_isometricAutFixing (s j)).tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨k, (hRDinv j k y hk).1⟩
    have hsa : (s j).1 a ∈ closure Dset := by
      have hc := image_closure_subset_closure_image (continuous_isometricAutFixing (s j))
        (Set.mem_image_of_mem (s j).1 ha')
      refine closure_mono ?_ hc
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨k, (hRDinv j k y hk).1⟩
    have hA := (hRT _ hsa).comp hmap
    refine tendsto_nhds_unique (hA.congr' ?_) (hRT a ha')
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    exact (hRDinv j k y hk).2
  ·
    intro a ha
    rw [hRon a (Set.mem_iUnion.2 ⟨0, (hRDfix a ha).1⟩)]
    exact (hRDfix a ha).2
  ·
    intro a ha
    have ha' := hFFD ha
    have := mem_closure_iff_nhdsWithin_neBot.1 ha'
    have h1 : Tendsto (fun y => ‖S.de * RD y‖) (𝓝[Dset] a) (𝓝 ‖S.de * R a‖) :=
      ((hRT a ha').const_mul S.de).norm
    have h2 : Tendsto (fun y : CC => ‖y‖) (𝓝[Dset] a) (𝓝 ‖a‖) :=
      (continuous_norm.tendsto a).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall hRDbound)

theorem componentMapOfInputs_thm : ComponentMapOfInputs.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact componentMapOfInputsAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
