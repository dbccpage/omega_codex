import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.NormalisersIntersections

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem mk_mem_zpowers_mk_of_mem_cyc (N : Subgroup F) (hNo : IsOpen (N : Set F)) [N.Normal] {e y : F}
    (hy : y ∈ Cyc e) :
    (QuotientGroup.mk y : F ⧸ N) ∈ Subgroup.zpowers (QuotientGroup.mk e : F ⧸ N) := by
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_zpow_mk_eq_of_mem_closure N e (cyc_le_closure_singleton_union N hNo e hy)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, hk⟩

theorem eq_one_of_mem_cyc_one₂ {c : F} (hc : c ∈ Cyc (1 : F)) : c = 1 := by
  have h : Cyc (1 : F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp)
    (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  simpa using h hc

theorem exists_mem_cyc_maxCyc (hP : ProP p F) {c : F} (hc : c ≠ 1) : ∃ c' : F, c ∈ Cyc c' ∧ MaxCyc c' := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hNo, hNn, hcN⟩ := exists_open_normal_not_mem_of_ne_one hc
  have := hNn
  obtain ⟨hFin, hpQ⟩ := finite_and_isPGroup_quotient p hP N hNo hNn
  let f : F → ℕ := fun e => orderOf (QuotientGroup.mk e : F ⧸ N)
  let S : Set F := {e | c ∈ Cyc e}
  have hfin : (f '' S).Finite := (Set.finite_Iic (Nat.card (F ⧸ N))).subset (by
    rintro _ ⟨e, -, rfl⟩
    exact orderOf_le_card)
  obtain ⟨_, ⟨c', hc'S, rfl⟩, hm⟩ := Set.exists_max_image (f '' S) id hfin
    ⟨_, c, mem_cyc_self₃ c, rfl⟩
  have hmax : ∀ e ∈ S, f c' ≤ f e → f c' = f e := fun e he h =>
    le_antisymm h (hm _ ⟨e, he, rfl⟩)
  have hc1 : (QuotientGroup.mk c : F ⧸ N) ≠ 1 := fun h => hcN ((QuotientGroup.eq_one_iff c).1 h)
  refine ⟨c', hc'S, ?_, ?_⟩
  · intro h
    have h2 : c ∈ Cyc (1 : F) := by
      have := hc'S
      simp only [S, Set.mem_setOf_eq] at this
      rwa [h] at this
    exact hc (eq_one_of_mem_cyc_one₂ h2)
  · intro e he
    have hc'e : c' ∈ Cyc e := cyc_le_cyc_iff_mem₂.1 he
    have hcc' : c ∈ Cyc c' := hc'S
    have hce : c ∈ Cyc e := he hcc'
    have hz := mk_mem_zpowers_mk_of_mem_cyc N hNo hc'e
    have hdvd : f c' ∣ f e := orderOf_dvd_of_mem_zpowers hz
    have hfe : f c' = f e := hmax e hce (Nat.le_of_dvd (orderOf_pos _) hdvd)
    have he1 : (QuotientGroup.mk e : F ⧸ N) ≠ 1 := by
      intro h1
      have h2 := mk_mem_zpowers_mk_of_mem_cyc N hNo hce
      rw [h1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h2
      exact hc1 h2
    obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.1 hpQ) (QuotientGroup.mk e : F ⧸ N)
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply he1
      rw [← orderOf_eq_one_iff]
      simpa using hr
    apply cyc_le_cyc_iff_mem₂.2
    by_contra hne
    obtain ⟨N', hN'o, hN'n, heN'⟩ := exists_open_normal_not_mem_closure hne
    have := hN'n
    have hMo : IsOpen ((N ⊓ N' : Subgroup F) : Set F) := hNo.inter hN'o
    obtain ⟨hFinM, hpM⟩ := finite_and_isPGroup_quotient p hP (N ⊓ N') hMo inferInstance
    have hzM := mk_mem_zpowers_mk_of_mem_cyc (N ⊓ N') hMo hc'e
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 hzM)
    by_cases hpn : p ∣ n
    · obtain ⟨j, rfl⟩ := hpn
      have h1 : (e ^ (p * j))⁻¹ * c' ∈ N ⊓ N' := QuotientGroup.eq.1 (by simpa using hn)
      have h3 : (QuotientGroup.mk (e ^ (p * j)) : F ⧸ N) = QuotientGroup.mk c' :=
        QuotientGroup.eq.2 h1.1
      have hq : (QuotientGroup.mk c' : F ⧸ N) ∈
          Subgroup.zpowers ((QuotientGroup.mk e : F ⧸ N) ^ p) := by
        refine Subgroup.mem_zpowers_iff.2 ⟨(j : ℤ), ?_⟩
        rw [← h3, QuotientGroup.mk_pow, pow_mul, zpow_natCast]
      have hd2 := orderOf_dvd_of_mem_zpowers hq
      rw [orderOf_pow' _ hp.ne_zero, hr, Nat.gcd_eq_right (dvd_pow_self p hr0)] at hd2
      have hfc : f c' = p ^ r := hfe.trans hr
      have hpos : 0 < p ^ r := pow_pos hp.pos r
      have hq0 : 0 < p ^ r / p := Nat.div_pos (Nat.le_of_dvd hpos (dvd_pow_self p hr0)) hp.pos
      have hle : f c' ≤ p ^ r / p := Nat.le_of_dvd hq0 hd2
      have hlt : p ^ r / p < p ^ r := Nat.div_lt_self hpos hp.one_lt
      omega
    · have hn0 : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero p)
      obtain ⟨s, hs⟩ := (IsPGroup.iff_orderOf.1 hpM) (QuotientGroup.mk e : F ⧸ (N ⊓ N'))
      have hcop : Nat.gcd (p ^ s) n = 1 :=
        Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
      have hord : orderOf ((QuotientGroup.mk e : F ⧸ (N ⊓ N')) ^ n) =
          orderOf (QuotientGroup.mk e : F ⧸ (N ⊓ N')) := by
        rw [orderOf_pow' _ hn0, hs, hcop, Nat.div_one]
      have hzeq : Subgroup.zpowers ((QuotientGroup.mk e : F ⧸ (N ⊓ N')) ^ n) =
          Subgroup.zpowers (QuotientGroup.mk e : F ⧸ (N ⊓ N')) := by
        apply Subgroup.eq_of_le_of_card_ge
        · rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) n
        · rw [Nat.card_zpowers, Nat.card_zpowers, hord]
      have hmem : (QuotientGroup.mk e : F ⧸ (N ⊓ N')) ∈
          Subgroup.zpowers (QuotientGroup.mk c' : F ⧸ (N ⊓ N')) := by
        rw [← hn, hzeq]; exact Subgroup.mem_zpowers _
      have := mem_closure_of_mk_mem_zpowers (N ⊓ N') (x := c') (y := e) hmem
      exact heN' (Subgroup.closure_mono (Set.union_subset_union_right _ (fun n hn => hn.2)) this)

end

theorem existsMaximalProcyclic_holds : existsMaximalProcyclic p := by
  intro F _ _ _ _ _ _ g a b hP hS c hc
  exact exists_mem_cyc_maxCyc p hP hc

theorem procyclicSubgroupProperties_holds : procyclicSubgroupProperties p :=
  ⟨surfaceGroupTorsionFree_holds p, commutingMemProcyclic_holds p, existsMaximalProcyclic_holds p, maximalProcyclicSelfNormalizing_holds p, maximalProcyclicConjOfMeet_holds p, maximalProcyclicMalnormal_holds p,
    nonConjProcyclicMeetTrivial_holds p⟩

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
