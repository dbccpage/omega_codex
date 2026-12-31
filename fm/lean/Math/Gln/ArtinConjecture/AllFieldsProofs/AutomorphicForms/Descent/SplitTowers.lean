import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.ShiftedBaseChangeInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Desc26G
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

theorem mulW_map_mul (X W : Multiset ℂ) (c : ℂ) : (multisetPairwiseMul X W).map (· * c) = multisetPairwiseMul (X.map (· * c)) W := by
  rw [multisetPairwiseMul, multisetPairwiseMul, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun a _ => by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => by simp only [Function.comp_apply]; ring

theorem le_induced_sum_and_shift_eq {L0 L1 F : Fld} [NumberField L0] [NumberField L1] [NumberField F] {e1 : ℕ} (he1 : e1.Prime)
    (hc1 : CycExt e1 L0 L1) (h0 : L0 ≤ F) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) {x x' : ℝ} {N M : Multiset (Cl F)}
    (hN : HasShiftedInducedParameters ι r x L1 e1 F N) {B : Finset ℕ} (hM : ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → MtS ι r x' F M Q) :
    M ≤ N ∧ (M = 0 ∨ x' = x) := by
  obtain ⟨B1, hB1⟩ := hN
  have key : ∃ Y : Multiset (Cl F), M ≤ Y ∧ ∃ B2 : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B2 Q →
      ∀ g, IsFrob F Q g → P Y (pl F Q hQ) = multisetPairwiseMul (RtS ι r x' F Q g) (CyclicCharacterFrobeniusParams L1 e1 g) := by
    by_cases hn : Gal F ≤ Gal L1
    · refine ⟨(Multiset.range e1).bind fun _ => M, le_bind_range he1.pos fun _ => M, B, fun Q hQ o g hg => ?_⟩
      rw [P_bind, ((hM Q hQ o).2 hQ).2 g hg, CyclicCharacterFrobeniusParams, if_pos (hn hg.1), multisetPairwiseMul_replicate_one]
      simp [Multiset.bind, Multiset.join, Multiset.map_const', Multiset.sum_replicate]
    · haveI := nf_sup L1 F
      have hc' := sup_step he1 hc1 h0 hn
      obtain ⟨B', hB'⟩ := exists_finset_unramified_off F (L1 ⊔ F)
      have h := le_bind_range he1.pos fun k => M.map (tw he1 hc' k)
      rw [show tw he1 hc' 0 = id from funext (tw_per he1 hc' (dvd_zero e1)), Multiset.map_id] at h
      refine ⟨tws he1 hc' M, h, B ∪ B', fun Q hQ o g hg => ?_⟩
      rw [P_tws_eq_mulW he1 hc' M hQ (hB' Q hQ (off_r o)) hg ((hM Q hQ (off_l o)).2 hQ).1, ((hM Q hQ (off_l o)).2 hQ).2 g hg]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [gal_sup]
      exact ⟨fun y => y.1, fun y => ⟨y, hg.1⟩⟩
  obtain ⟨Y, hMY, B2, hY⟩ := key
  obtain ⟨e, hx⟩ := strong_multiplicity_one_shift hs N Y x x' (off_ev (B1 ∪ B2) fun Q hQ o => by
    haveI := hQ
    obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
    rw [(hB1 Q hQ (off_l o)).2 g hg, hY Q hQ (off_r o) g hg, mulW_map_mul, mulW_map_mul, scaledRoots_map_unscale, scaledRoots_map_unscale])
  refine ⟨e ▸ hMY, ?_⟩
  rcases hx with h | h
  · exact Or.inl (Multiset.le_zero.1 (h ▸ e ▸ hMY))
  · exact Or.inr h.symm

theorem shiftedMatch_descends_split_tower {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e1 : ℕ} (he1 : e1.Prime) (hc1 : CycExt e1 L0 L1)
    (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hL0 : IsTotallyComplexField L0)
    (hr : DworkFamily.St.IsRep L0 r) {x : ℝ} {S0 T T'' : Finset ℕ}
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt L0 Q r)
    (hT : ∀ l ∈ T, l.Prime) (hTS : Disjoint T S0) (hS : S0 ⊆ T'')
    (hL1 : ∀ Q : Ideal Zb, Q.IsMaximal → Off T'' Q → Ine Q ⊓ Gal L0 ≤ Gal L1) :
    ∀ (k : ℕ) (u : ℕ → Fld) (F : Fld) [NumberField F], L0 ≤ F → ArtinGalois.BEnd.CycTower T T'' F k u →
      ∀ N : Multiset (Cl F), HasShiftedInducedParameters ι r x L1 e1 F N → ShiftedSumMatches ι r (u k) T →
        ∃ J ≤ N, ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → MtS ι r x F J Q
  | 0, u, F, _, h0, ht, N, hN, hM => by
    obtain ⟨hu0, -⟩ := ht
    rw [hu0] at hM
    obtain ⟨hNF, x', M, B, h1, h2⟩ := hM
    obtain ⟨hle, hx⟩ := le_induced_sum_and_shift_eq he1 hc1 h0 hs hN h2
    exact ⟨M, hle, fun Q hQ hl => shiftedMatch_of_eq_zero_or_shift_eq (h1 Q hQ hl) hx⟩
  | k + 1, u, F, _, h0, ht, N, hN, hM => by
    obtain ⟨e, he, hc, hsp, l, hlT, hl, P0, hP0, τ, hτ, y0, hy0, hmov⟩ := ht.2 0 (Nat.succ_pos k)
    rw [ht.1] at hc hsp hτ
    haveI : NumberField (u 1) := { to_finiteDimensional := hc.2.1 }
    have hF : IsTotallyComplexField F := totallyComplex_mono h0 hL0
    have huF : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q r :=
      fun Q hQ o g hg => hu Q hQ o g ⟨hg.1, Gal_anti h0 hg.2⟩
    have hrF := rep_mono h0 hr
    have oT : Off T'' P0 := over_off hP0.1 hl hP0.2 hlT
    obtain ⟨J', hJ', hJ'm⟩ := shiftedMatch_descends_split_tower he1 hc1 hbc hai hs hL0 hr hu hT hTS hS hL1 k (fun i => u (i + 1)) (u 1)
      (h0.trans hc.1) ⟨rfl, fun i hi => ht.2 (i + 1) (Nat.succ_lt_succ hi)⟩ _
      (hasShiftedInducedParameters_baseChange he1 hc1 h0 hbc hF he hc hrF huF hN) hM
    obtain ⟨B, hB⟩ := parameters_mem_shiftedRoots_of_induced hN
    obtain ⟨J, hJ, hJm⟩ := shiftedMatch_descent_split hbc hai hs hF he hc hrF x hτ.2 (fun m => hmov (mem_Gal.1 m y0 hy0))
      (hL1 P0 hP0.1 oT ⟨hτ.1, Gal_anti h0 hτ.2⟩)
      (huF P0 hP0.1 (fun q hq => oT q (hS hq)) τ hτ) hB hJ'
    refine ⟨J, hJ, fun Q hQ ⟨q, hq, hqQ⟩ => ?_⟩
    have hD : Dec Q ⊓ Gal F ≤ Gal (u 1) := fun g hg => mem_Gal.2 (hsp q hq Q ⟨hQ, hqQ⟩ g hg)
    refine hJm Q hQ (huF Q hQ (over_off hQ (hT q hq) hqQ (Finset.disjoint_left.1 hTS hq))) hD
      (fun g hg => hD ⟨inertia_le_decomposition₂ hg.1, hg.2⟩) fun h _ => ?_
    refine hJ'm _ (LocalLiftingRing.smul_max h hQ) ⟨q, hq, ?_⟩
    have := Ideal.smul_mem_pointwise_smul h _ _ hqQ
    rwa [show h • (q : Zb) = q from map_natCast (MulSemiringAction.toRingHom G Zb h) q] at this

def HasTowersToMatchingSums (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (D : Finset ℕ) (K : Fld) : Prop :=
  ∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T D →
    ∃ m u, ArtinGalois.BEnd.CycTower T T' K m u ∧ ShiftedSumMatches ι r (u m) T

theorem keyS {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e : ℕ} (he : e.Prime) (hc : CycExt e L0 L1)
    (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hL0 : IsTotallyComplexField L0)
    (hr : DworkFamily.St.IsRep L0 r) {S0 D : Finset ℕ} (hD : S0 ⊆ D)
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt L0 Q r)
    {x : ℝ} (H : HasTowersToMatchingSums ι r D L0) {M : Multiset (Cl L1)} {B : Finset ℕ}
    (hM : ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → MtS ι r x L1 M Q) :
    ∃ J : Multiset (Cl L0), ∀ Q : Ideal Zb, Q.IsMaximal → Off D Q → MtS ι r x L0 J Q := by
  let N := ai hai hL0 he hc M
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off L0 L1
  have hN : HasShiftedInducedParameters ι r x L1 e L0 N := ⟨B ∪ (B' ∪ S0), fun Q hQ o => by
    have u := hB' Q hQ (off_l (off_r o))
    obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob L0 Q
    letI := ArtinGalois.alg hc.1
    obtain ⟨hgd, hP⟩ := induction_parameters_of_powers hai hL0 he hc M hQ u hg (RtS ι r x L0 Q g) fun w hw => by
      obtain ⟨h', hh', hQ', rfl, hfr, hR⟩ := shiftedRoots_over_cyclicExtension he hc hr x hQ u hg w hw
      exact ⟨((hM _ hQ' (off_conj (off_l o))).2 hQ').1, (((hM _ hQ' (off_conj (off_l o))).2 hQ').2 _ hfr).trans hR⟩
    refine ⟨hgd, fun g' hg' => hP.trans ?_⟩
    haveI := hQ
    rw [shiftedRoots_frobenius_eq hr (hu Q hQ (off_r (off_r o))) hg hg' x]
    congr 1
    have hi : g⁻¹ * g' ∈ Gal L1 :=
      u ⟨ClassFieldsTheory.A.frob_eq hg hg', (Gal L0).mul_mem ((Gal L0).inv_mem hg.1) hg'.1⟩
    refine if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl
    · simpa using (Gal L1).mul_mem x hi
    · simpa using (Gal L1).mul_mem x ((Gal L1).inv_mem hi)⟩
  by_contra hn
  push Not at hn
  have hbad : ∀ J : Multiset (Cl L0), ∃ l : ℕ, l.Prime ∧ l ∉ D ∧
      ∃ Q : Ideal Zb, Q.IsMaximal ∧ (l : Zb) ∈ Q ∧ ¬ MtS ι r x L0 J Q := fun J => by
    obtain ⟨Q, hQ, o, hm⟩ := hn J
    obtain ⟨l, hl, hlQ⟩ := prime_in L0 hQ
    exact ⟨l, hl, fun h => o l h hl hlQ, Q, hQ, hlQ, hm⟩
  choose l hl hlD Q hQ hlQ hm using hbad
  let T : Finset ℕ := N.powerset.toFinset.image l
  have hT : ∀ q ∈ T, q.Prime := fun q hq => by
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hq
    exact hl J
  have hTD : Disjoint T D := Finset.disjoint_left.2 fun q hq => by
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hq
    exact hlD J
  obtain ⟨m, u, ht, hm'⟩ := H T (S0 ∪ B') hT hTD
  obtain ⟨J, hJ, hJm⟩ := shiftedMatch_descends_split_tower he hc hbc hai hs hL0 hr hu hT (hTD.mono_right hD) Finset.subset_union_left
    (fun P hP o => hB' P hP (off_r o)) m u L0 le_rfl ht N hN hm'
  exact hm J (hJm (Q J) (hQ J)
    ⟨l J, Finset.mem_image.2 ⟨J, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hJ), rfl⟩, hlQ J⟩)

theorem tower_mono {T T' : Finset ℕ} {K : Fld} {m : ℕ} {t : ℕ → Fld} (ht : ArtinGalois.BEnd.CycTower T T' K m t) :
    ∀ i, i ≤ m → K ≤ t i
  | 0, _ => ht.1 ▸ le_rfl
  | i + 1, hi => by
    obtain ⟨e, -, hc, -⟩ := ht.2 i hi
    exact (tower_mono ht i (Nat.le_of_succ_le hi)).trans hc.1

theorem tower_le {T T' : Finset ℕ} {K : Fld} {m : ℕ} {t : ℕ → Fld} (ht : ArtinGalois.BEnd.CycTower T T' K m t)
    {i : ℕ} : ∀ j, i ≤ j → j ≤ m → t i ≤ t j
  | 0, hi, _ => by rw [Nat.le_zero.1 hi]
  | j + 1, hi, hj => by
    rcases eq_or_lt_of_le hi with rfl | h
    · exact le_rfl
    · obtain ⟨e, -, hc, -⟩ := ht.2 j hj
      exact (tower_le ht j (Nat.lt_succ_iff.1 h) (Nat.le_of_succ_le hj)).trans hc.1

theorem tower_nf {T T' : Finset ℕ} {K : Fld} [NumberField K] {m : ℕ} {t : ℕ → Fld}
    (ht : ArtinGalois.BEnd.CycTower T T' K m t) : ∀ i, i ≤ m → NumberField (t i)
  | 0, _ => by rw [ht.1]; infer_instance
  | i + 1, hi => by
    obtain ⟨e, -, hc, -⟩ := ht.2 i hi
    exact { to_finiteDimensional := hc.2.1 }

theorem shiftedSumMatches_sup {F E G' : Fld} [NumberField F] [NumberField E] {e : ℕ} (hbc : ArtinGalois.BEnd.InCycBC) (he : e.Prime)
    (hc : CycExt e F E) (hFG : F ≤ G') (hG : IsTotallyComplexField G') (hr : DworkFamily.St.IsRep G' r) {T : Finset ℕ}
    (hT : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → Ine Q ⊓ Gal G' ≤ Gal E)
    (h : ShiftedSumMatches ι r G' T) : ShiftedSumMatches ι r (E ⊔ G') T := by
  by_cases hn : Gal G' ≤ Gal E
  · rwa [sup_eq_right.2 (le_of_gal hn)]
  · haveI := h.1
    haveI := nf_sup E G'
    refine shiftedSumMatches_baseChange hbc hG he (sup_step he hc hFG hn) hr (fun Q hQ hl g hg => ?_) h
    rw [gal_sup]
    exact ⟨hT Q hQ hl hg, hg.2⟩

theorem hasTowersToMatchingSums_tower {T0 T1 : Finset ℕ} {K : Fld} [NumberField K] {m0 : ℕ} {t : ℕ → Fld}
    (ht : ArtinGalois.BEnd.CycTower T0 T1 K m0 t) (hbc : ArtinGalois.BEnd.InCycBC) (hK : IsTotallyComplexField K) (hr : DworkFamily.St.IsRep K r)
    {S0 : Finset ℕ} (H : HasTowersToMatchingSums ι r S0 K) {i : ℕ} (hi : i ≤ m0) {BL : Finset ℕ}
    (hBL : ∀ Q : Ideal Zb, Q.IsMaximal → Off BL Q → Ine Q ⊓ Gal K ≤ Gal (t i)) : HasTowersToMatchingSums ι r (S0 ∪ BL) (t i) := by
  intro T T' hT hd
  haveI := tower_nf ht i hi
  obtain ⟨m, u, hu, hm⟩ := H T (T' ∪ BL) hT (hd.mono_right Finset.subset_union_left)
  have hKi := tower_mono ht i hi
  refine ⟨m, fun j => u j ⊔ t i, ⟨by show u 0 ⊔ t i = t i; rw [hu.1]; exact sup_eq_right.2 hKi, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨e, he, hc, hsp, l, hl', hl, P0, hP0, g, hg, x, hx, hgx⟩ := hu.2 j hj
    haveI := tower_nf hu j hj.le
    haveI : NumberField (u (j + 1)) := { to_finiteDimensional := hc.2.1 }
    haveI := nf_sup (u j) (t i)
    have hKj := tower_mono hu j hj.le
    have hgL : g ∈ Gal (t i) := hBL P0 hP0.1 (over_off hP0.1 hl hP0.2 fun h => hl' (Finset.mem_union_right _ h))
      ⟨hg.1, Gal_anti hKj hg.2⟩
    have hgF : g ∈ Gal (u j ⊔ t i) := by rw [gal_sup]; exact ⟨hg.2, hgL⟩
    have hstep : u (j + 1) ⊔ t i = u (j + 1) ⊔ (u j ⊔ t i) := by rw [← sup_assoc, sup_eq_left.2 hc.1]
    refine ⟨e, he, ?_, fun q hq P hP g' hg' y hy => ?_, l, fun h => hl' (Finset.mem_union_left _ h), hl, P0, hP0,
      g, ⟨hg.1, hgF⟩, x, (le_sup_left : u (j + 1) ≤ u (j + 1) ⊔ t i) hx, hgx⟩
    · show CycExt e (u j ⊔ t i) (u (j + 1) ⊔ t i)
      rw [hstep]
      exact sup_step he hc le_sup_left fun h => hgx (mem_Gal.1 (h hgF) x hx)
    · have h1 : g' ∈ Gal (u j) ⊓ Gal (t i) := by rw [← gal_sup]; exact hg'.2
      have h2 : g' ∈ Gal (u (j + 1) ⊔ t i) := by
        rw [gal_sup]
        exact ⟨mem_Gal.2 (hsp q hq P hP g' ⟨hg'.1, h1.1⟩), h1.2⟩
      exact mem_Gal.1 h2 y hy
  · show ShiftedSumMatches ι r (u m ⊔ t i) T
    haveI := tower_nf hu m le_rfl
    have hKm := tower_mono hu m le_rfl
    have main : ∀ j, j ≤ i → ShiftedSumMatches ι r (u m ⊔ t j) T := fun j => by
      induction j with
      | zero => intro _; rwa [ht.1, sup_eq_left.2 hKm]
      | succ j ih =>
        intro hj
        obtain ⟨e, he, hc, -⟩ := ht.2 j (lt_of_lt_of_le hj hi)
        haveI := tower_nf ht j ((Nat.le_of_succ_le hj).trans hi)
        haveI : NumberField (t (j + 1)) := { to_finiteDimensional := hc.2.1 }
        have h := shiftedSumMatches_sup (G' := u m ⊔ t j) hbc he hc le_sup_right (totallyComplex_mono (hKm.trans le_sup_left) hK)
          (rep_mono (hKm.trans le_sup_left) hr) (fun Q hQ ⟨q, hq, hqQ⟩ g hg =>
            Gal_anti (tower_le ht i hj hi) (hBL Q hQ (over_off hQ (hT q hq) hqQ
              fun h => Finset.disjoint_left.1 hd hq (Finset.mem_union_right _ h))
              ⟨hg.1, Gal_anti (hKm.trans le_sup_left) hg.2⟩)) (ih (Nat.le_of_succ_le hj))
        rwa [show t (j + 1) ⊔ (u m ⊔ t j) = u m ⊔ t (j + 1) by
          rw [sup_left_comm, sup_eq_left.2 hc.1]] at h
    exact main i le_rfl
