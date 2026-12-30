import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Composita
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

theorem le_bind_range {α : Type} {e : ℕ} (he : 0 < e) (f : ℕ → Multiset α) : f 0 ≤ (Multiset.range e).bind f := by
  rw [← Multiset.cons_erase (Multiset.mem_range.2 he), Multiset.cons_bind]
  exact Multiset.le_add_right _ _

theorem top {L0 L1 F : Fld} [NumberField L0] [NumberField L1] [NumberField F] {e1 : ℕ} (he1 : e1.Prime)
    (hc1 : CycExt e1 L0 L1) (h0 : L0 ≤ F) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) {N M : Multiset (Cl F)}
    (hN : Inv ι r L1 e1 F N) {B : Finset ℕ} (hM : ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → FormalSumMatchesAt ι r F M Q) :
    M ≤ N := by
  obtain ⟨B1, hB1⟩ := hN
  by_cases hn : Gal F ≤ Gal L1
  · have : N = (Multiset.range e1).bind fun _ => M := eq_of_P_eq_off_finite_set hs (B1 ∪ B) fun Q hQ o => by
      obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
      rw [(hB1 Q hQ (off_l o)).2 g hg, P_bind, ((hM Q hQ (off_r o)).2 hQ).2 g hg, CyclicCharacterFrobeniusParams, if_pos (hn hg.1),
        multisetPairwiseMul_replicate_one]
      simp [Multiset.bind, Multiset.join, Multiset.map_const', Multiset.sum_replicate]
    rw [this]
    exact le_bind_range he1.pos fun _ => M
  · haveI := nf_sup L1 F
    have hc' := sup_step he1 hc1 h0 hn
    obtain ⟨B', hB'⟩ := exists_finset_unramified_off F (L1 ⊔ F)
    have : N = tws he1 hc' M := eq_of_P_eq_off_finite_set hs (B1 ∪ (B ∪ B')) fun Q hQ o => by
      obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
      rw [P_tws_eq_mulW he1 hc' M hQ (hB' Q hQ (off_r (off_r o))) hg ((hM Q hQ (off_l (off_r o))).2 hQ).1,
        (hB1 Q hQ (off_l o)).2 g hg, ((hM Q hQ (off_l (off_r o))).2 hQ).2 g hg]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [gal_sup]
      exact ⟨fun x => ⟨x, hg.1⟩, fun x => x.1⟩
    have h := le_bind_range he1.pos fun k => M.map (tw he1 hc' k)
    rw [show tw he1 hc' 0 = id from funext (tw_per he1 hc' (dvd_zero e1)), Multiset.map_id] at h
    rw [this]
    exact h

theorem inertia_le_decomposition₂ {Q : Ideal Zb} : Ine Q ≤ Dec Q := Ideal.inertia_le_stabilizer Q

theorem down {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e1 : ℕ} (he1 : e1.Prime) (hc1 : CycExt e1 L0 L1)
    (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hL0 : IsTotallyComplexField L0)
    (hr : DworkFamily.St.IsRep L0 r) {S0 T T'' : Finset ℕ}
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt L0 Q r)
    (hT : ∀ l ∈ T, l.Prime) (hTS : Disjoint T S0) (hS : S0 ⊆ T'')
    (hL1 : ∀ Q : Ideal Zb, Q.IsMaximal → Off T'' Q → Ine Q ⊓ Gal L0 ≤ Gal L1) :
    ∀ (k : ℕ) (u : ℕ → Fld) (F : Fld) [NumberField F], L0 ≤ F → ArtinGalois.BEnd.CycTower T T'' F k u →
      ∀ N : Multiset (Cl F), Inv ι r L1 e1 F N → Mch ι r (u k) T →
        ∃ J ≤ N, ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → FormalSumMatchesAt ι r F J Q
  | 0, u, F, _, h0, ht, N, hN, hM => by
    obtain ⟨hu0, -⟩ := ht
    rw [hu0] at hM
    obtain ⟨hNF, M, B, h1, h2⟩ := hM
    exact ⟨M, top he1 hc1 h0 hs hN h2, h1⟩
  | k + 1, u, F, _, h0, ht, N, hN, hM => by
    obtain ⟨e, he, hc, hsp, l, hlT, hl, P0, hP0, τ, hτ, x, hx, hmov⟩ := ht.2 0 (Nat.succ_pos k)
    rw [ht.1] at hc hsp hτ
    haveI : NumberField (u 1) := { to_finiteDimensional := hc.2.1 }
    have hF : IsTotallyComplexField F := totallyComplex_mono h0 hL0
    have huF : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q r :=
      fun Q hQ o g hg => hu Q hQ o g ⟨hg.1, Gal_anti h0 hg.2⟩
    have hrF := rep_mono h0 hr
    have oT : Off T'' P0 := over_off hP0.1 hl hP0.2 hlT
    obtain ⟨J', hJ', hJ'm⟩ := down he1 hc1 hbc hai hs hL0 hr hu hT hTS hS hL1 k (fun i => u (i + 1)) (u 1)
      (h0.trans hc.1) ⟨rfl, fun i hi => ht.2 (i + 1) (Nat.succ_lt_succ hi)⟩ _
      (invariant_baseChange₂ he1 hc1 h0 hbc hF he hc hrF huF hN) hM
    obtain ⟨B, hB⟩ := eventually_param_mem_frobeniusParameters hN
    obtain ⟨J, hJ, hJm⟩ := desc hbc hai hs hF he hc hrF hτ.2 (fun m => hmov (mem_Gal.1 m x hx))
      (hL1 P0 hP0.1 oT ⟨hτ.1, Gal_anti h0 hτ.2⟩)
      (huF P0 hP0.1 (fun q hq => oT q (hS hq)) τ hτ) hB hJ'
    refine ⟨J, hJ, fun Q hQ ⟨q, hq, hqQ⟩ => ?_⟩
    have hD : Dec Q ⊓ Gal F ≤ Gal (u 1) := fun g hg => mem_Gal.2 (hsp q hq Q ⟨hQ, hqQ⟩ g hg)
    refine hJm Q hQ (huF Q hQ (over_off hQ (hT q hq) hqQ (Finset.disjoint_left.1 hTS hq))) hD
      (fun g hg => hD ⟨inertia_le_decomposition₂ hg.1, hg.2⟩) fun h _ => ?_
    refine hJ'm _ (LocalLiftingRing.smul_max h hQ) ⟨q, hq, ?_⟩
    have := Ideal.smul_mem_pointwise_smul h _ _ hqQ
    rwa [show h • (q : Zb) = q from map_natCast (MulSemiringAction.toRingHom G Zb h) q] at this

end ArtinGaloisProofs.b1_b91
