import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.TowerDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

theorem prime_in (K : Fld) [NumberField K] {Q : Ideal Zb} (hQ : Q.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∈ Q := by
  have h0 : Ideal.absNorm (pl K Q hQ).asIdeal ≠ 0 := fun x => (pl K Q hQ).ne_bot (Ideal.absNorm_eq_zero_iff.1 x)
  have h' : (Ideal.absNorm (pl K Q hQ).asIdeal : 𝓞 K) ∈ Q.under (𝓞 K) := Ideal.absNorm_mem _
  have h1 : ((Ideal.absNorm (pl K Q hQ).asIdeal : ℕ) : Zb) ∈ Q := by simpa using h'
  by_contra hn
  push Not at hn
  have key : ∀ L : List ℕ, (∀ l ∈ L, l.Prime) → ((L.prod : ℕ) : Zb) ∉ Q := fun L => by
    induction L with
    | nil => intro _ x; exact hQ.ne_top ((Q.eq_top_iff_one).2 (by simpa using x))
    | cons a L ih =>
      intro hp x
      rw [List.prod_cons, Nat.cast_mul] at x
      rcases hQ.isPrime.mem_or_mem x with y | y
      · exact hn a (hp a List.mem_cons_self) y
      · exact ih (fun l hl => hp l (List.mem_cons_of_mem _ hl)) y
  exact key _ (fun l hl => Nat.prime_of_mem_primeFactorsList hl) ((Nat.prod_primeFactorsList h0).symm ▸ h1)

def Hyp (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (D : Finset ℕ) (K : Fld) : Prop :=
  ∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T D →
    ∃ m u, ArtinGalois.BEnd.CycTower T T' K m u ∧ Mch ι r (u m) T

theorem key {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e : ℕ} (he : e.Prime) (hc : CycExt e L0 L1)
    (hbc : ArtinGalois.BEnd.InCycBC) (hai : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction) (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hL0 : IsTotallyComplexField L0)
    (hr : DworkFamily.St.IsRep L0 r) {S0 D : Finset ℕ} (hD : S0 ⊆ D)
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt L0 Q r)
    (H : Hyp ι r D L0) {M : Multiset (Cl L1)} {B : Finset ℕ}
    (hM : ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → FormalSumMatchesAt ι r L1 M Q) :
    ∃ J : Multiset (Cl L0), ∀ Q : Ideal Zb, Q.IsMaximal → Off D Q → FormalSumMatchesAt ι r L0 J Q := by
  let N := ai hai hL0 he hc M
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off L0 L1
  have hN : Inv ι r L1 e L0 N := ⟨B ∪ (B' ∪ S0), fun Q hQ o => by
    have u := hB' Q hQ (off_l (off_r o))
    obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob L0 Q
    letI := ArtinGalois.alg hc.1
    obtain ⟨hgd, hP⟩ := induction_parameters_of_powers hai hL0 he hc M hQ u hg (FrobeniusParameters ι r g) fun w hw => by
      obtain ⟨h', hh', hQ', rfl, hfr, -⟩ := (places_over_place he hc (pow_gal he hc) hQ u hg w hw).2.2
      refine ⟨((hM _ hQ' (off_conj (off_l o))).2 hQ').1, ?_⟩
      rw [((hM _ hQ' (off_conj (off_l o))).2 hQ').2 _ hfr,
        frobeniusParameters_pow hr ((Gal L0).mul_mem ((Gal L0).mul_mem hh' hg.1) ((Gal L0).inv_mem hh')), frobeniusParameters_conj hr hg.1 hh']
    refine ⟨hgd, fun g' hg' => hP.trans ?_⟩
    haveI := hQ
    rw [frobeniusParameters_eq_of_isFrob hr (hu Q hQ (off_r (off_r o))) hg hg']
    congr 1
    have hi : g⁻¹ * g' ∈ Gal L1 :=
      u ⟨ClassFieldsTheory.A.frob_eq hg hg', (Gal L0).mul_mem ((Gal L0).inv_mem hg.1) hg'.1⟩
    refine if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl
    · simpa using (Gal L1).mul_mem x hi
    · simpa using (Gal L1).mul_mem x ((Gal L1).inv_mem hi)⟩
  by_contra hn
  push Not at hn
  have hbad : ∀ J : Multiset (Cl L0), ∃ l : ℕ, l.Prime ∧ l ∉ D ∧
      ∃ Q : Ideal Zb, Q.IsMaximal ∧ (l : Zb) ∈ Q ∧ ¬ FormalSumMatchesAt ι r L0 J Q := fun J => by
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
  obtain ⟨J, hJ, hJm⟩ := down he hc hbc hai hs hL0 hr hu hT (hTD.mono_right hD) Finset.subset_union_left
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

theorem sup_up {F E G' : Fld} [NumberField F] [NumberField E] {e : ℕ} (hbc : ArtinGalois.BEnd.InCycBC) (he : e.Prime)
    (hc : CycExt e F E) (hFG : F ≤ G') (hG : IsTotallyComplexField G') (hr : DworkFamily.St.IsRep G' r) {T : Finset ℕ}
    (hT : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → Ine Q ⊓ Gal G' ≤ Gal E)
    (h : Mch ι r G' T) : Mch ι r (E ⊔ G') T := by
  by_cases hn : Gal G' ≤ Gal E
  · rwa [sup_eq_right.2 (le_of_gal hn)]
  · haveI := h.1
    haveI := nf_sup E G'
    refine matching_extension hbc hG he (sup_step he hc hFG hn) hr (fun Q hQ hl g hg => ?_) h
    rw [gal_sup]
    exact ⟨hT Q hQ hl hg, hg.2⟩

theorem hyp_up {T0 T1 : Finset ℕ} {K : Fld} [NumberField K] {m0 : ℕ} {t : ℕ → Fld}
    (ht : ArtinGalois.BEnd.CycTower T0 T1 K m0 t) (hbc : ArtinGalois.BEnd.InCycBC) (hK : IsTotallyComplexField K) (hr : DworkFamily.St.IsRep K r)
    {S0 : Finset ℕ} (H : Hyp ι r S0 K) {i : ℕ} (hi : i ≤ m0) {BL : Finset ℕ}
    (hBL : ∀ Q : Ideal Zb, Q.IsMaximal → Off BL Q → Ine Q ⊓ Gal K ≤ Gal (t i)) : Hyp ι r (S0 ∪ BL) (t i) := by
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
  · show Mch ι r (u m ⊔ t i) T
    haveI := tower_nf hu m le_rfl
    have hKm := tower_mono hu m le_rfl
    have main : ∀ j, j ≤ i → Mch ι r (u m ⊔ t j) T := fun j => by
      induction j with
      | zero => intro _; rwa [ht.1, sup_eq_left.2 hKm]
      | succ j ih =>
        intro hj
        obtain ⟨e, he, hc, -⟩ := ht.2 j (lt_of_lt_of_le hj hi)
        haveI := tower_nf ht j ((Nat.le_of_succ_le hj).trans hi)
        haveI : NumberField (t (j + 1)) := { to_finiteDimensional := hc.2.1 }
        have h := sup_up (G' := u m ⊔ t j) hbc he hc le_sup_right (totallyComplex_mono (hKm.trans le_sup_left) hK)
          (rep_mono (hKm.trans le_sup_left) hr) (fun Q hQ ⟨q, hq, hqQ⟩ g hg =>
            Gal_anti (tower_le ht i hj hi) (hBL Q hQ (over_off hQ (hT q hq) hqQ
              fun h => Finset.disjoint_left.1 hd hq (Finset.mem_union_right _ h))
              ⟨hg.1, Gal_anti (hKm.trans le_sup_left) hg.2⟩)) (ih (Nat.le_of_succ_le hj))
        rwa [show t (j + 1) ⊔ (u m ⊔ t j) = u m ⊔ t (j + 1) by
          rw [sup_left_comm, sup_eq_left.2 hc.1]] at h
    exact main i le_rfl

end ArtinGaloisProofs.b1_b91
