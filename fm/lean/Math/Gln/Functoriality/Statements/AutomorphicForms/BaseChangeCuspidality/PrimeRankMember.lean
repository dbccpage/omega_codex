import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RankOneMemberStabiliser
set_option linter.unusedSectionVars false

section one
variable {L : Type} [Field L] [NumberField L]

theorem homPoleOrder_finset_sum {ι : Type} (P : Pairing L) (D : DecompositionFacts L) (d : Fam L) (hd : Aut d) (c : ι → Fam L)
    (hc : ∀ i, Aut (c i)) (s : Finset ι) : homPoleOrder d (∑ i ∈ s, c i) = ∑ i ∈ s, homPoleOrder d (c i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.zeroR]
  | insert i s hi ih =>
    have hs : Aut (∑ j ∈ s, c j) := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => simpa using D.zero
      | insert j s hj ih2 => rw [Finset.sum_insert hj]; exact D.add _ _ (hc j) ih2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.addR _ _ _ hd (hc i) hs, ih]

theorem aut_lsum (D : DecompositionFacts L) (l : List (Fam L)) (hl : ∀ d ∈ l, IsCuspidalFamily d) : Aut l.sum := by
  induction l with
  | nil => simpa using D.zero
  | cons x l ih =>
    rw [List.sum_cons]
    exact D.add _ _ (D.ofCusp x (hl x (by simp))) (ih fun d hd => hl d (by simp [hd]))

theorem rank_lsum (L0 : SatakeFamilyIdentities₂ L) (l : List (Fam L)) (m : ℕ) (hl : ∀ d ∈ l, Rank d m) :
    Rank l.sum (l.length * m) := by
  induction l with
  | nil => exact Eventually.of_forall fun v => by simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact L0.rankAdd _ _ _ _ (hl x (by simp)) (ih fun d hd => hl d (by simp [hd]))

theorem homPoleOrder_list_sum_pos (P : Pairing L) (D : DecompositionFacts L) (L0 : SatakeFamilyIdentities₂ L) (l : List (Fam L)) (hl : ∀ d ∈ l, IsCuspidalFamily d)
    (d : Fam L) (hd : d ∈ l) : 0 < homPoleOrder d l.sum := by
  induction l with
  | nil => simp at hd
  | cons x l ih =>
    have hcd : IsCuspidalFamily d := hl d hd
    rw [List.sum_cons, P.addR _ _ _ (D.ofCusp d hcd) (D.ofCusp x (hl x (by simp)))
      (aut_lsum D l fun e he => hl e (by simp [he]))]
    rcases List.mem_cons.1 hd with h | h
    · subst h
      rw [P.cusp _ _ hcd hcd, if_pos (L0.refl _)]
      omega
    · have := ih (fun e he => hl e (by simp [he])) h
      omega
end one

section two
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem member (P : Pairing L) (D : DecompositionFacts L) (L0 : SatakeFamilyIdentities₂ L) (L1 : BaseChangeSatakeIdentities F L) (L2 : GaloisConjugateSatakeIdentities F L)
    (PF : Pairing F) (DF : DecompositionFacts F) (Ad : Adj F L) (h1 : C1 F L) (h6 : BaseChangeExists F L) (hG : IsGalois F L)
    (a : Fam F) (ha : IsCuspidalFamily a) (n : ℕ) (hn : Rank a n) (hp : n.Prime) (hnc : ¬ IsCuspidalFamily (bc L a)) :
    ∃ d, IsCuspidalFamily d ∧ Rank d 1 ∧ ∃ r, Aut r ∧ Iso (bc L a) (d + r) := by
  have hA : Aut (bc L a) := Ad.bc h6 a (DF.ofCusp a ha)
  have hbn : Rank (bc L a) n := L1.rank_baseChangeSatake a n hn
  obtain ⟨l, hl, hiso⟩ := D.list _ hA
  have hpos : ∀ d' ∈ l, 0 < homPoleOrder d' (bc L a) := by
    intro d' hd'
    rw [P.iso d' (bc L a) d' l.sum (L0.refl _) hiso]
    exact homPoleOrder_list_sum_pos P D L0 l hl d' hd'
  cases l with
  | nil =>
    exfalso
    have h0 : Rank (List.sum ([] : List (Fam L))) 0 := by
      simpa using rank_lsum L0 [] 0 (by simp)
    have := D.rankU _ _ _ (L0.rankI _ _ _ hiso hbn) h0
    exact hp.ne_zero this
  | cons d l' =>
    have hd : IsCuspidalFamily d := hl d (by simp)
    obtain ⟨m, hm0, hm⟩ := D.rankC d hd
    have hall : ∀ d' ∈ d :: l', Rank d' m := by
      intro d' hd'
      have hcd' : IsCuspidalFamily d' := hl d' hd'
      have hAd : Aut d := D.ofCusp d hd
      have hAi : Aut (automorphicInductionSatake F d) := Ad.ai h1 d hAd
      have hocc : IsCuspidalConstituent a (automorphicInductionSatake F d) := by
        rw [PF.occ a _ ha hAi, (Ad.left a d hAd hA).2, P.symm _ _ hA hAd]
        exact hpos d (by simp)
      obtain ⟨-, r, hr, hir⟩ := hocc
      choose c hc using fun σ : Gal(L/F) => L2.ex σ d
      have hmk := L2.mackey hG d c hc
      have hbr : Iso (bc L a + bc L r) (∑ σ, c σ) := by
        rw [← L1.bcAdd]
        exact L0.trans _ _ _ (L0.symm _ _ (L1.bcI _ _ hir)) hmk
      have hAc : ∀ σ, Aut (c σ) := fun σ => (Ad.conj σ d (c σ) (hc σ)).1 hAd
      have hp1 : 0 < homPoleOrder d' (∑ σ, c σ) := by
        rw [← P.iso d' _ d' _ (L0.refl _) hbr, P.addR _ _ _ (D.ofCusp d' hcd') hA (Ad.bc h6 r hr)]
        have := hpos d' hd'
        omega
      rw [homPoleOrder_finset_sum P D d' (D.ofCusp d' hcd') c hAc] at hp1
      obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp1.ne'
      have hcc : IsCuspidalFamily (c σ) := (Ad.conj σ d (c σ) (hc σ)).2 hd
      rw [P.cusp _ _ hcd' hcc] at hσ
      have hI : Iso d' (c σ) := by
        by_contra h
        exact hσ (if_neg h)
      exact L0.rankI _ _ _ (L0.symm _ _ hI) (L2.rank σ d (c σ) m (hc σ) hm)
    have hsum := rank_lsum L0 (d :: l') m hall
    have hnm := D.rankU _ _ _ (L0.rankI _ _ _ hiso hbn) hsum
    have hdvd : m ∣ n := ⟨(d :: l').length, by rw [hnm]; ring⟩
    rcases hp.eq_one_or_self_of_dvd m hdvd with h | h
    · subst h
      exact ⟨d, hd, hm, l'.sum, aut_lsum D l' (fun e he => hl e (by simp [he])), by simpa using hiso⟩
    · exfalso
      subst h
      have hlen : (d :: l').length = 1 := by
        have : (d :: l').length * m = 1 * m := by rw [← hnm]; ring
        exact Nat.eq_of_mul_eq_mul_right hm0 this
      have hl' : l' = [] := by simpa using hlen
      subst hl'
      exact hnc (D.isoC _ _ (L0.symm _ _ (by simpa using hiso)) hd)
end two

end TransferCuspidality.RankOneMemberStabiliser
