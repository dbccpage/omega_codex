import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.Count

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.YArrows2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module LinearMap

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}
  {A κ : Type} [CommRing A] [IsCNL A] [Field κ] [Algebra A κ]
  {S : F.Lev}

theorem finrank_arrows_selmerRank (hS : S.IsDeep) (ρ : MatRep F.K.toSubgroup Unit κ) (hρ : ρ.IsRep A S.set)
    (sl : F.Prime → κ) (hs : ∀ w, Deep w → ρ (tau w) () () - 1 = sl w * (ρ (frob w) () () - 1))
    (hsl : ∀ w, Deep w → w.place ∉ S → sl w = 0) (hd : ∀ w ∈ S.primes, Deep w → ρ (frob w) () () ≠ 1) :
    finrank κ (arr (A := A) (S := S) ρ false sl) = 1 + selmerCorank A S ρ := by
  classical
  have hZ : IsBalanced E F.K S.set (S.set \ E.P) := IsBalanced.xi F.le S.isLevel
  have hv := Selmer.reps_subset hZ.stable Set.diff_subset (isReps S)
  have hf : FiniteDimensional κ (ρ.H1 A S.set (S.set \ E.P) κ) := by
    obtain ⟨m, D, u, -, P, -⟩ := hρ.exists_square hZ
    exact (P.equiv κ).finiteDimensional
  have mZ : ∀ v : S.primes, v.1.place ∈ S.set \ E.P ↔ up v.1 = false := fun v => by
    simp [up, Set.mem_sdiff, S.mem_primes.1 v.2]
  have hP : ∀ v : F.Prime, up v = true → Wild v := fun v h => E.P_subset (by simpa [up] using h)
  have mL : ∀ (v : S.primes) (c : ρ.localOneCocycles A v.1.place),
      c ∈ LocalCondition ρ v.1 false sl ↔ (v.1.place ∈ S.set \ E.P → c.1 ∈ ρ.localOneCoboundaries v.1.place) := fun v c => by
    rw [mZ]
    unfold LocalCondition
    rcases wild_or_deep hS v with hw | hD
    · cases hu : up v.1 <;> simp [hw]
    · rw [if_neg (fun h => hD.not_wild h.1), if_neg hD.not_wild]
      have hu : up v.1 = false := Bool.eq_false_iff.2 fun h => hD.not_wild (hP _ h)
      simp only [hu, forall_const]
      refine ⟨fun hc => ?_, fun hc => cobd_line hD (hs _ hD) c hc⟩
      have hne : ρ (frob v.1) () () - 1 ≠ 0 := sub_ne_zero.2 (hd _ v.2 hD)
      let a := c.1 (frobL v.1) () / (ρ (frob v.1) () () - 1)
      let b : Loc F.K.toSubgroup v.1.place → Unit → κ := cobd (ρ.loc v.1.place).lin fun _ => a
      have hb : b ∈ ρ.localOneCoboundaries v.1.place := ⟨_, rfl⟩
      have hbz : b ∈ ρ.localOneCocycles A v.1.place := B1_le hρ hb
      have hbl : (⟨b, hbz⟩ : ρ.localOneCocycles A v.1.place) ∈ line ρ v.1 (sl v.1) := cobd_line hD (hs _ hD) _ hb
      have e : c - ⟨b, hbz⟩ = 0 := line_inj hD (Submodule.sub_mem _ hc hbl) <| by
        change c.1 (frobL v.1) () - b (frobL v.1) () = 0
        have : b (frobL v.1) () = (ρ (frob v.1) () () - 1) * a := by
          rw [show b = cobd (ρ.loc v.1.place).lin fun _ => a from rfl, cobd_apply, Pi.sub_apply, lin_unit, sub_mul, one_mul,
            ← localToGlobal_localFrobenius]
          rfl
        rw [this, mul_div_cancel₀ _ hne, sub_self]
      rw [sub_eq_zero.1 e]; exact hb
  have hC : globalC (A := A) (S := S) ρ false sl = ρ.selmerCocyclesTrivialOn A S.set (S.set \ E.P) := by
    ext h
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.2, (mem_trivialOn_iff c.2 hv).2 fun i => (mL i.1 _).1 (hc i.1 trivial) i.2⟩
    · rintro ⟨hc, ht⟩
      exact ⟨⟨h, hc⟩, fun i _ => (mL i _).2 fun hi => (mem_trivialOn_iff hc hv).1 ht ⟨i, hi⟩, rfl⟩
  have hN : (trivSet S ρ false).card = ∑ i : {i : S.primes // i.1.place ∈ S.set \ E.P}, finrank κ (localInv ρ.lin i.1.1.place) := by
    rw [Finset.sum_congr rfl (g := fun i : {i : S.primes // i.1.place ∈ S.set \ E.P} => d0 ρ i.1.1) fun i _ => by
      rw [← invariants_loc (ρ := ρ)]; exact finrank_inv ρ i.1.1]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : S.primes => i.1.place ∈ S.set \ E.P) (by simp)
      (fun i : S.primes => d0 ρ i.1), Finset.sum_filter,
      Finset.sum_coe_sort S.primes (fun v => if v.place ∈ S.set \ E.P then d0 ρ v else 0), trivSet, Finset.card_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [if_congr (mZ ⟨v, hv⟩) rfl rfl]
    unfold d0
    rcases wild_or_deep hS ⟨v, hv⟩ with hw | hD
    · split_ifs <;> simp_all
    · have : ¬ Triv ρ v := fun h => hd v hv hD (h _ (frob_mem v))
      simp [this]
  rw [finrank_arrows hS ρ hρ false sl hs hsl, hC, hN, Selmer.finrank_H1 hZ.stable (E.nonempty_Pbar.mono hZ.lower) hρ hv hf,
    Fintype.card_unit]
  rfl

end ArtinAllFieldsProofs.YArrows2
