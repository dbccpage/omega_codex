import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.FiniteConductor
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.OpenAbelianSubgroup
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.AbelianOnExtension
set_option autoImplicit false
set_option maxHeartbeats 800000
open LocalCorrespondence (WD)

theorem ArtinGalois.ConditionalReductions.nFinCond_holds : ArtinGalois.ConditionalReductions.NFinCond := by
  unfold ArtinGalois.ConditionalReductions.NFinCond ArtinGalois.WeilRepBoundedConductorFiniteness.NFinCond
  intro hTen hChr hLLC hL2 hP hA hB hC hJ hFS
  unfold ArtinGalois.WeilRepBoundedConductorFiniteness.FinCond
  intro a ε r hL x D n c
  choose Jf hJf using fun m => ArtinGaloisProofs.BoundedConductorFiniteness₂.open_abel hJ m
  have hJm : ∀ m ≤ n, Jf m ≤ ∑ m ∈ Finset.range (n + 1), Jf m := fun m hm =>
    Finset.single_le_sum (f := Jf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  obtain ⟨hfin, hext⟩ := hFS x (∑ m ∈ Finset.range (n + 1), Jf m)
  have hmemS : ∀ i : Fin hfin.toFinset.card, IsOpen ((hfin.toFinset.equivFin.symm i).1 : Set x.W) ∧
      0 < (hfin.toFinset.equivFin.symm i).1.index := fun i => by
    have := hfin.mem_toFinset.mp (hfin.toFinset.equivFin.symm i).2
    exact ⟨this.1, this.2.1⟩
  choose y e hdeg hH using fun i : Fin hfin.toFinset.card =>
    hext (hfin.toFinset.equivFin.symm i).1 (hmemS i).1 (hmemS i).2
  choose k d V hV hprop using fun i =>
    ArtinGaloisProofs.BoundedConductorFiniteness₂.ext_list hLLC hA hB hC hL2.cond hTen hChr hP hL (e i) _ (hH i) D n c
  let ι := Σ i : Fin hfin.toFinset.card, Fin (k i)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun s => d (eqv.symm s).1 (eqv.symm s).2, fun s => V (eqv.symm s).1 (eqv.symm s).2,
    fun s => hV _ _, fun m U hm hU hc => ?_⟩
  obtain ⟨-, V₀, -, hfin0, hUTw⟩ := (hB x).2.2.2.2.1 m U hU
  obtain ⟨H, hHo, hHi, hHJ, hHc⟩ := hJf m x V₀ hfin0
  have hHS : H ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hHo, hHi, hHJ.trans (hJm m hm)⟩
  have hi : (hfin.toFinset.equivFin.symm (hfin.toFinset.equivFin ⟨H, hHS⟩)).1 = H := by simp
  have hcomm : ∀ a ∈ (hfin.toFinset.equivFin.symm (hfin.toFinset.equivFin ⟨H, hHS⟩)).1,
      ∀ b ∈ (hfin.toFinset.equivFin.symm (hfin.toFinset.equivFin ⟨H, hHS⟩)).1, U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
    rw [hi]; intro a ha b hb; exact ArtinGaloisProofs.BoundedConductorFiniteness₂.commute_of_unramifiedTwist hUTw a b (hHc a ha b hb)
  obtain ⟨l, hl⟩ := hprop (hfin.toFinset.equivFin ⟨H, hHS⟩) m U hm hU hc hcomm
  have key : ∀ s : ι, s = ⟨hfin.toFinset.equivFin ⟨H, hHS⟩, l⟩ → ArtinGalois.ConverseMainTheoremsReduction.UTw (V s.1 s.2) U := by
    rintro _ rfl; exact hl
  exact ⟨eqv ⟨_, l⟩, key _ (eqv.symm_apply_apply _)⟩
