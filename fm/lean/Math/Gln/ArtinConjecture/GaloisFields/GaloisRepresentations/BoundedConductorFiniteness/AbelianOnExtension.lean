import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.CharacterConductorBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem ext_list (hLLC : LocalCorrespondence.LLC) (hA : WDa) (hB : WDb) (hC : WDc) (hCd : WeilDeligneDictionary.Conductors)
    (hTen : ArtinGalois.LocalGlobalCompatibilityInputs.TensorConductorBound) (hChr : ArtinGalois.BoundedConductorCharacters.ChrFin) (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LocalCorrespondence.LF}
    (e : LocalCorrespondence.Ext x y) (H : Subgroup x.W) (hH : ∀ w, w ∈ H ↔ ∃ w', e.Im w' w) (D : LocalCorrespondence.Ms x) (n c : ℕ) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)), (∀ i, (V i).Irr) ∧ ∀ (m : ℕ) (U : WD x m), m ≤ n → U.Irr →
      ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U c → (∀ a ∈ H, ∀ b ∈ H, U.ρ a * U.ρ b = U.ρ b * U.ρ a) → ∃ i, ArtinGalois.ConverseMainTheoremsReduction.UTw (V i) U := by
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hLLC.2.1 e D
  obtain ⟨C, hCb⟩ := chr_bound hLLC hA hB hC hCd hTen hP hL e D D' hD' n c
  obtain ⟨kχ, χ, hχ⟩ := hChr a ε r hL y D' C
  choose Q hQ using fun j : Fin kχ => ArtinGaloisProofs.InducedConductorBound.ind_ex e (χ j)
  choose kP dP P hP1 htrQ using fun j => (hA x).2.1 _ (Q j)
  let ι := Σ j : Fin kχ, Fin (kP j)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => dP (eqv.symm i).1 (eqv.symm i).2, fun i => P (eqv.symm i).1 (eqv.symm i).2,
    fun i => (hP1 _ _).1, fun m U hm hU hc hcomm => ?_⟩
  have hN : U.N = 0 := ((hB x).2.2.2.2.1 m U hU).1
  obtain ⟨RU, hRU⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.1 y e m U)
  have hab : ArtinGalois.Par.Abel RU := fun u v => ArtinGaloisProofs.WeilGroupInducedCharacters.res_comm hLLC hRU u v
    (hcomm _ ((hH _).2 ⟨u, ArtinGaloisProofs.WeilGroupInducedCharacters.im_iota hLLC e u⟩) _ ((hH _).2 ⟨v, ArtinGaloisProofs.WeilGroupInducedCharacters.im_iota hLLC e v⟩))
  obtain ⟨μ, hμo, hμt⟩ := ((hB y).2.2.2.1 m RU).mp hab
  choose ch hch0 hcht using fun i => (hB y).1 (μ i) (hμo i)
  have hsum : RU.tr = ∑ i, (ch i).tr := by
    rw [hμt]; funext w; simp [Finset.sum_apply, hcht]
  let i0 : Fin m := ⟨0, hU.1⟩
  obtain ⟨j, z, hz⟩ := hχ (ch i0) (hCb m U RU hm hc hRU ch hsum i0)
  have hztr := (ArtinGaloisProofs.InducedConductorBound.unit_tr hz).2
  have h1 : 0 < hom (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (Q j) z) U := by
    rw [frob hC e _ _ (ArtinGaloisProofs.InducedConductorBound.ind_tw e (χ j) (Q j) z (hQ j)) U RU hRU,
      hom_tr hA (V' := ch i0) (by rw [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, hztr]) RU, hom_symm hA]
    have h2 := (hA y).2.2.2.1 m 1 1 (fun _ => 1) (fun _ => m) ch (fun _ => RU) (ch i0) (by simp [hsum])
    simp only [Finset.univ_unique, Finset.sum_singleton] at h2
    rw [← h2]
    exact lt_of_lt_of_le (hom_self_pos (ch i0) one_pos)
      (Finset.single_le_sum (f := fun i => hom (ch i) (ch i0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  have h3 := (hA x).2.2.2.1 (kP j) 1 m (dP j) (fun _ => e.deg * 1) (fun t => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (P j t) z)
    (fun _ => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (Q j) z) U (by
      simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, Finset.univ_unique, Finset.sum_singleton, htrQ j, Finset.sum_mul])
  simp only [Finset.univ_unique, Finset.sum_singleton] at h3
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h3.trans_ne (Nat.pos_iff_ne_zero.mp h1))
  have hS := ((hA x).2.2.1 _ _ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (P j t) z) U).2 (tw_irr (hP1 j t).1 z) hU
  rw [hS] at ht
  have htr : (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (P j t) z).tr = U.tr := by
    by_contra hne; exact ht (if_neg hne)
  have hfin := unramifiedTwist_of_twist_trace_eq hA (P j t) U (hP1 j t).2 hN z htr
  have key : ∀ s : ι, s = ⟨j, t⟩ → ArtinGalois.ConverseMainTheoremsReduction.UTw (P s.1 s.2) U := by rintro _ rfl; exact hfin
  exact ⟨eqv ⟨j, t⟩, key _ (eqv.symm_apply_apply _)⟩

end ArtinGaloisProofs.BoundedConductorFiniteness₂
