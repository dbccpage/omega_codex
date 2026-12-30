import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.CommutingFamily
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingPartsCommutingFamily
open ArtinGalois.Fam

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {T : Type} (op : T → Module.End R M) (kind : T → Bool)

def good (t : T) : Submodule R M := if kind t then fittingInvertiblePart (op t) else fittingNilpotentPart (op t)
def bad (t : T) : Submodule R M := if kind t then fittingNilpotentPart (op t) else fittingInvertiblePart (op t)

lemma good_inv (t : T) (L : Module.End R M) (h : Commute L (op t)) : ∀ x ∈ good op kind t, L x ∈ good op kind t := by
  unfold good; split
  · exact fittingInvertiblePart_inv _ _ h
  · exact fittingNilpotentPart_inv _ _ h

lemma bad_inv (t : T) (L : Module.End R M) (h : Commute L (op t)) : ∀ x ∈ bad op kind t, L x ∈ bad op kind t := by
  unfold bad; split
  · exact fittingNilpotentPart_inv _ _ h
  · exact fittingInvertiblePart_inv _ _ h

lemma good_bad [IsArtinian R M] [IsNoetherian R M] (t : T) : IsCompl (good op kind t) (bad op kind t) := by
  unfold good bad; split
  · exact (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (op t)).symm
  · exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (op t)

lemma map_mem_iInf_good_of_commute (s : Finset T) (L : Module.End R M) (h : ∀ t, Commute L (op t)) :
    ∀ x ∈ ⨅ t ∈ s, good op kind t, L x ∈ ⨅ t ∈ s, good op kind t := by
  intro x hx
  simp only [Submodule.mem_iInf] at *
  intro t ht; exact good_inv op kind t L (h t) x (hx t ht)

lemma bsup_inv (s : Finset T) (L : Module.End R M) (h : ∀ t, Commute L (op t)) :
    ∀ x ∈ ⨆ t ∈ s, bad op kind t, L x ∈ ⨆ t ∈ s, bad op kind t := by
  have : (⨆ t ∈ s, bad op kind t) ≤ (⨆ t ∈ s, bad op kind t).comap L := by
    refine iSup₂_le fun t ht => ?_
    intro y hy
    exact Submodule.mem_comap.mpr ((le_iSup₂ (f := fun t (_ : t ∈ s) => bad op kind t) t ht)
      (bad_inv op kind t L (h t) y hy))
  exact fun x hx => this hx

lemma fin_compl [IsArtinian R M] [IsNoetherian R M] (hc : ∀ a b, Commute (op a) (op b)) (s : Finset T) :
    IsCompl (⨅ t ∈ s, good op kind t) (⨆ t ∈ s, bad op kind t) := by
  induction s using Finset.induction_on with
  | empty => simpa using isCompl_top_bot
  | insert a s _ ih =>
    rw [Finset.iInf_insert, Finset.iSup_insert]
    refine comb (good_bad op kind a) ih ?_ ?_
    · intro b hb b' hb' hs
      have e1 := good_inv op kind a
      unfold good at hs ⊢; split at hs
      · rw [if_pos (by assumption)]
        exact split_fittingInvertiblePart (op a) ih (map_mem_iInf_good_of_commute op kind s _ (fun t => hc a t))
          (bsup_inv op kind s _ (fun t => hc a t)) hb hb' hs
      · rw [if_neg (by assumption)]
        exact split_fittingNilpotentPart (op a) ih (map_mem_iInf_good_of_commute op kind s _ (fun t => hc a t))
          (bsup_inv op kind s _ (fun t => hc a t)) hb hb' hs
    · intro b hb b' hb' hs
      unfold bad at hs ⊢; split at hs
      · rw [if_pos (by assumption)]
        exact split_fittingNilpotentPart (op a) ih (map_mem_iInf_good_of_commute op kind s _ (fun t => hc a t))
          (bsup_inv op kind s _ (fun t => hc a t)) hb hb' hs
      · rw [if_neg (by assumption)]
        exact split_fittingInvertiblePart (op a) ih (map_mem_iInf_good_of_commute op kind s _ (fun t => hc a t))
          (bsup_inv op kind s _ (fun t => hc a t)) hb hb' hs

lemma inf_reached [IsArtinian R M] : ∃ s : Finset T, (⨅ t ∈ s, good op kind t) ≤ ⨅ t, good op kind t := by
  obtain ⟨m, ⟨s0, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range fun s : Finset T => ⨅ t ∈ s, good op kind t) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨s0, le_iInf fun j => ?_⟩
  have hle : (⨅ t ∈ insert j s0, good op kind t) ≤ ⨅ t ∈ s0, good op kind t :=
    le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi)
  have heq : (⨅ t ∈ insert j s0, good op kind t) = ⨅ t ∈ s0, good op kind t :=
    le_antisymm hle (not_lt_iff_le_imp_ge.mp (hmin _ ⟨insert j s0, rfl⟩) hle)
  rw [← heq]
  exact iInf₂_le j (Finset.mem_insert_self j s0)

lemma sup_reached [IsNoetherian R M] : ∃ s : Finset T, (⨆ t, bad op kind t) ≤ ⨆ t ∈ s, bad op kind t := by
  obtain ⟨m, ⟨s0, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr ‹_›
    (Set.range fun s : Finset T => ⨆ t ∈ s, bad op kind t) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨s0, iSup_le fun j => ?_⟩
  have hle : (⨆ t ∈ s0, bad op kind t) ≤ ⨆ t ∈ insert j s0, bad op kind t :=
    iSup₂_le fun i hi => le_iSup₂ (f := fun t (_ : t ∈ insert j s0) => bad op kind t) i (Finset.mem_insert_of_mem hi)
  have heq : (⨆ t ∈ insert j s0, bad op kind t) = ⨆ t ∈ s0, bad op kind t :=
    le_antisymm (not_lt_iff_le_imp_ge.mp (hmax _ ⟨insert j s0, rfl⟩) hle) hle
  rw [← heq]
  exact le_iSup₂ (f := fun t (_ : t ∈ insert j s0) => bad op kind t) j (Finset.mem_insert_self j s0)

theorem all_compl [IsArtinian R M] [IsNoetherian R M] (hc : ∀ a b, Commute (op a) (op b)) :
    IsCompl (⨅ t, good op kind t) (⨆ t, bad op kind t) := by
  obtain ⟨s0, h0⟩ := inf_reached op kind
  obtain ⟨t0, h1⟩ := sup_reached op kind
  have e1 : (⨅ t, good op kind t) = ⨅ t ∈ s0 ∪ t0, good op kind t :=
    le_antisymm (le_iInf₂ fun i _ => iInf_le _ i)
      (le_trans (le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_union_left t0 hi)) h0)
  have e2 : (⨆ t, bad op kind t) = ⨆ t ∈ s0 ∪ t0, bad op kind t :=
    le_antisymm (le_trans h1 (iSup₂_le fun i hi =>
        le_iSup₂ (f := fun t (_ : t ∈ s0 ∪ t0) => bad op kind t) i (Finset.mem_union_right s0 hi)))
      (iSup₂_le fun i _ => le_iSup _ i)
  rw [e1, e2]; exact fin_compl op kind hc _

lemma part_inv (L : Module.End R M) (h : ∀ t, Commute L (op t)) :
    ∀ x ∈ ⨅ t, good op kind t, L x ∈ ⨅ t, good op kind t := by
  intro x hx
  simp only [Submodule.mem_iInf] at *
  intro t; exact good_inv op kind t L (h t) x (hx t)

lemma comp_inv (L : Module.End R M) (h : ∀ t, Commute L (op t)) :
    ∀ x ∈ ⨆ t, bad op kind t, L x ∈ ⨆ t, bad op kind t := by
  have : (⨆ t, bad op kind t) ≤ (⨆ t, bad op kind t).comap L :=
    iSup_le fun t y hy => Submodule.mem_comap.mpr ((le_iSup (fun t => bad op kind t) t) (bad_inv op kind t L (h t) y hy))
  exact fun x hx => this hx

end ArtinGaloisProofs.FittingPartsCommutingFamily
