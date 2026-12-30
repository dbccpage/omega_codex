import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.StableSubrepresentation
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.InductionSplittingCancellation
open Matrix ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity

theorem main : ArtinGalois.InducedDeterminant.IndSplit := by
  intro x k d n y e U V hV
  obtain ⟨hn, j, hs, hj⟩ := hV
  have hiota : ∀ i (l : (y i).W), V.ρ (iota (e i) l) * j i = j i * (U i).ρ l :=
    fun i l => (hj i).2 l _ (iota_im (e i) l)
  have hidx : ∀ i, (iota (e i)).range.index = (e i).deg ∧ (e i).deg ≠ 0 := fun i => by
    obtain ⟨M, M', hl, hb, -⟩ := LocalCorrespondence.exAll' x (y i) (e i)
    have h : LocalCorrespondence.ModelLiesOver (e i) M M' 1 := ⟨hl.1, one_mem _, fun z => by simpa using hb z⟩
    exact ⟨index_eq h, deg_ne h⟩
  let _ : ∀ i, Fintype (x.W ⧸ (iota (e i)).range) := fun i => by
    haveI : (iota (e i)).range.FiniteIndex := ⟨by rw [(hidx i).1]; exact (hidx i).2⟩
    exact Fintype.ofFinite _
  have hcard : ∀ i, Fintype.card (x.W ⧸ (iota (e i)).range) = (e i).deg := fun i => by
    rw [← (hidx i).1, Subgroup.index, Nat.card_eq_fintype_card]
  have hn' : n = ∑ i, Fintype.card (x.W ⧸ (iota (e i)).range) * d :=
    hn.trans (Finset.sum_congr rfl fun i _ => by rw [hcard i])
  let sp := spread (fun i => iota (e i)) V.ρ j
  have hsp : Function.Injective sp := spread_inj (σ := fun i => (U i).ρ) hiota hs hn'
  let ev : ∀ i, ((x.W ⧸ (iota (e i)).range) → Fin d → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    fun i => sp.comp (LinearMap.single ℂ (fun i => (x.W ⧸ (iota (e i)).range) → Fin d → ℂ) i)
  let S : Fin k → Submodule ℂ (Fin n → ℂ) := fun i => ⨆ w, LinearMap.range (V.ρ w * j i).mulVecLin
  have hev : ∀ i u, ev i u = ∑ c, (V.ρ c.out * j i) *ᵥ u c := by
    intro i u
    show sp (Pi.single i u) = _
    rw [show sp (Pi.single i u) = _ from spread_apply _ _ _ _, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hS : ∀ i, S i = LinearMap.range (ev i) := by
    intro i
    refine le_antisymm (iSup_le fun w => ?_) ?_
    · rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single (QuotientGroup.mk w) ((U i).ρ (lr (fun i => iota (e i)) i w) *ᵥ a), ?_⟩
      rw [hev, Finset.sum_eq_single (QuotientGroup.mk w : x.W ⧸ (iota (e i)).range)]
      · rw [Matrix.mulVecLin_apply, mul_rep (σ := fun i => (U i).ρ) hiota i w, Pi.single_eq_same, Matrix.mulVec_mulVec]
      · intro c _ hc; simp [hc]
      · simp
    · rintro _ ⟨u, rfl⟩
      rw [hev]
      exact Submodule.sum_mem _ fun c _ => le_iSup (fun w => LinearMap.range (V.ρ w * j i).mulVecLin) c.out ⟨u c, rfl⟩
  have hfin : ∀ i, Module.finrank ℂ (S i) = (e i).deg * d := by
    intro i
    rw [hS i, LinearMap.finrank_range_of_inj, Module.finrank_pi_fintype]
    · simp [hcard i]
    · exact hsp.comp fun a b hab => by simpa using congrFun hab i
  choose J hJi hJr using fun i => param (S i) (hfin i)
  have hst : ∀ i w, LinearMap.range (V.ρ w * J i).mulVecLin ≤ LinearMap.range (J i).mulVecLin := by
    intro i w
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hJr, Submodule.map_iSup]
    refine iSup_le fun v => ?_
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, ← map_mul]
    exact le_iSup (fun w => LinearMap.range (V.ρ w * j i).mulVecLin) (w * v)
  have hNst : ∀ i, LinearMap.range (V.N * J i).mulVecLin ≤ LinearMap.range (J i).mulVecLin := by
    intro i
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hJr, Submodule.map_iSup]
    refine iSup_le fun v => ?_
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, N_rho, Matrix.smul_mul, Matrix.mul_assoc,
      (hj i).1, ← Matrix.mul_assoc]
    rintro _ ⟨a, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (le_iSup (fun w => LinearMap.range (V.ρ w * j i).mulVecLin) v ⟨_, rfl⟩)
  choose U' hUN hUρ using fun i => sub_ex V (J i) (hJi i) (hst i) (hNst i)
  have hjS : ∀ i, LinearMap.range (j i).mulVecLin ≤ LinearMap.range (J i).mulVecLin := by
    intro i
    rw [hJr]
    refine le_trans (le_of_eq ?_) (le_iSup (fun w => LinearMap.range (V.ρ w * j i).mulVecLin) 1)
    show _ = LinearMap.range (V.ρ 1 * j i).mulVecLin
    rw [map_one, Matrix.one_mul]
  choose j' hj' using fun i => factor (J i) (j i) (hjS i)
  refine ⟨U', fun i => ⟨by simp, fun _ => j' i, ?_, fun _ => ⟨cancel (hJi i) ?_, fun w' w hw => cancel (hJi i) ?_⟩⟩,
    hn, J, ?_, fun i => ⟨hUN i, fun w => ?_⟩⟩
  · rw [iSup_const]
    apply Submodule.map_injective_of_injective (hJi i)
    rw [Submodule.map_iSup, Submodule.map_top, hJr]
    refine iSup_congr fun w => ?_
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, ← hUρ, Matrix.mul_assoc, ← hj']
  · rw [← Matrix.mul_assoc, ← hUN, Matrix.mul_assoc, ← hj', (hj i).1, hj' i, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← hUρ, Matrix.mul_assoc, ← hj', (hj i).2 w' w hw, hj' i, Matrix.mul_assoc]
  · simp only [hJr]
    exact hs
  · rw [hUρ]
    simp [LocalCorrespondence.LF.nrm]

end ArtinGaloisProofs.InductionSplittingCancellation

namespace ArtinGalois.InducedDeterminant
theorem nIndSplit_holds : ArtinGalois.InducedDeterminant.NIndSplit := by
  unfold ArtinGalois.InducedDeterminant.NIndSplit
  exact fun _ => ArtinGaloisProofs.InductionSplittingCancellation.main
end ArtinGalois.InducedDeterminant
