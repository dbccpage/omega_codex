import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.InducedConductorBound
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x y : LF}

theorem tr_iso {n : ℕ} {V U : WD x n} (h : V.Iso U) : V.tr = U.tr := by
  obtain ⟨X, -, h2⟩ := h
  funext w
  have e : U.ρ w = X.val * V.ρ w * X⁻¹.val := by rw [← h2 w, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  show (V.ρ w).trace = (U.ρ w).trace
  rw [e, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

theorem ind_ex {m : ℕ} (e : Ext x y) (V : WD y m) :
    ∃ U : WD x (e.deg * m), WD.IsInd (fun _ : Unit => e) (fun _ => V) U := by
  obtain ⟨U, hU⟩ := (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => y) (fun _ => e) m (fun _ => V)
  have h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U := (hU U).2 ⟨1, by simp, fun _ => by simp⟩
  have hn : (∑ _i : Unit, e.deg * m) = e.deg * m := by simp
  revert h; clear hU; revert U; rw [hn]
  exact fun U h => ⟨U, h⟩

theorem ind_tr {k m n : ℕ} {y : Fin k → LF} (e : ∀ i, Ext x (y i)) (V : ∀ i, WD (y i) m) (U : WD x n)
    (hU : WD.IsInd e V U) (W : ∀ i, WD x ((e i).deg * m))
    (hW : ∀ i, WD.IsInd (fun _ : Unit => e i) (fun _ => V i) (W i)) : U.tr = ∑ i, (W i).tr := by
  obtain ⟨S, hs⟩ := WeilDeligneDictionary.exSum x (Fin k) (fun i => (e i).deg * m) W 0
  obtain ⟨-, htr⟩ := ArtinGaloisProofs.e_ranks.tr_sum hs
  obtain ⟨-, J, hJ, hJ2⟩ := hs
  choose hn j hj hj2 using hW
  have hr : ∀ i w, S.ρ w * J i = J i * (W i).ρ w := fun i w => by
    have := (hJ2 i).2 w
    rwa [Pi.zero_apply, WeilDeligneDictionary.WeilDeligneTempered.nrm_zero, one_smul] at this
  have hS : WD.IsInd e V S := by
    refine ⟨rfl, fun i => J i * j i (), ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
    · rw [← hJ]
      refine iSup_congr fun i => ?_
      have h1 := hj i
      rw [iSup_unique] at h1
      have h2 : ∀ w, LinearMap.range (S.ρ w * (J i * j i ())).mulVecLin
          = (LinearMap.range ((W i).ρ w * j i ()).mulVecLin).map (J i).mulVecLin := fun w => by
        rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, Matrix.mulVecLin_mul, LinearMap.range_comp]
      rw [iSup_congr h2, ← Submodule.map_iSup]
      rw [show (default : Unit) = () from rfl] at h1
      rw [h1, Submodule.map_top]
    · rw [← Matrix.mul_assoc, (hJ2 i).1, Matrix.mul_assoc, (hj2 i ()).1, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, (hj2 i ()).2 w' w hw, Matrix.mul_assoc]
  obtain rfl := hU.1
  have hUS := WeilDeligneDictionary.induction_unique_of_operations WeilDeligneDictionary.ops x (Fin k) y e m _ V V U S (fun i => ⟨1, by simp, fun z => by simp⟩) hU hS
  rw [tr_iso hUS, htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext w
  simp [WeilDeligneDictionary.WeilDeligneTempered.nrm_zero]

theorem ind_tw {m n : ℕ} (e : Ext x y) (V : WD y m) (U : WD x n) (s : ℂ)
    (h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) :
    WD.IsInd (fun _ : Unit => e) (fun _ => LocalFieldBasicFacts.twistWeilDeligne₂ V s) (LocalFieldBasicFacts.twistWeilDeligne₂ U s) := by
  obtain ⟨hn, j, hj, hj2⟩ := h
  refine ⟨hn, j, ?_, fun i => ⟨(hj2 i).1, fun w' w hw => ?_⟩⟩
  · rw [← hj]
    refine iSup_congr fun i => iSup_congr fun w => ?_
    show LinearMap.range (((nrm s w • U.ρ w) * j i).mulVecLin) = _
    rw [Matrix.smul_mul]
    have : (nrm s w • (U.ρ w * j i)).mulVecLin = nrm s w • (U.ρ w * j i).mulVecLin := by
      ext1; simp
    rw [this, LinearMap.range_smul _ _ (LocalFieldBasicFacts.nrm_ne s w)]
  · show (nrm s w • U.ρ w) * j i = j i * (nrm s w' • V.ρ w')
    rw [Matrix.smul_mul, (hj2 i).2 w' w hw, Matrix.mul_smul, nrm_im e hw]

end ArtinGaloisProofs.InducedConductorBound
