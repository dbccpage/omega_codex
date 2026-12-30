import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.UnitarySums
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Defs
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par

namespace ArtinGaloisProofs.e_small
variable {x : LocalCorrespondence.LF}

theorem iso_symm {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hN
    simp only [Matrix.mul_assoc] at this
    simpa [Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul] using this.symm
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hρ w)
    simp only [Matrix.mul_assoc] at this
    simpa [Matrix.mul_assoc] using this.symm

theorem isSum_comp2 {ι : Type} [Fintype ι] {d : ι → ℕ} {W : ∀ i, LocalCorrespondence.WD x (d i)} {n : ℕ} {U : LocalCorrespondence.WD x n}
    {s : ι → ℂ} (h : LocalCorrespondence.WD.IsSum W s U) {k : ι → ℕ} {d' : ∀ i, Fin (k i) → ℕ}
    {V : ∀ i l, LocalCorrespondence.WD x (d' i l)} (hW : ∀ i, LocalCorrespondence.WD.IsSum (V i) (fun _ => (0 : ℂ)) (W i)) :
    LocalCorrespondence.WD.IsSum (ι := Σ i, Fin (k i)) (d := fun p => d' p.1 p.2) (fun p => V p.1 p.2) (fun p => s p.1) U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  have hW' : ∀ i, ∃ j' : ∀ l, Matrix (Fin (d i)) (Fin (d' i l)) ℂ, d i = ∑ l, d' i l ∧
      ⨆ l, LinearMap.range (j' l).mulVecLin = ⊤ ∧ ∀ l, (W i).N * j' l = j' l * (V i l).N ∧
        ∀ w, (W i).ρ w * j' l = nrm 0 w • (j' l * (V i l).ρ w) := fun i => by
    obtain ⟨a, b, c, e⟩ := hW i
    exact ⟨b, a, c, e⟩
  choose j' hd hsp' hj' using hW'
  refine ⟨?_, fun p => j p.1 * j' p.1 p.2, ?_, fun p => ⟨?_, fun w => ?_⟩⟩
  · rw [hn, Fintype.sum_sigma]; exact Finset.sum_congr rfl (fun i _ => hd i)
  · have key : ∀ i, (⨆ l, LinearMap.range (j i * j' i l).mulVecLin) = LinearMap.range (j i).mulVecLin := by
      intro i
      simp_rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      rw [← Submodule.map_iSup, hsp' i, Submodule.map_top]
    rw [iSup_sigma]
    simp_rw [key]
    exact hsp
  · rw [← Matrix.mul_assoc, (hj p.1).1, Matrix.mul_assoc, (hj' p.1 p.2).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, (hj p.1).2 w, Matrix.smul_mul, Matrix.mul_assoc, (hj' p.1 p.2).2 w]
    simp [LocalCorrespondence.LF.nrm, Matrix.mul_assoc]

theorem sum_single_list {α : Type} (L : List α) : ∑ i : Fin L.length, ({L.get i} : Multiset α) = (L : Multiset α) := by
  have : ∀ (S : Finset (Fin L.length)), ∑ i ∈ S, ({L.get i} : Multiset α) = S.val.map L.get := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi, ih, Finset.insert_val, Multiset.ndinsert_of_notMem hi, Multiset.map_cons, Multiset.singleton_add]
  rw [this, Fin.univ_val_map, List.ofFn_get]

theorem finSmall (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)
    (v : RamanujanSelberg.Pl K) {n : ℕ} (U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (P : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) (hP : WeilDeligneDictionary.FinPar σ v U P)
    (hs : ∀ a ∈ P, |a.2| < 1 / 2) (hsym : P.map (fun a => (a.1, -a.2)) = P) : SmallF U := by
  let L := P.toList
  let c : Fin L.length → _ := fun i => L.get i
  have hcP : ∀ i, c i ∈ P := fun i => Multiset.mem_toList.1 (List.get_mem _ _)
  have hex : ∀ i, ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) ((WeilDeligneTheory.locOf (WeilDeligneDictionary.ptOf σ v)).dim (c i).1), WeilDeligneDictionary.FinPar σ v V {((c i).1, (0 : ℝ))} :=
    fun i => (D.ex k K σ v _).1 {((c i).1, (0 : ℝ))} (by simp [SymmetricPowerDeduction.Loc.parameterDim])
  choose V hV using hex
  have htemp : ∀ i, (V i).IsTemperedParameter := fun i => ((D.lc k K σ v).2.2.2 _ (V i) _ (hV i)).1.2 (by simp)
  choose m d E hE using htemp
  have key : ∀ f : _ → ℝ, (∑ i, SymmetricPowerDeduction.Loc.shift (f (c i)) ({((c i).1, (0 : ℝ))} : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))) =
      P.map (fun a => (a.1, f a)) := by
    intro f
    have e1 : (∑ i, SymmetricPowerDeduction.Loc.shift (f (c i)) ({((c i).1, (0 : ℝ))} : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))) =
        (∑ i : Fin L.length, ({L.get i} : Multiset _)).map (fun a => (a.1, f a)) := by
      rw [multiset_map_fintype_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [SymmetricPowerDeduction.Loc.shift, c]
    rw [e1, sum_single_list, Multiset.coe_toList]
  have hsum1 : WeilDeligneDictionary.FinPar σ v U (∑ i, SymmetricPowerDeduction.Loc.shift ((c i).2) ({((c i).1, (0 : ℝ))} : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))) := by
    rw [key (fun a => a.2)]; simpa using hP
  have h1 := ((D.lc k K σ v).1 _ _ V (fun i => (c i).2) (fun i => {((c i).1, (0 : ℝ))}) n U hV).1 hsum1
  have hsum2 : WeilDeligneDictionary.FinPar σ v U (∑ i, SymmetricPowerDeduction.Loc.shift (-(c i).2) ({((c i).1, (0 : ℝ))} : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))) := by
    rw [key (fun a => -a.2), hsym]; exact hP
  have h2 := ((D.lc k K σ v).1 _ _ V (fun i => -(c i).2) (fun i => {((c i).1, (0 : ℝ))}) n U hV).1 hsum2
  let e := (Fintype.equivFin (Σ i, Fin (m i))).symm
  refine ⟨Fintype.card (Σ i, Fin (m i)), fun q => d (e q).1 (e q).2, fun q => E (e q).1 (e q).2,
    fun q => (c (e q).1).2, fun q => ⟨(hE _).1 _, hs _ (hcP _)⟩, ?_, ?_⟩
  · exact isSum_reindex e (isSum_comp2 h1 (fun i => (hE i).2))
  · have h3 := isSum_reindex e (isSum_comp2 h2 (fun i => (hE i).2))
    simpa using h3
end ArtinGaloisProofs.e_small
