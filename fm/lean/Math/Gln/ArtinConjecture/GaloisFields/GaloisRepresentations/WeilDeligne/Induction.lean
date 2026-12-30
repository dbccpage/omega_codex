import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGalois.EL
open ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity Matrix

theorem weilRepThirdReduction_holds : NWDc := by
  intro hLLC hWDa x k n y e d U V hInd
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  choose M' hM' using fun i => WeilDeligneDictionary.exists_model_extension x (y i) (e i) M
  have hpar := (WeilDeligneDictionary.Fin1.pInd x M (Fin k) y e M' (fun _ => 1) hM' d n U V).1 hInd
  obtain ⟨hn, j, hs, hjj⟩ := hInd
  let ι : ∀ i, (y i).W →* x.W := fun i => iota (e i)
  haveI fin : ∀ i, Finite (x.W ⧸ (ι i).range) := fun i => by
    haveI : (ι i).range.FiniteIndex := ⟨by rw [index_eq (hM' i)]; exact deg_ne (hM' i)⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  letI : ∀ i, Fintype (x.W ⧸ (ι i).range) := fun i => Fintype.ofFinite _
  have hcard : ∀ i, Fintype.card (x.W ⧸ (ι i).range) = (e i).deg := fun i => by
    rw [← Nat.card_eq_fintype_card]
    exact index_eq (hM' i)
  have hj : ∀ i l, V.ρ (ι i l) * j i = j i * (U i).ρ l := fun i l => (hjj i).2 l _ (iota_im (e i) l)
  have hn' : n = ∑ i, Fintype.card (x.W ⧸ (ι i).range) * d := by simp only [hcard]; exact hn
  refine ⟨fun m X Y hY => ?_, ?_, fun Φ Ψ s hΦ hΨ => ?_⟩
  · choose Xi hXi using hY
    have hc : ∀ i w', (Y i).ρ w' * (Xi i).val = (Xi i).val * (X.ρ.comp (ι i)) w' :=
      fun i w' => (hXi i).2 w' _ (iota_im (e i) w')
    have e1 : ∀ i, hom (U i) (Y i) = Module.finrank ℂ (MatrixIntertwiners (U i).ρ (X.ρ.comp (ι i))) :=
      fun i => finrank_matrixIntertwiners_congr_right (U i).ρ (Y i).ρ _ (Xi i) (hc i)
    have e2 : ∀ i, hom (Y i) (U i) = Module.finrank ℂ (MatrixIntertwiners (X.ρ.comp (ι i)) (U i).ρ) :=
      fun i => (finrank_matrixIntertwiners_eq_of_conj_left (Y i).ρ (X.ρ.comp (ι i)) (U i).ρ (Xi i) (hc i)).symm
    have sym1 : hom V X = hom X V := ((hWDa x).2.2.1 n m V X).1
    have sym2 : ∀ i, hom (U i) (Y i) = hom (Y i) (U i) := fun i => ((hWDa (y i)).2.2.1 d m (U i) (Y i)).1
    have le1 := frob_le (ι := ι) (ρ := V.ρ) (σ := fun i => (U i).ρ) (j := j) X.ρ hj hs hn'
    have le2 := frob_ge (ι := ι) (ρ := V.ρ) (σ := fun i => (U i).ρ) (j := j) X.ρ hj hs
    have hVX : hom V X = Module.finrank ℂ (MatrixIntertwiners V.ρ X.ρ) := rfl
    have hXV : hom X V = Module.finrank ℂ (MatrixIntertwiners X.ρ V.ρ) := rfl
    refine le_antisymm ?_ ?_
    · calc hom V X = hom X V := sym1
        _ ≤ ∑ i, Module.finrank ℂ (MatrixIntertwiners (X.ρ.comp (ι i)) (U i).ρ) := hXV ▸ le2
        _ = ∑ i, hom (U i) (Y i) := Finset.sum_congr rfl fun i _ => by rw [sym2, e2]
    · calc ∑ i, hom (U i) (Y i) = ∑ i, Module.finrank ℂ (MatrixIntertwiners (U i).ρ (X.ρ.comp (ι i))) :=
            Finset.sum_congr rfl fun i _ => e1 i
        _ ≤ hom V X := hVX ▸ le1
  · have hI : ∀ i (l : (y i).W), ι i l ∈ (weilGroupDegree₂ x).ker ↔ l ∈ (weilGroupDegree₂ (y i)).ker := by
      intro i l
      obtain ⟨f, f0, hf⟩ := deg_iota (hM' i)
      rw [mem_ker_weilGroupDegree, mem_ker_weilGroupDegree]
      show LocalCorrespondence.LF.deg (iota (e i) l) = 0 ↔ _
      rw [hf]
      simp [f0.ne']
    have key : (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ g ∈ (weilGroupDegree₂ x).ker, V.ρ g *ᵥ v = v) ↔
        ∃ i, ∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ l ∈ (weilGroupDegree₂ (y i)).ker, (U i).ρ l *ᵥ u = u :=
      ⟨inv_fwd (hj := hj) (hs := hs) (hn := hn') (I := (weilGroupDegree₂ x).ker) (IL := fun i => (weilGroupDegree₂ (y i)).ker)
          (hI := hI) (hinj := fun i => iota_inj (e i)),
        exists_invariant_of_inducing_invariant (hj := hj) (hs := hs) (hn := hn') (I := (weilGroupDegree₂ x).ker) (IL := fun i => (weilGroupDegree₂ (y i)).ker) (hI := hI)⟩
    rw [inv_bot_iff, key, not_exists]
    exact forall_congr' fun i => (inv_bot_iff (U i)).symm
  · rw [WeilDeligneDictionary.Fin1.pLE x M n V Φ s hΦ, hpar, SymmetricPowerDeduction.Loc.parameterLFactorInv_sum₂]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [WeilDeligneDictionary.Fin1.pLE (y i) (M' i) d (U i) (Ψ i) s (hΨ i)]
    exact WeilDeligneTheory.parameterLFactorInv_induceParameter WeilDeligneTheory.weil (WeilDeligneDictionary.ExtensionDegreeIndex.point_over_of_model_over (hM' i)) _ s
end ArtinGalois.EL
