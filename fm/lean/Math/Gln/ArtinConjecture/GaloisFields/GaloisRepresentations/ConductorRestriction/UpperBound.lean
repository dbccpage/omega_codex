import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorRestrictionUpper
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.ConductorExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.ProjectionFormula
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.EpsilonInductivity
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
set_option autoImplicit false
open NumberField LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.condResUp2

theorem local_bound (hLLC : LocalCorrespondence.LLC) (hCs : WeilDeligneDictionary.Conductors) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LF} (j : Ext x y)
    {ei fi : ℕ} (hdeg : j.deg = ei * fi) (hq : y.q = x.q ^ fi) {n : ℕ} (V : WD x n) (U : WD y n)
    (hV : V.N = 0) (hU : U.N = 0) (hres : WD.IsRes j V U) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ ei * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  have hC : WeilDeligneDictionary.Conductor ε := (hCs.2.2 a ε r hL).1
  have hS : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  have hLev : WeilDeligneDictionary.LevelEx := hCs.2.1
  have hA : ArtinGalois.EL.WDa := ArtinGaloisProofs.WeilDeligneDecomposition.main
  have hB : ArtinGalois.EL.WDb := ArtinGalois.EL.weilRepSecondReduction_holds hLLC hA
  have hWc : ArtinGalois.EL.WDc := ArtinGalois.EL.weilRepThirdReduction_holds hLLC hA
  have hf0 : 0 < fi := by
    rcases Nat.eq_zero_or_pos fi with h | h
    · have h1 := ArtinGaloisProofs.BoundedConductorFiniteness₂.q_gt_one y
      rw [hq, h, pow_zero] at h1
      omega
    · exact h
  obtain ⟨fV, cV⟩ := cond_ex hC hS hLev V
  obtain ⟨fU, cU⟩ := cond_ex hC hS hLev U
  rw [conductorExponent_eq_of_isCond hC hS cV]
  refine (conductorExponent_le_of_isCond hC cU).trans ?_
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  have hd0 := great_zero D (lev_zero D hD)
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hS j D
  obtain ⟨d', hd'⟩ := hLev y D'
  have oI : WeilDeligneDictionary.OneClass (n := j.deg * 1) fun I => WD.IsInd (fun _ : Unit => j) (fun _ => triv y 1) I :=
    (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => y) (fun _ => j) 1 (fun _ => triv y 1)
  have oF : WeilDeligneDictionary.OneClass (n := j.deg * n) fun F => WD.IsInd (fun _ : Unit => j) (fun _ => U) F :=
    (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => y) (fun _ => j) n (fun _ => U)
  have oF' : WeilDeligneDictionary.OneClass (n := j.deg * n) fun F => WD.IsInd (fun _ : Unit => j) (fun _ => triv y n) F :=
    (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => y) (fun _ => j) n (fun _ => triv y n)
  obtain ⟨I, hI⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass oI
  obtain ⟨F, hF⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass oF
  obtain ⟨F', hF'⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass oF'
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 n (j.deg * 1) V I)
  obtain ⟨T', hT'⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass ((WeilDeligneDictionary.ops x).2.1 n (j.deg * 1) (triv x n) I)
  have hoE : (triv y 1).tr = 1 := by rw [triv_tr]; funext w; simp
  have hIN : I.N = 0 := ind_N hI rfl
  have hTN : T.N = 0 := tensor_monodromy_eq_zero hT hV hIN
  have hFT : F.tr = T.tr := by
    refine (hA x).2.2.2.2 _ _ F T fun l X _ => ?_
    obtain ⟨RX, hRX⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.1 y j l X)
    rw [ArtinGaloisProofs.BoundedConductorFiniteness₂.frob hWc j U F hF X RX hRX,
      ArtinGaloisProofs.BoundedConductorFiniteness₂.proj hLLC hA hB hWc j (triv y 1) hoE I hI V T
        (by rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT, mul_comm]) X U hres RX hRX]
  have hFT' : F'.tr = T'.tr := by
    refine (hA x).2.2.2.2 _ _ F' T' fun l X _ => ?_
    obtain ⟨RX, hRX⟩ := ArtinGaloisProofs.BoundedConductorFiniteness₂.exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.1 y j l X)
    rw [ArtinGaloisProofs.BoundedConductorFiniteness₂.frob hWc j (triv y n) F' hF' X RX hRX,
      ArtinGaloisProofs.BoundedConductorFiniteness₂.proj hLLC hA hB hWc j (triv y 1) hoE I hI (triv x n) T'
        (by rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT', mul_comm]) X (triv y n) (res_triv j n) RX hRX]
  have hT'sum : T'.tr = ∑ _i : Fin n, I.tr := by
    rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor hT', triv_tr]
    funext w
    simp [Finset.sum_apply]
  obtain ⟨fT, cT⟩ := cond_ex hC hS hLev T
  obtain ⟨fI, cI⟩ := cond_ex hC hS hLev I
  have gF := ArtinGaloisProofs.BoundedConductorFiniteness₂.epsilon_exponent_congr hFT.symm (epsilon_trace_of_monodromy_eq_zero hC hS D hd0 T hTN cT)
  have gI := epsilon_trace_of_monodromy_eq_zero hC hS D hd0 I hIN cI
  have gF' := ArtinGaloisProofs.BoundedConductorFiniteness₂.epsilon_exponent_congr hFT'.symm
    (ArtinGaloisProofs.BoundedConductorFiniteness₂.epsilon_exponent_sum hL D (fun _ : Fin n => I) T' hT'sum _ fun _ => gI)
  have gU := epsilon_trace_of_monodromy_eq_zero hC hS D' hd' U hU cU
  have g1 := epsilon_trace_of_monodromy_eq_zero hC hS D' hd' (triv y n) rfl ((hCs.1 y n (triv y n)).2 (triv_unr y n))
  have key := ArtinGaloisProofs.BoundedConductorFiniteness₂.G_ind hL j hq D D' hD' U (triv y n) F F' hF hF' gF gF' gU g1
  have hten := conductor_tensor_le_of_no_monodromy hL.1 Φ hΦ hT hV hIN cV cI cT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_zero, add_zero,
    nsmul_eq_mul] at key
  have key' : (fT : ℤ) = n * fI + fi * fU := by push_cast at key; linarith
  have hq' : (fT : ℚ) = n * fI + fi * fU := by exact_mod_cast key'
  rw [hdeg] at hten
  push_cast at hten
  have h2 : ((fi * fU : ℕ) : ℚ) ≤ ((fi * (ei * fV) : ℕ) : ℚ) := by push_cast; nlinarith [hten, hq']
  have h3 : fi * fU ≤ fi * (ei * fV) := by exact_mod_cast h2
  exact Nat.le_of_mul_le_mul_left h3 hf0

end ArtinGaloisProofs.condResUp2

theorem ArtinGalois.RestrictionConductorUpper.condResUpL_holds : ArtinGalois.RestrictionConductorUpper.CondResUpL := by
  unfold ArtinGalois.RestrictionConductorUpper.CondResUpL ArtinGalois.TopFieldSupport.CondResUp
  intro hLLC hCs a ε r hL k K'' _ _ h u j hj
  let _ := ArtinGalois.alg h
  refine ⟨0, fun n V U hV hU hres => ?_⟩
  obtain ⟨hdeg, hq⟩ := ArtinGaloisProofs.e_deg.deg_eq u j hj
  have hres' : LocalCorrespondence.WD.IsRes j V U := by
    obtain ⟨X, hX⟩ := hres
    exact ⟨X, by rw [hU, hV]; simp, hX⟩
  have := ArtinGaloisProofs.condResUp2.local_bound hLLC hCs hL j hdeg hq V U hV hU hres'
  simpa using this
