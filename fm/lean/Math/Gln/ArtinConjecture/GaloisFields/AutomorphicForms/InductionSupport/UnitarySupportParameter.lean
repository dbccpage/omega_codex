import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
open NumberField Matrix DworkFamily.St
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq_of_rIso class_reindex iso_of_class_eq₂ dm_class_eq_card good_cl supp dm)
open BaseChangeAndInduction (Chr ch)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ irred_of)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem ess_zero_of_unitary_rankOne {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) (hu : ∀ w, ‖sc V w‖ = 1) : V.IsEssentiallyDiscreteParameter 0 := by
  refine ⟨⟨1, 0, V, ⟨one_pos, fun S _ => ?_⟩, by norm_num, 1, ?_, fun w => ?_⟩, fun w => ?_⟩
  · rcases eq_or_ne S ⊥ with h | h
    · exact Or.inl h
    · obtain ⟨a, ha, h0⟩ := S.ne_bot_iff.1 h
      refine Or.inr (eq_top_iff.2 fun b _ => ?_)
      have h00 : a 0 ≠ 0 := fun q => h0 (funext fun i => by rw [Subsingleton.elim i 0, q]; rfl)
      have : b = (b 0 / a 0) • a := funext fun i => by rw [Subsingleton.elim i 0]; simp [h00]
      rw [this]; exact S.smul_mem _ ha
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 0))
    intro b _; exact ⟨b, by simp⟩
  · simp [LocalCorrespondence.LF.nrm]
  · rw [Matrix.det_unique]
    simpa [LocalCorrespondence.LF.nrm, sc] using hu w

theorem lang_supp {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n : ℕ} (hn : 0 < n) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (μ : Fin n → Chr (WeilDeligneTheory.ptV k v)) (σ : Fin n → LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1)
    (hc : ∀ i, Continuous (μ i)) (hu : ∀ i z, ‖(μ i z : ℂ)‖ = 1)
    (hσ : ∀ i, cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ (σ i)) = ch (μ i)) (hsc : ∀ i w, sc (r _ 1 (σ i)) w = μ i (a _ w))
    (hs : supp (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i)) :
    LocalCorrespondence.WD.IsSum (fun i => r _ 1 (σ i)) 0 (r _ n τ) := by
  have g : (underlyingRep₂ τ).Good := ⟨τ.smooth, irred_of τ⟩
  obtain ⟨M, hM, hEL⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) (by rw [dm_class_eq_card g]; simpa using hn)
  have hMs : (M : Multiset (Cl (WeilDeligneTheory.ptV k v))) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i) :=
    (hEL.sq.supp_eq_of_subquotient_supercuspidal hM).symm.trans hs
  have hmem : ∀ c ∈ M, ∃ i, c = ch (μ i) := fun c hc => by
    have : c ∈ (M : Multiset (Cl (WeilDeligneTheory.ptV k v))) := hc
    rw [hMs] at this
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
    exact ⟨i, rfl⟩
  have hnx : ∀ c ∈ M, LocalHarmonicAnalysis.GeometricLemma.nx c = 0 := fun c hm => by
    obtain ⟨i, rfl⟩ := hmem c hm
    exact AutomorphicTensorProduct.ex_uniq (by rw [BaseChangeAndInduction.dim_charClass (hc i)]; exact one_pos) (AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (BaseChangeAndInduction.cuspidal_charClass (hc i)))
      ((AutomorphicTensorProduct.hasCentralExponent_char_zero_iff (hc i)).2 (hu i))
  have hIr : LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct M := by
    have e : (M.map fun c => (c, 0)).map AutomorphicTensorProduct.qs = M := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id M]
      exact List.map_congr_left fun c hc => AutomorphicTensorProduct.segmentClass_zero (hM c hc)
    rw [← e]
    refine AutomorphicTensorProduct.ir_map_qs_of_unlinked (fun p hp => ?_) fun p hp q hq => ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
      exact hM c hc
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hq)
      exact AutomorphicTensorProduct.not_linked_of_abs_centre_sub_lt_one (hM c hc) (hM d hd) (by simp [hnx c hc, hnx d hd])
  obtain ⟨n', ρ, β, π, gρ, eρ, ⟨gπ, eπ⟩, q⟩ := (hIr.sq hEL.sq).2
  obtain rfl : n' = n := by
    have := congrArg dm eρ
    rw [dm_class_eq_card gρ, dm_class_eq_card g] at this
    simpa using this
  have q' : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π 0) (underlyingRep₂ τ) := AutomorphicRepresentationsGL.Lc.quo_iso q (iso_of_class_eq₂ gρ g eρ)
  have hms : ((Finset.univ : Finset (Fin β.r)).val.map fun i => cl (π i)) =
      (Finset.univ : Finset (Fin n')).val.map fun i => ch (μ i) := by
    rw [Fin.univ_val_map, eπ, hMs]
  have hf : ∀ c, Nonempty ({i // cl (π i) = c} ≃ {i // ch (μ i) = c}) := fun c => ⟨Fintype.equivOfCardEq <| by
    have := congrArg (Multiset.count c) hms
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    convert this using 2 <;> exact Multiset.filter_congr fun _ _ => eq_comm⟩
  let F : Fin β.r ≃ Fin n' := Equiv.ofFiberEquiv fun c => (hf c).some
  have hF : ∀ i, cl (π i) = ch (μ (F i)) := fun i => (Equiv.ofFiberEquiv_map (fun c => (hf c).some) i).symm
  have g1 : ∀ i, (underlyingRep₂ (σ (F i))).Good := fun i => ⟨(σ (F i)).smooth, irred_of _⟩
  have hB : ∀ i, Nonempty (β.B i ≃ Fin 1) := fun i => ⟨Fintype.equivOfCardEq <| by
    rw [← dm_class_eq_card (gπ i), hF, BaseChangeAndInduction.dim_charClass (hc _), Fintype.card_fin]⟩
  have hq : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (hB i).some (LocalCorrespondence.Irr.rp (σ (F i)))) 0) (LocalCorrespondence.Irr.rp τ) :=
    AutomorphicRepresentationsGL.ZelevinskyClassification.quo_congr (fun i => iso_of_class_eq₂ (gπ i) (AutomorphicRepresentationsGL.Lc.good_reidx _ (g1 i)) (by
      rw [hF, ← hσ]; exact (class_reindex (hB i).some (g1 i)).symm)) q'
  have hQ : LocalCorrespondence.IsQuotientOfInduced (fun i => σ (F i)) 0 τ := LocalCorrespondence.blocksToQuotient_holds _ _ β (fun _ => 1) (fun i => σ (F i)) (fun i => (hB i).some) 0 τ hq
  have hlang := hL.2.2.lang _ n' β.r (fun _ => 1) (fun i => σ (F i)) 0 τ antitone_const
    (fun i => ess_zero_of_unitary_rankOne _ fun w => by rw [hsc]; exact hu _ _) hQ
  exact isSum_of_reindex (U := fun i => r _ 1 (σ i)) F hlang

end ArtinGaloisProofs.l3b
