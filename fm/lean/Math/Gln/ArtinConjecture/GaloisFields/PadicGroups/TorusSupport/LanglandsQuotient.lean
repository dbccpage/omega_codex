import Gln.ArtinConjecture.GaloisFields.PadicGroups.TorusSupport.CharacterExponents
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
namespace ArtinGaloisProofs.TorusCuspidalSupport
open ArtinGaloisProofs.l3b

theorem lang_sorted {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n : ℕ} (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (μ : Fin n → Chr (WeilDeligneTheory.ptV k v)) (σ : Fin n → LocalCorrespondence.Irr (LocalCorrespondence.lf v) 1)
    (hc : ∀ i, Continuous (μ i)) (t : Fin n → ℝ) (ht : ∀ i z, ‖(μ i z : ℂ)‖ = ‖(z : (WeilDeligneTheory.ptV k v).K)‖ ^ t i)
    (hσ : ∀ i, cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ (σ i)) = ch (μ i)) (hsc : ∀ i w, sc (r _ 1 (σ i)) w = μ i (a _ w))
    (L : List (Cl (WeilDeligneTheory.ptV k v))) (hs : L.Pairwise fun a b => LocalHarmonicAnalysis.ClassTwistDual.ex b ≤ LocalHarmonicAnalysis.ClassTwistDual.ex a)
    (hLm : (L : Multiset (Cl (WeilDeligneTheory.ptV k v))) = (Finset.univ : Finset (Fin n)).val.map fun i => ch (μ i))
    (hQ : LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (cl (x := WeilDeligneTheory.ptV k v) (underlyingRep₂ τ)) L) :
    LocalCorrespondence.WD.IsSum (fun i => r _ 1 (σ i)) 0 (r _ n τ) := by
  have g : (underlyingRep₂ τ).Good := ⟨τ.smooth, irred_of τ⟩
  obtain ⟨n', ρ, β, π, gρ, eρ, ⟨gπ, eπ⟩, q⟩ := hQ
  obtain rfl : n' = n := by
    have := congrArg dm eρ
    rw [dm_class_eq_card gρ, dm_class_eq_card g] at this
    simpa using this
  have q' : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π 0) (underlyingRep₂ τ) := AutomorphicRepresentationsGL.Lc.quo_iso q (iso_of_class_eq₂ gρ g eρ)
  have hms : ((Finset.univ : Finset (Fin β.r)).val.map fun i => cl (π i)) =
      (Finset.univ : Finset (Fin n')).val.map fun i => ch (μ i) := by
    rw [Fin.univ_val_map, eπ, hLm]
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
  have hs' := hs
  rw [← eπ, List.pairwise_ofFn] at hs'
  have anti : Antitone fun i => t (F i) := fun i j hij => by
    rcases hij.lt_or_eq with h | h
    · have := hs' h
      rw [hF, hF, exponent_character_of_norm_eq (hc _) (ht _), exponent_character_of_norm_eq (hc _) (ht _)] at this
      exact this
    · rw [h]
  have hlang := hL.2.2.lang _ n' β.r (fun _ => 1) (fun i => σ (F i)) (fun i => t (F i)) τ anti
    (fun i => ess_t a hL.1 _ (t (F i)) fun w => by rw [hsc, ht]) hQ
  exact isSum_of_reindex (U := fun i => r _ 1 (σ i)) F hlang

end ArtinGaloisProofs.TorusCuspidalSupport
