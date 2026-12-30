import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ChebotarevSequences
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.RamifiedPlaces
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinSoluble.Main Filter Topology
open DworkFamily.St (Gal AbsGaloisRat)

theorem ArtinGalois.Fam.F8_cen.cheb_holds : ArtinGalois.Fam.F8_cen.Cheb := by
  unfold ArtinGalois.Fam.F8_cen.Cheb
  intro B D _ _ g
  classical
  set K : LimitField B.p := LimitField.ofField B.p D.K with hKdef
  have hS : IsPrimeSet (K : Subgroup (𝔾 B.p)) (ArtinGalois.Fam.FamilyThroughAnchor.SR D) := ArtinGaloisProofs.F8c_cheb.primeSet D
  obtain ⟨v, s, hb, hs, H⟩ := ArtinGaloisProofs.F8c_cheb.cheb_seq g.1 (Cheb.countable_unramOutside hS) (ArtinGaloisProofs.F8c_cheb.bd D)
  have hram1 : g.1⁻¹ * ofSeq B.p s ∈ ramKer (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) (ArtinGalois.Fam.FamilyThroughAnchor.SR D) := by
    refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) (ArtinGalois.Fam.FamilyThroughAnchor.SR D)⟩).ge
      (Subgroup.mem_sInf.2 fun U hU => ?_)
    obtain ⟨M, hM, -, h⟩ := H ⟨U, hU.1⟩ (fun w hw => (I_le_ramKer _ hw).trans hU.2)
    exact hM (by simpa using inv_mem h)
  obtain ⟨M, hM, hI, h⟩ := H K (fun _ _ => inf_le_right)
  have hK : g.1⁻¹ * ofSeq B.p s ∈ K := hM (by simpa using inv_mem h)
  have hIK : (Place.ofSeq B.p v).I ≤ K := hI.trans hM
  have hφ := Place.isFrobQ_ofSeq (p := B.p) hs
  rw [← Place.isFrob_top] at hφ
  have hD : (Place.ofSeq B.p v).Split ⊤ K :=
    Place.IsFrob.D_le (K := ⊤) hφ K.isClosed (inf_le_left.trans hIK) ((Cheb.mem_iff_of_near hK).1 g.2)
  have hφK : (Place.ofSeq B.p v).IsFrob K (ofSeq B.p s) := (hD.isFrob_iff le_top).2 hφ
  obtain ⟨ψ, hψ1, hψ2⟩ := Z.IsFieldSeq.exists_frob (L := K) (ArtinGaloisProofs.F8c_cheb.fieldSeq D) v
  have hI' := Subgroup.mem_inf.1 (hφK.isFrob_iff.1 hψ2)
  have hram2 : (ofSeq B.p s)⁻¹ * ofSeq B.p ψ ∈ ramKer (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) (ArtinGalois.Fam.FamilyThroughAnchor.SR D) :=
    I_le_ramKer _ (ArtinGaloisProofs.F8c_cheb.ofSeq_notMem_of_lt_residueChar D hb) (Subgroup.mem_inf.2 ⟨hI'.1, hI'.2⟩)
  let f : ℕ → AbsGaloisRat := fun n => if Z.IsFrob (Gal D.K) (v n) (ψ n) then (ψ n)⁻¹ else
    (FrobeniusInertiaGalois₂.exists_frob D.K (v n).ideal).choose
  have hf : ∀ n, DworkFamily.St.IsFrob D.K (v n).ideal (f n) := fun n => by
    by_cases h : Z.IsFrob (Gal D.K) (v n) (ψ n)
    · simp only [f, if_pos h]; exact ArtinGaloisProofs.F8c_cheb.isFrob_inv_of_isFrob D h
    · simp only [f, if_neg h]; exact (FrobeniusInertiaGalois₂.exists_frob D.K (v n).ideal).choose_spec
  have hfs : ofSeq B.p (fun n => (f n)⁻¹) = ofSeq B.p ψ :=
    ofSeq_congr (hψ1.mono fun n h => by simp [f, h])
  refine ⟨fun n => LayerFamilies.pl D.K (v n), fun n => (v n).ideal, f, ⟨ofSeq B.p ψ, hψ2.1⟩,
    ArtinGaloisProofs.F8c_cheb.off D hb, fun n => ⟨⟨inferInstance, rfl⟩, hf n⟩, hfs.symm, ?_⟩
  simpa [mul_assoc] using mul_mem hram1 hram2
