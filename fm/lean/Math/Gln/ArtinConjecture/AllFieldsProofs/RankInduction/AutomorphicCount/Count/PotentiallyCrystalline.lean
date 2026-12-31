import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PlaceConventions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.HodgeTateWeights
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.SupercuspidalCrystalline.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def PotentiallyCrystallineAtPlace : Prop := EmbeddingInducesPrime (p := p) → HodgeTateOfPolarised (p := p) → ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ∃ 𝒦 : PField p, IsGaloisTower₂ (C.B.fld (LimitField.ofField p k) g₁) 𝒦 ∧ IsCrys 𝒦 (hodge C w) (at' C r g₁)

theorem v1_crys : PotentiallyCrystallineAtPlace (p := p) := by
  intro hbr hht C k _ _ w ι Tw g₁ e t f _ hG h r hbel
  obtain ⟨P, hP, hp, hj, hpl, hloc, hpull⟩ := hbr C k g₁
  set j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p := C.B.j.comp (toAbsoluteGalois p g₁).toAlgHom.toRingHom with hjd
  let v : RamanujanSelberg.Pl k := RegularReciprocity.WeilDeligneComparison₂.placeUnder₃ P hP
  have hv : v.asIdeal = P.under (𝓞 k) := rfl
  have hvp : IsPlaceInducedBy C k g₁ v := (hpl v).2 hv
  have hsd : v ∈ Tw.Sd := (hG.tw.sd v).2 (Or.inl hvp)
  obtain ⟨rW, hW⟩ := ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.cast_pull h r j (Q := fun V => ∃ rW, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j k P) V rW 0)
    (ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.wd_zero ι hbel (hG.sc v hsd) hP hv hp hj)
  have hev : DworkFamily.St.pullbackToLocalGalois j r = at' C r g₁ := funext (hpull C.N r)
  rw [hloc, hev] at hW
  have hT : ∀ γ : PadicAbsoluteGaloisGroup₂ p, PadicHodge.HasHT (localGaloisGroupAt C k g₁) (at' C r g₁) γ (Finset.univ.val.map (hodge C w γ)) := fun γ => by
    have hH := ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.cast_pull h r j (Q := fun V => DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j k P) V γ _)
      (hht k ι f Tw.l _ hG.mem.1.2.2 hG.mem.2.1 hbel j P hP hp hj γ)
    rw [hloc, hev] at hH
    rw [hG.tw.wt1 _ v γ hvp (fun x => ?_) (fun x => ι.symm_apply_apply _)] at hH
    · have hm : (localEmbeddingWeights C w γ).map Neg.neg = Finset.univ.val.map (hodge C w γ) := by
        rw [localEmbeddingWeights, Multiset.map_map]; exact congrArg (fun F => Multiset.map F _) (funext fun i => neg_neg _)
      rw [hm] at hH
      exact hH
    · refine (hvp x).trans ?_
      simp [ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.gal_norm, hjd]
  obtain ⟨K', hl, hle, hc⟩ := ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.exists_tower_crystalline_of_monodromy_zero hW
  exact ⟨K', hl, hc, ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing.ht_res hW.1 hc.1.1 hle hT fun γ => by simp⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
