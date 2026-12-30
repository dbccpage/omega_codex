import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.FieldTower
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.NumberFieldRealization
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Chain
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Restriction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.FamilyOverDomain
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.FamilyPullback
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem bridge (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p) (hK : Plain 𝒦)
    (hM : IsPlainTowerUnion 𝒦 π x M) (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) (hm : ∀ γ, Function.Injective (m γ)) (V V' : PadicHodge.LRep p (n + 1))
    (hV : IsCrys 𝒦 m V) (hV' : IsCrys 𝒦 m V') (lV : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val))
    (lV' : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V' s).val)) (hR : ConnectsWithin M V V') :
    ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ Connects 𝒦' m V V' := by
  obtain ⟨𝒦', hT, hP, -, hRel⟩ := KisinComponentConnection.fields 𝒦 π x M hK hM V V' hR
  have key : ∀ {a b : PField p}, IsGaloisTower₂ a b → a ≤ b := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact le_trans ih h.1
  have hKK : 𝒦 ≤ 𝒦' := key hT
  have hsub : 𝒦'.fixingSubgroup ≤ 𝒦.fixingSubgroup := fun s hs =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs y (hKK hy)
  have rV : KisinComponentConnection.ResOn 𝒦'.fixingSubgroup V := fun g hg i j => lV.res ⟨g, hsub hg⟩ i j
  have rV' : KisinComponentConnection.ResOn 𝒦'.fixingSubgroup V' := fun g hg i j => lV'.res ⟨g, hsub hg⟩ i j
  obtain ⟨k, P, j, hRz⟩ := KisinComponentConnection.realise 𝒦' hP.fd
  obtain ⟨σ, hC, -⟩ := KisinComponentConnection.carry 𝒦' k P j hRz V rV
  obtain ⟨σ', hC', -⟩ := KisinComponentConnection.carry 𝒦' k P j hRz V' rV'
  obtain ⟨hV1, hdR⟩ := KisinComponentConnection.restrict 𝒦 𝒦' hKK hP.fd m V hV
  have hC2 := KisinComponentConnection.chain 𝒦' k P j hRz (fun γ => Finset.univ.val.map (m γ))
    (fun γ => (Multiset.nodup_map_iff_of_injective (hm γ)).2 Finset.univ.nodup) V V' σ σ' hC hC'
    ⟨hV1.1, hdR, hV1.2⟩ rV rV' hRel
  exact ⟨𝒦', hT, hP, KisinComponentConnection.dom_b 𝒦' k P j hRz m V V' σ σ' hC hC' hV1 (KisinComponentConnection.dom_a k P hRz.at' σ σ' hC2)⟩

end ArtinAllFieldsProofs.PotentialDiagonalisability
