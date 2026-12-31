import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PlaceConventions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.HodgeTateWeights
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.DistinctPlaces.Place
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def HodgeTateAtSignedPlaces : Prop := EmbeddingInducesPrime (p := p) → HodgeTateOfPolarised (p := p) → ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → ∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) (at' C r g) τ (ArtinGalois.Data.stepWeights C.b C.κ)

theorem seven_ht : HodgeTateAtSignedPlaces (p := p) := by
  intro hB hH C k _ _ w ι Tw g₁ e t f hG hgood h r hbel g _ hs τ
  obtain ⟨P, hP, hp, hind, hpl, hloc, hpull⟩ := hB C k g
  have H := hH k ι f Tw.l (ArtinGalois.BMid.castRepDimension h r) hgood.mem.1.2.2 hgood.mem.2.1 hbel _ P hP hp hind τ
  have cast : ∀ {m : ℕ} (hm : m = C.N) (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (K : Subgroup (DworkFamily.St.Γ p)) (M : Multiset ℤ),
      DworkFamily.St.HasHodgeTateWeightMultiset K (DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.BMid.castRepDimension hm r)) τ M → DworkFamily.St.HasHodgeTateWeightMultiset K (DworkFamily.St.pullbackToLocalGalois j r) τ M := by
    intro m hm j K M hM; subst hm; exact hM
  have H' := cast h _ _ _ H
  rw [hloc, funext (hpull C.N r), hgood.tw.wtOff _ ?_, ArtinAllFieldsProofs.DistinctPlacesSign.stepWeights_map_neg] at H'
  · exact H'
  · intro v hv hov
    refine ArtinAllFieldsProofs.DistinctPlacesSign.not_mem_Sd hG hgood.tw hs (fun x => ?_) hv
    rw [hov x]
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
    exact iff_of_eq (congrArg (· < 1) (ArtinAllFieldsProofs.DistinctPlacesSign.norm_gal τ _))

end ArtinAllFieldsProofs.EligibleFormCount.Count
