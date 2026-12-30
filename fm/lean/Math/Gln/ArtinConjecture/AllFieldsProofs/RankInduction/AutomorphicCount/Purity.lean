import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.Purity.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e4a {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (ι : PadicAlgCl p ≃+* ℂ) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (r r₂ : DworkFamily.St.Rep p C.N)
    (hM : Tw.Member e t f) (hL : Linked C k w ι f r) (hT : Twisted C k w r r₂) : Pure ι k r₂ := by
  intro P hP hp g hg a ha
  obtain ⟨χ, A, m, hm, hχ, htw⟩ := hT.tw
  rw [htw g hg.1] at ha
  refine ArtinAllFieldsProofs.PolarisedPurity.twist_pure ι hm (hχ g hg.1) A _ (fun x hx => ?_) a ha
  rw [← ArtinAllFieldsProofs.PolarisedPurity.charpoly_castRep hL.rank r g] at hx
  exact ArtinAllFieldsProofs.PolarisedPurity.belongs_pure hL.pol hL.bel hL.unr hP hp hg x hx

end ArtinAllFieldsProofs.EligibleFormCount
