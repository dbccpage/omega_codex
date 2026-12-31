import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.KernelElement
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.AuxiliaryField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem l4a {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k) (hp : p < C.N)
    (hw : 2 * (p ^ 2 - 1) ∣ w) (V : PadicHodge.LRep p C.N) (g : 𝔾 p) (hg : g ∈ C.B.LimitFieldOfE) (hm : C.Moves g)
    (hv : LocalEligibilityConditions C k w V g) (hd : DetUnr C k V g) :
    ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ KPlain 𝒦 ∧ IsCrys 𝒦 (hodge C w) V := by
  obtain ⟨rW, hW, s, hs, h0, hσ, he, h1⟩ := exists_inertia_mem_ker_weilDeligne hk hp V g hg hm hv hd
  exact exists_field_isCrys_of_weilDeligne hk hp V g hg hm hv rW hW s hs h0 hσ he h1

end ArtinAllFieldsProofs.EligibleFormCount
