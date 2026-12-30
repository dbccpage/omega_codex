import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CrystallineField.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_field_isCrys_of_weilDeligne {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k) (hp : p < C.N)
    (V : PadicHodge.LRep p C.N) (g : 𝔾 p) (hg : g ∈ C.B.LimitFieldOfE) (hm : C.Moves g) (hv : LocalEligibilityConditions C k w V g) (rW : PadicHodge.Γ p → Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p))
    (hW : PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0) (s : PadicHodge.Γ p) (hs : s ∈ localGaloisGroupAt C k g) (h0 : PadicHodge.Deg s 0 0)
    (hσ : PadicHodge.σF s (PadicHodge.pb p) = PadicHodge.pb p) (he : ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1) (h1 : rW s = 1) :
    ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ KPlain 𝒦 ∧ IsCrys 𝒦 (hodge C w) V := by
  exact ArtinAllFieldsProofs.CrystallineFixedField.field hk V g hv.pcrys rW hW s hs h0 hσ he h1

end ArtinAllFieldsProofs.EligibleFormCount
