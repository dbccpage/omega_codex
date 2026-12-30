import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.CommonComponent
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SupercuspidalDual
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount ArtinGalois.AutomorphicHeckeAnalysis.MemK2

section keys
open ArtinGalois.EllipticWhittakerLocal
def TowerComponentsTempered : Prop := Pre → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k) (n e : ℕ)
  (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ), Tw.N = 2 * n + 1 →
  Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ∀ w ∈ Tw.S, ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1),
  ArtinGalois.Aut.Loc w φ σ → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) (2 * n + 1) σ).IsTemperedParameter

def KTwDual : Prop := LocalCorrespondence.LLC → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ σ' τ τ' : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ →
  σ.IsDetCharacterTwist χ σ' → σ.IsDual τ → σ'.IsDual τ' → τ.IsDetCharacterTwist χ⁻¹ τ'
end keys

def Good {x : LocalCorrespondence.LF} {m : ℕ} (σ : LocalCorrespondence.Irr x m) : Prop :=
  σ.SC ∧ σ.Generic ∧ (∃ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r x m σ).IsTemperedParameter

variable {k : Fld} [NumberField k] [IsCMField k]

theorem good_of (hT : TowerComponentsTempered) (pre : Pre) (hk : BaseField k) {Tw : Tower2 k} {n e : ℕ} (hN : Tw.N = 2 * n + 1)
    {t : Tw.Dat} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {hφ : RamanujanSelberg.IsCuspForm φ}
    (hm : Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)} (hl : ArtinGalois.Aut.Loc w φ σ) : Good σ := by
  obtain ⟨hIn, tr, hMS, hNP, hOne, hsl, hE1, hEP, sphericalCuspFormTranslate_holds, hSCF⟩ := pre
  exact ⟨sc_s tr sphericalCuspFormTranslate_holds hsl hE1 hm hw hl, loc_gen tr _ (member_sph hm) hl, exists_unitary_centralCharacter_of_localComponent ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ w σ hl,
    hT ⟨hIn, tr, hMS, hNP, hOne, hsl, hE1, hEP, sphericalCuspFormTranslate_holds, hSCF⟩ k hk Tw n e t φ hφ hN hm w hw σ hl⟩

theorem fam_sigma (hT : TowerComponentsTempered) (pre : Pre) (hk : BaseField k) {Tw : Tower2 k} {n : ℕ} (hN : Tw.N = 2 * n + 1)
    {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S) (i : ArtinGalois.PW.Fam Tw) :
    ∃ (σ₁ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)) (t0 : Tw.Dat) (φ0 : RamanujanSelberg.G k (2 * n + 1) → ℂ) (c0 : RamanujanSelberg.IsCuspForm φ0),
      Tw.Member i.1 t0 ⟨2 * n + 1, Nat.succ_pos _, φ0, c0⟩ ∧ ArtinGalois.Aut.Loc w φ0 σ₁ ∧ Good σ₁ ∧
      ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
        ArtinGalois.Aut.Loc w φ σ₁ := by
  have tr : Tree := pre.2.1
  obtain ⟨t0, ht0, hFeq⟩ := i.2.2
  obtain ⟨⟨n0, p0, φ0, c0⟩, hm0⟩ := ht0
  have hn0 : n0 = 2 * n + 1 := (member_n hm0).trans hN
  subst hn0
  obtain ⟨σ₁, hl, -⟩ := comp_gen tr ⟨2 * n + 1, p0, φ0, c0⟩ (member_sph hm0) w
  refine ⟨σ₁, t0, φ0, c0, hm0, hl, good_of hT pre hk hN hm0 hw hl, fun t ht φ hφ hm => ?_⟩
  rw [hFeq] at ht
  exact loc_all tr hN.symm ht.2 hw hm0 hm hl

end ArtinGaloisProofs.TowerMemberLocalComponents
