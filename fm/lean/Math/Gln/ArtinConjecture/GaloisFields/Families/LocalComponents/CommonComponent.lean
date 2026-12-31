import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.Isomorphism
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.EllipticComponents
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount

section cc
variable {F : Type} [Field F] [NumberField F]

theorem norm_centralCharacter_cuspForm_le_one {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (Z : (RamanujanSelberg.Ad F)ˣ) :
    ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := h.bdd
  have hp := ArtinGaloisProofs.FamilyCount.pt_ne h
  have hpos : 0 < ‖φ (ArtinGaloisProofs.FamilyCount.pt h)‖ := norm_pos_iff.2 hp
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖φ (ArtinGaloisProofs.FamilyCount.pt h)‖) hlt
  have h1 := ArtinGaloisProofs.FamilyCount.cuspForm_scalar_mul_eq_centralCharacter_mul h (Z ^ m) (ArtinGaloisProofs.FamilyCount.pt h)
  have h2 := hC (RamanujanSelberg.blockScalarDiagonal n (Z ^ m) * ArtinGaloisProofs.FamilyCount.pt h)
  rw [h1, map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at h2
  rw [div_lt_iff₀ hpos] at hm
  linarith

theorem norm_centralCharacter_cuspForm_eq_one {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (Z : (RamanujanSelberg.Ad F)ˣ) :
    ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ = 1 := by
  have h1 := norm_centralCharacter_cuspForm_le_one h Z
  have h2 := norm_centralCharacter_cuspForm_le_one h Z⁻¹
  have h3 : ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ * ‖(ArtinGaloisProofs.FamilyCount.ccU h Z⁻¹ : ℂ)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  nlinarith [norm_nonneg (ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ), norm_nonneg (ArtinGaloisProofs.FamilyCount.ccU h Z⁻¹ : ℂ)]

theorem exists_unitary_centralCharacter_of_localComponent (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) :
    ∃ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1 :=
  ⟨_, isCentralCharacter_local_component f w σ hl, fun z => norm_centralCharacter_cuspForm_eq_one f.cusp _⟩
end cc

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ell_of (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.Sd) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : ArtinGalois.EllipticPrimeRank.Ell e σ := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs⟩, hne, hlaw⟩ := hm.2.2.2.1 w hw
  have hsp := mem_space_of_sum_right_translates sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := hsl k f w σ (eigSub w φ' hne) (eigVal w φ') φ' hl hsp hne hopen
    (fun g hg h => eigVal_spec w φ' hne g hg h)
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, eigVal_eq w φ' hne g (hlaw X g hg)]⟩

theorem sc_sd (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hE1 : ArtinGalois.EllipticPrimeRank.E1) {Tw : Tower2 k} {e : ℕ}
    {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.Sd)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hl : ArtinGalois.Aut.Loc w f.φ σ) : σ.SC := by
  obtain ⟨c, C, -, -, h1, -⟩ := hE1 f.n f.pos (LocalCorrespondence.lf w)
  exact (h1 e σ (ell_of sphericalCuspFormTranslate_holds hsl hm hw hl)).1

theorem supercuspidal_localComponent_of_member (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f)
    {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.Sf) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hl : ArtinGalois.Aut.Loc w f.φ σ) : σ.SC := by
  obtain ⟨σ', hl', hsc⟩ := (hm.2.2.2.2 w hw).2
  exact sc_of_iso (comp_uniq tr f (member_sph hm) w hl' hl) hsc

theorem sc_s (tr : Tree) (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hsl : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hE1 : ArtinGalois.EllipticPrimeRank.E1) {Tw : Tower2 k}
    {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hl : ArtinGalois.Aut.Loc w f.φ σ) : σ.SC := by
  rcases Finset.mem_union.1 hw with h | h
  · exact sc_sd sphericalCuspFormTranslate_holds hsl hE1 hm h hl
  · exact supercuspidal_localComponent_of_member tr hm h hl

theorem comp_gen (tr : Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (w : RamanujanSelberg.Pl k) :
    ∃ σ, ArtinGalois.Aut.Loc w f.φ σ ∧ σ.Generic := by
  obtain ⟨a, ε, r, hL⟩ := tr.llc.2.2.1
  exact ((tr.compF a ε r hL k f hs).1 w).1

theorem loc_gen (tr : Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) {w : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : σ.Generic := by
  obtain ⟨σ', hl', hg⟩ := comp_gen tr f hs w
  exact generic_of_iso (comp_uniq tr f hs w hl' hl) hg

theorem loc_all (tr : Tree) {Tw : Tower2 k} {n e : ℕ} (hN : 2 * n + 1 = Tw.N) {t0 t : Tw.Dat}
    (hsf : ArtinGalois.PW.SameFam Tw e t0 t) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.S) {φ0 φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    {h0 : RamanujanSelberg.IsCuspForm φ0} {h1 : RamanujanSelberg.IsCuspForm φ} (hm0 : Tw.Member e t0 ⟨2 * n + 1, Nat.succ_pos _, φ0, h0⟩)
    (hm : Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, h1⟩) {σ₁ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)}
    (hl : ArtinGalois.Aut.Loc w φ0 σ₁) : ArtinGalois.Aut.Loc w φ σ₁ := by
  obtain ⟨f, f', hf, hf', hmf, hmf', -, hiso⟩ := hsf
  obtain ⟨σa, σb, la, lb, hab⟩ := hiso w hw
  obtain ⟨σφ, lφ⟩ := comp_ex tr ⟨2 * n + 1, Nat.succ_pos _, φ, h1⟩ (member_sph hm) w
  have i1 := key_iso tr hm0 hmf hN hf w σ₁ σa hl la
  have i2 := key_iso tr hmf' hm hf' hN w σb σφ lb lφ
  have i3 := iso_trans (iso_trans i1 hab) i2
  exact loc_of_iso lφ (iso_symm (iso_of_cast hN i3))

end ArtinGaloisProofs.TowerMemberLocalComponents
