import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.LocalCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def pt {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.G F n := (Function.ne_iff.1 h.ne).choose

theorem pt_ne {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : φ (pt h) ≠ 0 := (Function.ne_iff.1 h.ne).choose_spec

theorem cc_ne {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (Z : (RamanujanSelberg.Ad F)ˣ) : ArtinGaloisProofs.F8B_cen.cc φ (pt h) Z ≠ 0 := by
  intro hZ
  have := ArtinGaloisProofs.F8B_cen.cc_mul h (pt_ne h) Z Z⁻¹
  rw [mul_inv_cancel, ArtinGaloisProofs.F8B_cen.cc_one (pt_ne h), hZ, zero_mul] at this
  exact one_ne_zero this

def ccU {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : (RamanujanSelberg.Ad F)ˣ →* ℂˣ where
  toFun Z := Units.mk0 (ArtinGaloisProofs.F8B_cen.cc φ (pt h) Z) (cc_ne h Z)
  map_one' := Units.ext (by simpa using ArtinGaloisProofs.F8B_cen.cc_one (pt_ne h))
  map_mul' a b := Units.ext (by simpa using ArtinGaloisProofs.F8B_cen.cc_mul h (pt_ne h) a b)

theorem cuspForm_scalar_mul_eq_centralCharacter_mul {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (Z : (RamanujanSelberg.Ad F)ˣ) (g : RamanujanSelberg.G F n) :
    φ (RamanujanSelberg.blockScalarDiagonal n Z * g) = (ccU h Z : ℂ) * φ g :=
  ArtinGaloisProofs.F8B_cen.cc_spec h (pt_ne h) Z g

theorem eq_centralCharacter_of_scalar_mul {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ω : (RamanujanSelberg.Ad F)ˣ → ℂ}
    (hω : ∀ Z g, φ (RamanujanSelberg.blockScalarDiagonal n Z * g) = ω Z * φ g) (Z : (RamanujanSelberg.Ad F)ˣ) : ω Z = (ccU h Z : ℂ) := by
  have h1 := hω Z (pt h)
  rw [cuspForm_scalar_mul_eq_centralCharacter_mul h] at h1
  exact (mul_right_cancel₀ (pt_ne h) h1).symm

theorem isCentralCharacter_local_component (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) :
    σ.IsCentralCharacter ((ccU f.cusp).comp (ArtinGaloisProofs.F8B_cen.loc w)) := by
  obtain ⟨hs, T, hT0, hTe, hTc⟩ := hl
  have descentField1 : ∀ (y : σ.V) (Z : (RamanujanSelberg.Ad F)ˣ) (x : RamanujanSelberg.G F f.n), T y (RamanujanSelberg.blockScalarDiagonal f.n Z * x) = (ccU f.cusp Z : ℂ) * T y x := by
    intro y Z x
    by_cases hy : T y = 0
    · rw [hy]; simp
    obtain ⟨g1, h1⟩ := Function.ne_iff.1 hy
    have h1' : T y g1 ≠ 0 := h1
    have hex : ∀ᶠ u in Filter.cofinite, ∃ a, RamanujanSelberg.Sat u f.φ a ∧ RamanujanSelberg.Sat u (T y) a := by
      filter_upwards [hs, (hTc y hy).2] with u hu hu'
      obtain ⟨a, ha⟩ := hu
      exact ⟨a, ha, hu' a ha⟩
    show _ = ArtinGaloisProofs.F8B_cen.cc f.φ (pt f.cusp) Z * _
    rw [ArtinGaloisProofs.F8B_cen.cc_eq f.cusp (hTc y hy).1 (pt_ne f.cusp) h1' hex Z]
    exact ArtinGaloisProofs.F8B_cen.cc_spec (hTc y hy).1 h1' Z x
  have hinj := loc_inj hT0 hTe
  intro z y
  apply hinj
  funext x
  rw [hTe, ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, descentField1, LinearMap.map_smul]
  rfl

theorem irr_ne {x : LocalCorrespondence.LF} (σ : LocalCorrespondence.Irr x n) : ∃ a : σ.V, a ≠ 0 := by
  by_contra h
  push_neg at h
  haveI := σ.irr
  apply (bot_ne_top : (⊥ : Subrepresentation σ.π) ≠ ⊤)
  apply le_antisymm bot_le
  intro a _
  show a ∈ (⊥ : Subrepresentation σ.π).toSubmodule
  rw [h a]
  exact Submodule.zero_mem _

theorem isCentralCharacter_unique_of_iso {x : LocalCorrespondence.LF} {σ τ : LocalCorrespondence.Irr x n} (hi : LocalCorrespondence.Irr.Iso σ τ) {ω ω' : x.Kˣ →* ℂˣ}
    (h : σ.IsCentralCharacter ω) (h' : τ.IsCentralCharacter ω') : ω = ω' := by
  obtain ⟨a, ha⟩ := irr_ne σ
  obtain ⟨e, he⟩ := hi
  ext z
  have h1 := he (RamanujanSelberg.blockScalarDiagonal n z) a
  rw [h z a, h' z (e a), LinearEquiv.map_smul] at h1
  simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1
  have hea : e a ≠ 0 := fun h0 => ha (e.injective (h0.trans (map_zero e).symm))
  exact (smul_left_injective ℂ hea h1).symm

end ArtinGaloisProofs.FamilyCount
