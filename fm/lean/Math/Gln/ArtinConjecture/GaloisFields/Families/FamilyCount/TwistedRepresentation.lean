import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {x : LocalCorrespondence.LF} {n : ℕ}

def twRep (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) : Representation ℂ (x.G n) σ.V where
  toFun g := ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • σ.π g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem twRep_apply (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (g : x.G n) (a : σ.V) :
    twRep σ χ g a = ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • σ.π g a := rfl

theorem det_nhds : {h : x.G n | Valued.v ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K) = 1} ∈ nhds (1 : x.G n) := by
  have hc : Continuous fun h : x.G n => ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K) := by
    have : (fun h : x.G n => ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K)) = fun h => (h.val).det := by
      funext h; rfl
    rw [this]
    exact Units.continuous_val.matrix_det
  have h1 : {y : x.K | Valued.v y = Valued.v (1 : x.K)} ∈ nhds (1 : x.K) :=
    Valued.locally_const (by simp)
  have h1' : {y : x.K | Valued.v y = Valued.v (1 : x.K)} ∈
      nhds ((Matrix.GeneralLinearGroup.det (1 : x.G n) : x.Kˣ) : x.K) := by simpa using h1
  have := hc.continuousAt (x := 1) h1'
  refine Filter.mem_of_superset this ?_
  intro h hh
  have hh' : Valued.v ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K) = Valued.v (1 : x.K) := hh
  rw [Valuation.map_one] at hh'
  exact hh'

theorem twRep_smooth (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) (a : σ.V) :
    IsOpen {g | twRep σ χ g a = a} := by
  rw [isOpen_iff_mem_nhds]
  intro g0 hg0
  have hU : {h : x.G n | σ.π h a = a} ∩ {h : x.G n | Valued.v ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K) = 1}
      ∈ nhds (1 : x.G n) :=
    Filter.inter_mem ((σ.smooth a).mem_nhds (by simp)) det_nhds
  rw [← map_mul_left_nhds_one g0]
  refine Filter.mem_map.2 (Filter.mem_of_superset hU ?_)
  rintro h ⟨h1, h2⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hg0 ⊢
  rw [map_mul, Module.End.mul_apply]
  rw [twRep_apply σ χ h a, hχ _ h2, Units.val_one, one_smul, h1]
  exact hg0


def subIso (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) : Subrepresentation (twRep σ χ) ≃o Subrepresentation σ.π where
  toFun W := ⟨W.toSubmodule, fun g v hv => by
    have h := W.apply_mem_toSubmodule g hv
    rw [twRep_apply] at h
    have := W.toSubmodule.smul_mem (((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹) h
    rwa [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at this⟩
  invFun W := ⟨W.toSubmodule, fun g v hv => by
    rw [twRep_apply]
    exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule g hv)⟩
  left_inv W := rfl
  right_inv W := rfl
  map_rel_iff' := Iff.rfl

def twist (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := twRep σ χ
  smooth := twRep_smooth σ χ hχ
  irr := by
    haveI := σ.irr
    exact OrderIso.isSimpleOrder (subIso σ χ)

theorem twist_isTw (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) : σ.IsDetCharacterTwist χ (twist σ χ hχ) :=
  ⟨LinearEquiv.refl ℂ σ.V, fun g a => rfl⟩

theorem det_scalar_matrix (z : x.Kˣ) : Matrix.GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal n z : x.G n) = z ^ n := by
  ext
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.det, Matrix.det_diagonal]

theorem twist_cc (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) {ω : x.Kˣ →* ℂˣ} (h : σ.IsCentralCharacter ω) :
    (twist σ χ hχ).IsCentralCharacter (ω * χ ^ n) := by
  intro z
  have key : ∀ b : σ.V, twRep σ χ (RamanujanSelberg.blockScalarDiagonal n z) b = (((ω * χ ^ n) z : ℂˣ) : ℂ) • b := by
    intro b
    rw [twRep_apply, h z b, det_scalar_matrix, smul_smul]
    simp [mul_comm]
  exact key


def unrChar (c : ℂˣ) : x.Kˣ →* ℂˣ :=
  (zpowersHom ℂˣ c).comp ((WithZero.unitsWithZeroEquiv : (WithZero (Multiplicative ℤ))ˣ ≃* Multiplicative ℤ).toMonoidHom.comp
    (Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom))

theorem unrChar_unr (c : ℂˣ) : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ (unrChar (x := x) c) := by
  intro z hz
  have : Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom z = 1 := by
    ext; simpa using hz
  simp only [unrChar, MonoidHom.comp_apply, this, map_one]

theorem unrChar_unif (c : ℂˣ) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : unrChar (x := x) c ϖ = c⁻¹ := by
  have : Units.map (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom ϖ =
      WithZero.unitsWithZeroEquiv.symm (Multiplicative.ofAdd (-1 : ℤ)) := by
    ext
    show Valued.v (ϖ : x.K) = _
    rw [show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from h]
    rfl
  show (zpowersHom ℂˣ c) (WithZero.unitsWithZeroEquiv (Units.map
    (Valued.v : Valuation x.K (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom ϖ)) = c⁻¹
  rw [this, MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_neg_one]


theorem integers_isUnit_iff {y : x.v.adicCompletionIntegers x.F} :
    IsUnit y ↔ Valued.v (y : x.K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) ≤ 1 := u.1.2
    have h2 : Valued.v (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) : x.K) ≤ 1 :=
      (u⁻¹).1.2
    have h3 : ((u : x.v.adicCompletionIntegers x.F) : x.K) *
        (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) : x.K) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
    have h4 := congrArg Valued.v h3
    rw [map_mul, map_one] at h4
    by_contra hne
    have hlt : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) < 1 := lt_of_le_of_ne h1 hne
    have : Valued.v ((u : x.v.adicCompletionIntegers x.F) : x.K) *
        Valued.v (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) : x.K) < 1 :=
      mul_lt_one_of_lt_of_le hlt h2
    rw [h4] at this
    exact lt_irrefl _ this
  · intro h
    have hy0 : (y : x.K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    refine isUnit_iff_exists_inv.2 ⟨⟨(y : x.K)⁻¹, ?_⟩, ?_⟩
    · show Valued.v ((y : x.K)⁻¹) ≤ 1
      rw [map_inv₀, h, inv_one]
    · apply Subtype.ext
      show (y : x.K) * (y : x.K)⁻¹ = 1
      exact mul_inv_cancel₀ hy0

set_option maxHeartbeats 800000 in
theorem det_congr (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    (X : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F)) (g : x.G n)
    (hg : g.val = 1 + ϖ.val ^ (e - 1) • X.map (fun y => (y : x.K))) :
    Valued.v ((Matrix.GeneralLinearGroup.det g : x.Kˣ) : x.K) = 1 := by
  have hv : Valued.v (ϖ.val ^ (e - 1)) ≤ 1 := by
    rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ]
    exact pow_le_one' (by decide) _
  let p : x.v.adicCompletionIntegers x.F := ⟨ϖ.val ^ (e - 1), hv⟩
  have hp : ¬ IsUnit p := by
    rw [integers_isUnit_iff]
    show Valued.v (ϖ.val ^ (e - 1)) ≠ 1
    rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_zero]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega
  let M : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) := 1 + p • X
  have hM : g.val = ((x.v.adicCompletionIntegers x.F).subtype.mapMatrix M) := by
    rw [hg]
    ext i j
    simp only [M, p, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> simp
  have hdet : ((Matrix.GeneralLinearGroup.det g : x.Kˣ) : x.K) = (x.v.adicCompletionIntegers x.F).subtype M.det := by
    show g.val.det = _
    rw [hM, ← RingHom.map_det]
  have hres : IsLocalRing.residue (x.v.adicCompletionIntegers x.F) M.det = 1 := by
    rw [RingHom.map_det]
    have : (IsLocalRing.residue (x.v.adicCompletionIntegers x.F)).mapMatrix M = 1 := by
      have hp0 : IsLocalRing.residue (x.v.adicCompletionIntegers x.F) p = 0 :=
        (IsLocalRing.residue_eq_zero_iff p).2 hp
      ext i j
      simp [M, Matrix.one_apply, hp0]
    rw [this, Matrix.det_one]
  have hu : IsUnit M.det := by
    by_contra hnu
    have : IsLocalRing.residue (x.v.adicCompletionIntegers x.F) M.det = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hnu
    rw [hres] at this
    exact one_ne_zero this
  rw [hdet]
  exact integers_isUnit_iff.1 hu

theorem twist_ell (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) {e : ℕ} (h : ArtinGalois.EllipticPrimeRank.Ell e σ) :
    ArtinGalois.EllipticPrimeRank.Ell e (twist σ χ hχ) := by
  obtain ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, hv⟩ := h
  have key : ∀ (X : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F)) (g : x.G n),
      g.val = 1 + ϖ.val ^ (e - 1) • X.map (fun y => (y : x.K)) →
      twRep σ χ g a = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) • a := by
    intro X g hg
    rw [twRep_apply, hχ _ (det_congr ϖ hϖ he X g hg), Units.val_one, one_smul]
    exact hv X g hg
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, key⟩

end ArtinGaloisProofs.FamilyCount
