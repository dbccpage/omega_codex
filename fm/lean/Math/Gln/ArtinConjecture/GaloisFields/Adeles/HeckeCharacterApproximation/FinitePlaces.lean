import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.LocalProductEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [NumberField F]

theorem unifEx (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem norm_unif (v : RamanujanSelberg.Pl F) (ϖ : (v.adicCompletion F)ˣ) (h : RamanujanSelberg.Unif v ϖ) :
    ‖(ϖ : v.adicCompletion F)‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  erw [WithZero.unzero_coe]
  simp

theorem val_one_of_norm {v : RamanujanSelberg.Pl F} (u : v.adicCompletion F) (h : ‖u‖ = 1) : Valued.v u = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge)

theorem fin_part {v : RamanujanSelberg.Pl F} (ψ : (v.adicCompletion F)ˣ →* Circle)
    (h1 : ∀ k : (v.adicCompletionIntegers F)ˣ, ψ (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k) = 1)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) (y : (v.adicCompletion F)ˣ) (d : ℤ)
    (hy : ‖(y : v.adicCompletion F)‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ d) : ψ y = ψ ϖ ^ (-d) := by
  have hq : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
    have := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (zero_lt_one.trans this)
  have hn : ‖((y * ϖ ^ d : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, hy, norm_unif v ϖ hϖ, ← _root_.zpow_mul,
      ← zpow_add₀ hq.ne']
    simp
  have hv := val_one_of_norm _ hn
  have hv' : Valued.v (((y * ϖ ^ d)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  obtain ⟨k, hk⟩ := sub_unit (v.adicCompletionIntegers F).toSubring (y * ϖ ^ d)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv'.le)
  have := h1 k
  erw [hk] at this
  rw [map_mul, map_zpow] at this
  rw [_root_.zpow_neg, eq_inv_iff_mul_eq_one]
  exact this

theorem triv_of_close {v : RamanujanSelberg.Pl F} (ψ : (v.adicCompletion F)ˣ →* Circle)
    (h : ∀ k : (v.adicCompletionIntegers F)ˣ,
      ‖(ψ (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k) : ℂ) - 1‖ < 1 / 2) :
    ∀ k : (v.adicCompletionIntegers F)ˣ, ψ (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k) = 1 :=
  fun k => Circle.ext (by
    rw [Circle.coe_one]
    exact nss fun j => by simpa [map_pow] using h (k ^ j))

theorem dist_circ (a b : Circle) : dist a b = ‖(a : ℂ) - b‖ := by
  show dist (a : ℂ) (b : ℂ) = _
  exact dist_eq_norm _ _

theorem norm_div_circ (a b : Circle) : ‖((a * b⁻¹ : Circle) : ℂ) - 1‖ = ‖(a : ℂ) - b‖ := by
  have hb : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
  rw [Circle.coe_mul, Circle.coe_inv, show (a : ℂ) * (b : ℂ)⁻¹ - 1 = ((a : ℂ) - b) * (b : ℂ)⁻¹ by field_simp,
    norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one]

def finitePlaceIdeleHom (v : RamanujanSelberg.Pl F) : (v.adicCompletion F)ˣ →* (RamanujanSelberg.Ad F)ˣ :=
  GeneralLinearGroup.det.comp ((RamanujanSelberg.finitePlaceEmbedding (n := 1) v).comp
    { toFun := fun x => RamanujanSelberg.blockScalarDiagonal 1 x, map_one' := diagonalUnit_one₃, map_mul' := diagonalUnit_mul₄ })

theorem finitePlaceIdeleHom_apply (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : finitePlaceIdeleHom v x = uF v x := rfl

theorem exists_unramified_twist_near_one (a : LocalCorrespondence.ArtinMapFamily) (ha : LocalCorrespondence.IsArt a) {v : RamanujanSelberg.Pl F} (χH : (RamanujanSelberg.Ad F)ˣ →* Circle)
    (ξv : (v.adicCompletion F)ˣ →* Circle) {η : ℝ} (hη : η ≤ 1 / 2) {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ)
    (hu : ∀ k : (v.adicCompletionIntegers F)ˣ, dist (χH (uO v k)) (ξv (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k)) < η)
    (hp : dist (χH (uF v ϖ)) (ξv ϖ) < η) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z - 1‖ < η ∧ ∀ w : (LocalCorrespondence.lf v).W,
      (χH (uF v (a (LocalCorrespondence.lf v) w)) : ℂ) = (ξv (a (LocalCorrespondence.lf v) w) : ℂ) * z ^ (-LocalCorrespondence.LF.deg w) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (v.adicCompletion F)ˣ →* Circle, ∀ y, ψ y = χH (uF v y) * (ξv y)⁻¹ :=
    ⟨(χH.comp (finitePlaceIdeleHom v)) * ξv⁻¹, fun y => rfl⟩
  have h1 := triv_of_close ψ fun k => by
    rw [hψ, norm_div_circ]
    rw [← dist_circ]
    exact lt_of_lt_of_le (hu k) hη
  refine ⟨ψ ϖ, Circle.norm_coe _, ?_, fun w => ?_⟩
  · rw [hψ, norm_div_circ, ← dist_circ]; exact hp
  · have hy := (ha (LocalCorrespondence.lf v)).2.1 w
    have e := fin_part ψ h1 hϖ (a (LocalCorrespondence.lf v) w) (LocalCorrespondence.LF.deg w) hy
    have h2 : χH (uF v (a (LocalCorrespondence.lf v) w)) = ξv (a (LocalCorrespondence.lf v) w) * ψ ϖ ^ (-LocalCorrespondence.LF.deg w) := by
      rw [← e, hψ, mul_comm (χH _), mul_inv_cancel_left]
    rw [h2, Circle.coe_mul, Circle.coe_zpow]

end ArtinGaloisProofs.HeckeCharacterApproximation₂
