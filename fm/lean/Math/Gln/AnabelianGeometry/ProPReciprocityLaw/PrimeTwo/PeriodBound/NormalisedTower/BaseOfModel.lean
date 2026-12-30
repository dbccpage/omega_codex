import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.DyadicFamilies
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.InvertingTwo
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower

open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Two.Dyadic

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

@[instance_reducible] def baseFamilies : Families := ⟨fun Φ l => Φ.TorsionTowerDef1 l, id⟩

theorem aeval_discriminant_invertTwo (y : Fin n → ℂ) : MvPolynomial.aeval y (invertTwo Φ).d = MvPolynomial.aeval y Φ.d :=
  MvPolynomial.eval₂_map _ _ _ _

theorem isBaseFamily_of_isModel (h : IsModel Φ l) : Φ.TorsionTowerDef1 l :=
  ⟨⟨h.fam.b_dvd.1, h.odd.pos.ne', Nat.dvd_of_mul_dvd_mul_left two_pos h.fam.b_dvd.2.2⟩,
    ⟨h.fam.dom.1, h.fam.dom.2.1, fun y m => aeval_discriminant_invertTwo (Φ := Φ) _ ▸ h.fam.dom.2.2 y m⟩,
    h.fam.chart, h.fam.an, h.etale, h.fam.klein, h.wr, h.hs, h.conn⟩

theorem isUnit_two : IsUnit (2 : BaseFunction Φ) := (two_ne_zero (α := ℂ)).isUnit.map (cst Φ)

theorem baseDenominator_invertTwo_eq (τ : Φ.T) :
    Φ.b ^ cc Φ * bd (invertTwo Φ) τ = (2 * Φ.b) ^ cc (invertTwo Φ) * bd Φ τ := by
  rw [bd, bd, aeval_discriminant_invertTwo, mul_left_comm, Nat.cast_mul]
  rfl

variable (Φ K l) in
structure Standing : Prop where
  model : IsModel Φ l
  le : K₀ ≤ K
  fin : FiniteDimensional ℚ K

namespace Standing

variable (h : Standing K l Φ)
include h

theorem theta : Std (invertTwo Φ) K l := ⟨h.model.fam, h.le, h.fin⟩

theorem isFamily_of_standing : Φ.Fam (𝔉 := baseFamilies) l := isBaseFamily_of_isModel h.model

theorem base : letI := baseFamilies; Std Φ K l :=
  letI := baseFamilies; ⟨h.isFamily_of_standing, h.le, h.fin⟩

theorem invertedInteger_ne_zero : (Φ.b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.model.odd.pos.ne'

theorem isUnit_two {S : Subring (BaseFunction Φ)} (le : RegK (invertTwo Φ) K ≤ S) : IsUnit (2 : S) :=
  .of_mul_eq_one (Φ.b * ⟨_, le bi_mem⟩) (Subtype.ext (funext fun _ =>
    show (2 : ℂ) * (Φ.b * ((2 * Φ.b : ℕ) : ℂ)⁻¹) = 1 by have := h.invertedInteger_ne_zero; push_cast; field_simp))

theorem inv_baseDenominator_invertTwo_eq (τ : Φ.T) : (2 * Φ.b) ^ cc (invertTwo Φ) * (bd (invertTwo Φ) τ)⁻¹ =
    Φ.b ^ cc Φ * (bd Φ τ)⁻¹ :=
  (div_eq_div_iff (bd_ne h.model.fam τ) (bd_ne h.isFamily_of_standing τ)).2 (baseDenominator_invertTwo_eq τ).symm

theorem regularFunctions_le_invertTwo_of_model : RegK Φ K ≤ RegK (invertTwo Φ) K := by
  have b : cst Φ (Φ.b : ℂ)⁻¹ ∈ RegK (invertTwo Φ) K := by
    convert mul_mem (ofNat_mem _ 2) (bi_mem (Φ := invertTwo Φ) (K := K)) using 1
    exact funext fun _ => show (Φ.b : ℂ)⁻¹ = 2 * ((2 * Φ.b : ℕ) : ℂ)⁻¹ by push_cast; ring
  refine reg_le (pol_le (Φ := invertTwo Φ)) (a_mem (Φ := invertTwo Φ)) ?_ b
  convert mul_mem (pow_mem b (cc Φ)) (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ Φ.b))
    (cc (invertTwo Φ))) (inv_mem_regularFunctions (Φ := invertTwo Φ) (K := K))) using 1
  refine funext fun τ => Eq.trans ?_ (congrArg ((Φ.b : ℂ)⁻¹ ^ cc Φ * ·) (h.inv_baseDenominator_invertTwo_eq τ).symm)
  simp [h.invertedInteger_ne_zero]

theorem regularFunctions_invertTwo_le_saturation : RegK (invertTwo Φ) K ≤ saturation (RegK Φ K) := by
  have b : cst Φ ((2 * Φ.b : ℕ) : ℂ)⁻¹ ∈ saturation (RegK Φ K) := ⟨1, by
    convert bi_mem (Φ := Φ) (K := K) using 1
    exact funext fun _ => show 2 ^ 1 * ((2 * Φ.b : ℕ) : ℂ)⁻¹ = (Φ.b : ℂ)⁻¹ by push_cast; ring⟩
  refine reg_le ((pol_le (Φ := Φ)).trans le_saturation) (le_saturation (a_mem (Φ := Φ))) ?_ b
  convert mul_mem (pow_mem b (cc (invertTwo Φ))) (le_saturation
    (mul_mem (pow_mem (natCast_mem _ Φ.b) (cc Φ)) (inv_mem_regularFunctions (Φ := Φ) (K := K)))) using 1
  refine funext fun τ => Eq.trans ?_ (congrArg (((2 * Φ.b : ℕ) : ℂ)⁻¹ ^ cc (invertTwo Φ) * ·) (h.inv_baseDenominator_invertTwo_eq τ))
  rw [Nat.cast_mul, Nat.cast_two, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero h.invertedInteger_ne_zero))]
  rfl

theorem mem_regularFunctions_of_isIntegral {f : BaseFunction Φ} (m : f ∈ RegK (invertTwo Φ) K) (i : IsIntegral (RegK Φ K) f) :
    f ∈ RegK Φ K :=
  have := isDomain_of_le_analyticSubring h.isFamily_of_standing (regularSubring_le_analyticSubring (K := K) h.isFamily_of_standing)
  have := reg_closed h.base
  mem_of_isIntegral NormalisedTower.isUnit_two (h.regularFunctions_invertTwo_le_saturation m) i

end Standing

end MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower
