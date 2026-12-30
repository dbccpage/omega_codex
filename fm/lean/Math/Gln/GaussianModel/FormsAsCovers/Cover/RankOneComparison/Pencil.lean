import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Main
import Gln.GaussianModel.FormsAsCovers.Period.Places.OrdinaryPrimes

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Integers Grand Filter NumberField FormsAsCovers.Graph.Base Real MeasureTheory
open GaussianFoundations.Ideles (Place)
open GaussianFoundations.Places (order)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n]

theorem field_degree_pos : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos

def spot (v : Spot (Fld n)) : L'.Place → ℝ := (fdeg n : ℝ) • order (R.ext.div (((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div v))

theorem spot_nonneg (v : Spot (Fld n)) : 0 ≤ spot R v := fun _ => mul_nonneg field_degree_pos.le (Places.order_nonneg ..)

theorem div_nonneg (v) : 0 ≤ R.ext.div (((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div v) := R.ext.div_nonneg (Maass.Wide.div_nonneg _ v)

theorem integral_spot (v : Spot (Fld n)) : ∫ x, spot R v x = 1 := by
  simp only [spot, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, Places.integral_order (div_nonneg R v), R.ext.divisorDegree_div]; simp [Maass.Wide.divisorDegree_div, fdeg, Module.finrank_pos.ne']

variable [Subsingleton (InfinitePlace (Fld n))] (le : legField L n ≤ N.field)
include le

theorem exists_number (𝔭 : Place (Fld n)) : Stable R (spot R (some 𝔭)) ∧ Stable R (spot R (n := n) none) ∧ ∃ a : (Fld n)ˣ, ∃ s > (0 : ℝ),
    divOf R a =ᵐ[volume] (s / fdeg n) • (spot R (some 𝔭) - spot R (n := n) none) ∧
      ∀ c : Chain n, c.IsFixed → c.fieldAnomaly a = s * (c.zFin 𝔭 - c.z / fdeg n) := by
  obtain ⟨a, z, h⟩ := Limit.exists_mem_iff_eq 𝔭
  replace z := RingOfIntegers.coe_ne_zero_iff.2 z
  have one {𝔮} (ne : 𝔮 ≠ 𝔭) : Spot.abs (some 𝔮) (a : Fld n) = 1 := (𝔮.adicAbv_coe_eq_one_iff _ a).2 (mt (h 𝔮).1 ne)
  obtain ⟨s, pos, es⟩ : ∃ s > 0, log (Spot.abs (some 𝔭) (a : Fld n)) = -s :=
    ⟨_, neg_pos.2 (log_neg (RankTwoForms.Planes.Logs.abs_pos (some 𝔭) z) ((𝔭.adicAbv_coe_lt_one_iff _ a).2 ((h 𝔭).2 rfl))), by simp⟩
  obtain ⟨t, nonneg, et⟩ : ∃ t ≥ 0, log (Spot.abs none (a : Fld n)) = t := ⟨_, log_nonneg (one_le_pow₀ (one_le_house_of_isIntegral a.2 z)), rfl⟩
  have part {D : Spot (Fld n) →₀ ℝ} {v r} (e : D ⊓ 0 = .single v (-r)) :
      -((matrices L).wide (embeddingInAlgebraicClosure₂ n)).divisor D ⊔ 0 = r • ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div v := by
    rw [← neg_zero, ← neg_inf, ← map_zero ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).divisor, ← Maass.Wide.divisor_inf, e, Finsupp.linearCombination_single]; module
  have zeros : -(matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0 = s • ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div (some 𝔭) := by
    rw [Maass.AllFields.size_eq]
    refine part (D := RankTwoForms.Planes.Logs.logs (a : Fld n)) ?_
    ext (_ | 𝔮)
    · simpa [et]
    obtain rfl | ne := eq_or_ne 𝔮 𝔭 <;> simp [*, pos.le]
  have poles : (matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0 = t • ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div none := by
    rw [Maass.AllFields.size_eq, ← neg_neg (Maass.Wide.divisor _ _), ← map_neg]
    refine part (D := -RankTwoForms.Planes.Logs.logs (a : Fld n)) ?_
    ext (_ | 𝔮)
    · simpa [et]
    obtain rfl | ne := eq_or_ne 𝔮 𝔭 <;> simp [*, pos.le]
  have w := field_degree_pos (n := n)
  obtain rfl : t = s := by
    simpa [zeros, poles, Maass.Wide.divisorDegree_div, Module.finrank_pos.ne'] using (hasDivisor_numAt (W := matrices L) (embeddingInAlgebraicClosure₂ n) z (isRound _) one_pos).deg_eq
  have eq (v) : order (R.ext.div (t • ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div v)) =ᵐ[volume] (t / fdeg n) • spot R v := by
    filter_upwards [Places.order_smul (div_nonneg R v) nonneg] with x e
    rw [map_smul, e]; simp [spot, ← mul_assoc, div_mul_cancel₀ _ w.ne']
  have stable {v} (h : Stable R (order (R.ext.div (t • ((matrices L).wide (embeddingInAlgebraicClosure₂ n)).div v)))) : Stable R (spot R v) := by
    simpa only [inv_smul_smul₀ (div_pos pos w).ne'] using (h.congr (eq v)).smul (inv_pos.2 (div_pos pos w)).le
  have k := stable_number R le (a := .mk0 _ z) (isRound _)
  rw [Units.val_mk0, zeros, poles] at k
  refine ⟨stable k.1, stable k.2, .mk0 _ z, t, pos, ?_, fun c f => ?_⟩
  · rw [divOf, Units.val_mk0, zeros, poles, smul_sub]; exact (eq _).sub (eq _)
  have house : house (a : Fld n) = c.place a := by
    have e (σ : Fld n →+* ℂ) : ‖canonicalEmbedding _ (a : Fld n) σ‖ = c.place a := congrArg (· (a : Fld n)) (Subsingleton.elim (InfinitePlace.mk σ) c.place)
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (apply_nonneg ..)).2 (e · |>.le)) ((e c.place.embedding).ge.trans (norm_le_pi_norm ..))
  replace et : log (NumberField.house (a : Fld n) ^ fdeg n) = t := et
  have d : (fdeg n : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  rw [log_pow, house, mul_comm, ← eq_div_iff d] at et
  have abs (v) : FinitePlace.mk v (a : Fld n) = Spot.abs (some v) (a : Fld n) := FinitePlace.norm_embedding ..
  rw [f.fieldAnomaly_eq, Units.val_mk0, et, abs]
  obtain e | ne := eq_or_ne c.prime 𝔭
  · rw [e, es]; ring
  · rw [one ne, log_one, c.zFin_of_ne ne.symm]; ring

def pencil (𝔭 : Place (Fld n)) : Pencil R where
  zero := spot R (some 𝔭)
  pole := spot R (n := n) none
  stable_zero := (exists_number R le 𝔭).1
  stable_pole := (exists_number R le 𝔭).2.1
  deg_zero := integral_spot ..
  deg_pole := integral_spot ..
  apart := by
    filter_upwards [Places.order_inf (div_nonneg R (some 𝔭)) (div_nonneg R (n := n) none), Places.order_smul (V := (0 : L'.Div)) le_rfl le_rfl] with x e z
    rw [← R.ext.div_inf, Maass.Wide.div_inf _ (by simp), map_zero] at e
    rw [zero_smul, zero_mul, e] at z
    exact (min_eq_iff.1 z).imp (mul_eq_zero_of_right _ ·.1) (mul_eq_zero_of_right _ ·.1)

end FormsAsCovers.Cover.Link
