import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

theorem hasSubst_one_add_X_pow_sub_one₄ (R : Type*) [CommRing R] (h : ℕ) :
    HasSubst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) R) ^ p - 1)) :=
  hasSubst_of_constantCoeff_zero (fun i => by simp)

theorem map_subst_one_add_X_pow_sub_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {h : ℕ}
    (f : MvPowerSeries (Fin h) R) :
    (f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) R) ^ p - 1))).map φ =
      (f.map φ).subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) S) ^ p - 1)) := by
  rw [map_subst (hasSubst_one_add_X_pow_sub_one₄ p R h)]
  congr 1
  funext i
  simp

theorem map_subst_eq_frobenius_map {h : ℕ} (f : MvPowerSeries (Fin h) ℤ_[p]) :
    (f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) ℤ_[p]) ^ p - 1))).map
      PadicInt.Coe.ringHom = frob p (f.map PadicInt.Coe.ringHom) :=
  map_subst_one_add_X_pow_sub_one p _ f

theorem frobenius_series_mul {h : ℕ} (f g : MvPowerSeries (Fin h) ℚ_[p]) :
    frob p (f * g) = frob p f * frob p g :=
  subst_mul (hasSubst_one_add_X_pow_sub_one₄ p ℚ_[p] h) f g

theorem frobenius_series_pow {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) (n : ℕ) :
    frob p (f ^ n) = frob p f ^ n :=
  subst_pow (hasSubst_one_add_X_pow_sub_one₄ p ℚ_[p] h) f n

theorem constantCoeff_subst_one_add_X_pow_sub_one {R : Type*} [CommRing R] {h : ℕ} (f : MvPowerSeries (Fin h) R) :
    constantCoeff (f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) R) ^ p - 1))) =
      constantCoeff f := by
  have hs := hasSubst_one_add_X_pow_sub_one₄ p R h
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  rw [e, subst_add hs, map_add, subst_C, constantCoeff_subst_eq_zero hs (fun i => by simp)
    (by simp)]
  simp

theorem constantCoeff_frob {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) :
    constantCoeff (frob p f) = constantCoeff f :=
  constantCoeff_subst_one_add_X_pow_sub_one p f

theorem subst_zmod {h : ℕ} (f : MvPowerSeries (Fin h) (ZMod p)) :
    f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) (ZMod p)) ^ p - 1)) = f ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP (MvPowerSeries (Fin h) (ZMod p)) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin h) (R := ZMod p)) p
  have e : (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) (ZMod p)) ^ p - 1)) =
      fun i => X i ^ p := by
    funext i
    rw [add_pow_char, one_pow, add_sub_cancel_left]
  rw [e, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, map_id]
  simp [expand]

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
