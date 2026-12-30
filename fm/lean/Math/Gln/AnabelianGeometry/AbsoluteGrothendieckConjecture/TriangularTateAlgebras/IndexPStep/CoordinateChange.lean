import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.ReductionShape

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ} {p : ℕ}

theorem subst_scaledPthPowerSeries {σ τ : Type} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (β : K)
    (z : MvPowerSeries σ K) : subst a (ScaledPthPowerSeries p β z) = ScaledPthPowerSeries p β (subst a z) := by
  unfold ScaledPthPowerSeries
  rw [subst_C_mul ha, subst_sub ha, subst_pow ha, subst_add ha, st_subst_one ha,
    subst_C_mul ha]

theorem constantCoeff_scaledPthPowerSeries {σ : Type} (β : K) (z : MvPowerSeries σ K) (hz : constantCoeff z = 0) :
    constantCoeff (ScaledPthPowerSeries p β z) = 0 := by
  unfold ScaledPthPowerSeries
  simp [hz]

theorem scaledPthPowerSeries_eq_subst {Z : Fin g → MvPowerSeries (Fin g) K} (hs : HasSubst Z)
    {E ps q q' f : MvPowerSeries (Fin g) K} {β : K} (hβ : β ≠ 0)
    (hps : ps = q ^ p * (1 + C (β ^ p) * f)) (hqq : q * q' = 1) (hp : E ^ p = subst Z ps) :
    ScaledPthPowerSeries p β (C β⁻¹ * (E * subst Z q' - 1)) = subst Z f := by
  have e1 : 1 + C β * (C β⁻¹ * (E * subst Z q' - 1)) = E * subst Z q' := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ, map_one, one_mul]; ring
  have e2 : (E * subst Z q') ^ p = 1 + C (β ^ p) * subst Z f := by
    rw [mul_pow, hp, ← subst_pow hs, ← subst_mul hs, hps,
      show q ^ p * (1 + C (β ^ p) * f) * q' ^ p = (q * q') ^ p * (1 + C (β ^ p) * f) by ring,
      hqq, one_pow, one_mul, subst_add hs, st_subst_one hs, subst_C_mul hs]
  unfold ScaledPthPowerSeries
  rw [e1, e2, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero p hβ),
    map_one, one_mul]

theorem st_newCoord {Z : Fin g → MvPowerSeries (Fin g) K} (hZ : Coord Z)
    {f B₀ Zn : MvPowerSeries (Fin g) K} {β : K} {j : Fin g} (hf0 : constantCoeff f = 0)
    (hZn0 : constantCoeff Zn = 0)
    (hB : subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f) B₀ = X j)
    (hQ : ScaledPthPowerSeries p β Zn = subst Z f) (i : Fin g) :
    Z i = subst (Function.update Z j Zn) (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j
      (subst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j))) B₀) i) := by
  have hs := hZ.hasSubst
  have hs' : HasSubst (Function.update Z j Zn) := st_hs (fun i => by
    by_cases h : i = j
    · subst h; simpa using hZn0
    · simpa [Function.update_of_ne h] using hZ.1 i)
  have hU : HasSubst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j f) := st_hs (fun i => by
    by_cases h : i = j
    · subst h; simpa using hf0
    · simp [Function.update_of_ne h])
  have hV : HasSubst (Function.update (X : Fin g → MvPowerSeries (Fin g) K) j (ScaledPthPowerSeries p β (X j))) :=
    st_hs (fun i => by
      by_cases h : i = j
      · subst h; simpa using constantCoeff_scaledPthPowerSeries β _ (constantCoeff_X i)
      · simp [Function.update_of_ne h])
  by_cases h : i = j
  · subst h
    rw [Function.update_self, subst_comp_subst_apply hV hs']
    have e : (fun s => subst (Function.update Z i Zn)
        (Function.update (X : Fin g → MvPowerSeries (Fin g) K) i (ScaledPthPowerSeries p β (X i)) s)) =
        fun s => subst Z (Function.update (X : Fin g → MvPowerSeries (Fin g) K) i f s) := by
      funext s
      by_cases hsi : s = i
      · subst hsi
        rw [Function.update_self, Function.update_self, subst_scaledPthPowerSeries hs', subst_X hs',
          Function.update_self, hQ]
      · rw [Function.update_of_ne hsi, Function.update_of_ne hsi, subst_X hs', subst_X hs,
          Function.update_of_ne hsi]
    rw [e, ← subst_comp_subst_apply hU hs, hB, subst_X hs]
  · rw [Function.update_of_ne h, subst_X hs', Function.update_of_ne h]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
