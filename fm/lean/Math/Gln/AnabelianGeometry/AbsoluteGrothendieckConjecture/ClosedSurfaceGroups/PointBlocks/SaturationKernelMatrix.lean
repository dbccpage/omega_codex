import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EigensectionsModuloSubmodule.SolutionIsEigensectionKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointEigensection
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.CompleteCurveLocalTheorem.EigensectionsModSubmodule PowerSeries Matrix
noncomputable section

theorem exists_mul_eq_smul_one_of_linearIndependent₂ {Λ S : Type} [CommRing Λ] [CommRing S] [IsDomain S] (j : Λ →+* S) {R n : ℕ}
    (W : Matrix (Fin R) (Fin n) Λ) (hW : LinearIndependent S fun f r => j (W r f)) :
    ∃ (La : Matrix (Fin n) (Fin R) Λ) (g : Λ), j g ≠ 0 ∧ La * W = g • (1 : Matrix (Fin n) (Fin n) Λ) := by
  classical
  let K := FractionRing S
  let φ : Λ →+* K := (algebraMap S K).comp j
  have h1 : LinearIndependent K (W.map φ).col :=
    (linearIndependent_algebraMap_comp_iff (R := S) (S := K) (v := fun f r => j (W r f))).2 hW
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' K (W.map φ).row
  have : Finite κ := Finite.of_injective b hb
  let _ : Fintype κ := Fintype.ofFinite κ
  have h2 : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hli, hsp, ← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card h1, Fintype.card_fin]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq h2).symm
  let N : Matrix (Fin n) (Fin n) Λ := W.submatrix (b ∘ e) id
  have h3 : IsUnit (N.map φ) := Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp e e.injective)
  refine ⟨N.adjugate * (1 : Matrix (Fin R) (Fin R) Λ).submatrix (b ∘ e) id, N.det, fun h0 => ?_, ?_⟩
  · have h4 := ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero
    refine h4 ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change algebraMap S K (j N.det) = 0
    rw [h0, map_zero]
  · rw [Matrix.mul_assoc, ← Matrix.adjugate_mul]
    congr 1
    ext i f
    simp [N, Matrix.mul_apply, Matrix.one_apply]

section
variable {S : Type} [CommRing S] {R n : ℕ} (W : Matrix (Fin R) (Fin n) S) (La : Matrix (Fin n) (Fin R) S) (g : S)

def saturationMatrix : Matrix (Fin R) (Fin R) S := g • (1 : Matrix (Fin R) (Fin R) S) - W * La

theorem saturationMatrix_mulVec (v : Fin R → S) : saturationMatrix W La g *ᵥ v = g • v - W *ᵥ (La *ᵥ v) := by
  rw [saturationMatrix, sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]

theorem saturationMatrix_map {S' : Type} [CommRing S'] (j : S →+* S') :
    (saturationMatrix W La g).map j = saturationMatrix (W.map j) (La.map j) (j g) := by
  ext r l
  simp [saturationMatrix, Matrix.mul_apply, Matrix.one_apply, apply_ite j]

variable {W La g}
theorem saturationMatrix_mulVec_mulVec_eq_zero (h : La * W = g • (1 : Matrix (Fin n) (Fin n) S)) (k : Fin n → S) :
    saturationMatrix W La g *ᵥ (W *ᵥ k) = 0 := by
  rw [saturationMatrix_mulVec, mulVec_mulVec k La W, h, smul_mulVec, one_mulVec, mulVec_smul, sub_self]

theorem saturationMatrix_mulVec_saturationMatrix (h : La * W = g • (1 : Matrix (Fin n) (Fin n) S)) (v : Fin R → S) :
    saturationMatrix W La g *ᵥ (saturationMatrix W La g *ᵥ v) = g • saturationMatrix W La g *ᵥ v := by
  conv_lhs => rw [saturationMatrix_mulVec W La g v, mulVec_sub, saturationMatrix_mulVec_mulVec_eq_zero h, sub_zero, mulVec_smul]

theorem smul_eq_of_saturationMatrix_mulVec_eq_zero {v : Fin R → S} (h : saturationMatrix W La g *ᵥ v = 0) : g • v = W *ᵥ (La *ᵥ v) :=
  sub_eq_zero.1 ((saturationMatrix_mulVec W La g v).symm.trans h)
end

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R n : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}
  {W : Matrix (Fin R) (Fin n) (PowerSeries CC)} {La : Matrix (Fin n) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {y : Fin n → CC}

theorem Th_mulVec_of_isEig (hW : ∀ j, IsEig β T (y j) fun r => W r j) (k : Fin n → PowerSeries CC) :
    ThetaConnection T (W *ᵥ k) = W *ᵥ fun j => X * derivative (R := CC) (k j) + (1 + C (y j) * X) * k j := by
  rw [sc_mv, sc_comb hW, sc_mv]

theorem saturationMatrix_mulVec_Th_eq_zero (hW : ∀ j, IsEig β T (y j) fun r => W r j) (h : La * W = g • (1 : Matrix (Fin n) (Fin n) _))
    (hg : g ≠ 0) {v : Fin R → PowerSeries CC} (hv : saturationMatrix W La g *ᵥ v = 0) : saturationMatrix W La g *ᵥ ThetaConnection T v = 0 := by
  have h1 := congrArg (ThetaConnection T) (smul_eq_of_saturationMatrix_mulVec_eq_zero hv)
  rw [Th_mulVec_of_isEig hW, show ThetaConnection T (g • v) = (X * derivative (R := CC) g) • v + g • ThetaConnection T v from
    funext fun i => thetaOperator_smul₂ T g v i] at h1
  have h2 := congrArg (saturationMatrix W La g *ᵥ ·) h1
  simp only [mulVec_add, mulVec_smul, hv, smul_zero, zero_add, saturationMatrix_mulVec_mulVec_eq_zero h] at h2
  exact (smul_eq_zero.1 h2).resolve_left hg

def constantCoeffForm (a : Fin R → CC) : (Fin R → PowerSeries CC) →ₗ[CC] CC where
  toFun v := ∑ r, constantCoeff (v r) * a r
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

theorem constantCoeffForm_apply (a : Fin R → CC) (v : Fin R → PowerSeries CC) :
    constantCoeffForm a v = ∑ r, constantCoeff (v r) * a r := rfl

theorem constantCoeffForm_smul (a : Fin R → CC) (f : PowerSeries CC) (v : Fin R → PowerSeries CC) :
    constantCoeffForm a (f • v) = constantCoeff f * constantCoeffForm a v := by
  simp [constantCoeffForm_apply, Finset.mul_sum, mul_assoc]

theorem constantCoeffForm_eq_zero_of_X_pow_smul_eq (hW : ∀ j, IsEig β T (y j) fun r => W r j) {a : Fin R → CC}
    (hT : ∀ r, ∑ l, constantCoeff (T l r) * a l = a r) (hWa : ∀ j, constantCoeffForm a (fun r => W r j) = 0) (m : ℕ) :
    ∀ (v : Fin R → PowerSeries CC) k, (X : PowerSeries CC) ^ m • v = W *ᵥ k → constantCoeffForm a v = 0 := by
  have h0 : ∀ v, constantCoeffForm a (ThetaConnection T v) = constantCoeffForm a v := fun v => by
    simp only [constantCoeffForm_apply, ThetaConnection, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, mulVec, dotProduct, map_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hT r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  induction m with
  | zero =>
    intro v k hv
    rw [pow_zero, one_smul] at hv
    simp [hv, sc_mv, constantCoeffForm_smul, hWa]
  | succ m ih =>
    intro v k hv
    have h1 := congrArg (ThetaConnection T) hv
    rw [Th_mulVec_of_isEig hW, show (fun j => X * derivative (R := CC) (k j) + (1 + C (y j) * X) * k j) =
      k + (X : PowerSeries CC) • fun j => derivative (R := CC) (k j) + C (y j) * k j from funext fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring, mulVec_add, mulVec_smul, ← hv] at h1
    have h2 := ih (ThetaConnection T v + (m : PowerSeries CC) • v) (fun j => derivative (R := CC) (k j) + C (y j) * k j) (by
      funext i
      have h3 := congrFun h1 i
      rw [thetaOperator_smul₂, Derivation.leibniz_pow, derivative_X] at h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at h3 ⊢
      refine mul_left_cancel₀ X_ne_zero ?_
      push_cast at h3
      linear_combination h3)
    rw [map_add, h0, constantCoeffForm_smul, map_natCast, ← one_add_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by rw [add_comm]; exact Nat.cast_add_one_ne_zero m)

theorem functional_eq_zero_of_jet_mulVec_vanish (hW : ∀ j, IsEig β T (y j) fun r => W r j) {a : Fin R → CC}
    (hT : ∀ r, ∑ l, constantCoeff (T l r) * a l = a r) (hWa : ∀ j, constantCoeffForm a (fun r => W r j) = 0) {m : ℕ}
    {u : (PowerSeries CC)ˣ} (hg : g = X ^ m * (u : PowerSeries CC)) (v : Fin R → PowerSeries CC)
    (hv : ∀ r, seriesVanishesToOrder m ((saturationMatrix W La g *ᵥ v) r)) : constantCoeffForm a v = 0 := by
  have h0 : ∀ r, (X : PowerSeries CC) ^ (m + 1) ∣ (saturationMatrix W La g *ᵥ v) r := fun r =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => hv r i (Nat.lt_succ_iff.1 hi)
  choose t ht using h0
  have h1 := constantCoeffForm_eq_zero_of_X_pow_smul_eq hW hT hWa m ((u : PowerSeries CC) • v - (X : PowerSeries CC) • t) (La *ᵥ v) (by
    funext r
    have h2 := ht r
    rw [saturationMatrix_mulVec, hg] at h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination h2)
  rw [map_sub, constantCoeffForm_smul, constantCoeffForm_smul, constantCoeff_X, zero_mul, sub_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (u.isUnit.map (constantCoeff (R := CC))).ne_zero

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
