import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {m h : ℕ}

def LowCoeffsVanish {σ K : Type} [CommRing K] (n : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ I : σ →₀ ℕ, I.degree < n → coeff I f = 0

theorem lowCoeffsVanish_mul {σ K : Type} [CommRing K] {n : ℕ} {f : MvPowerSeries σ K} (hf : LowCoeffsVanish n f)
    (g : MvPowerSeries σ K) : LowCoeffsVanish n (g * f) := fun I hI => by
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 hI) ?_)
  exact ((nat_le_order hf).trans le_add_self).trans le_order_mul

theorem lowCoeffsVanish_sum {σ K ι : Type} [CommRing K] [Fintype ι] {n : ℕ} {f : ι → MvPowerSeries σ K}
    (hf : ∀ i, LowCoeffsVanish n (f i)) : LowCoeffsVanish n (∑ i, f i) := fun I hI => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hf i I hI

theorem V_der {σ K : Type} [CommRing K] {n : ℕ} {f : MvPowerSeries σ K} (hf : LowCoeffsVanish (n + 1) f) (i : σ) :
    LowCoeffsVanish n (pderiv (R := K) i f) := fun I hI => by
  rw [coeff_pderiv, hf _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

theorem lowCoeffsVanish_succ_of_pderiv {σ K : Type} [Field K] [CharZero K] {n : ℕ} {f : MvPowerSeries σ K} (h0 : constantCoeff f = 0)
    (hf : ∀ i, LowCoeffsVanish n (pderiv (R := K) i f)) : LowCoeffsVanish (n + 1) f := fun I hI => by
  classical
  by_cases hI0 : I = 0
  · rw [hI0, coeff_zero_eq_constantCoeff_apply, h0]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hI0
  have e : I = (I - Finsupp.single i 1) + Finsupp.single i 1 :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
  have hd : (I - Finsupp.single i 1).degree < n := by
    have := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single] at this
    omega
  have := hf i _ hd
  rw [coeff_pderiv, ← e] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem V_onL (β : Fin (m + 1) → (Fin h → ℤ_[p]) → ℂ_[p]) (R : Fin h → Fin (m + 1) → ℂ_[p])
    (hR : ∀ l l', ∑ k, R l k * β k (Pi.single l' 1) = if l' = l then 1 else 0) (n : ℕ) :
    ∀ G : padicComplexPowerSeries p h, LowCoeffsVanish n (onL (RingHom.id ℂ_[p]) β G) → LowCoeffsVanish n G := by
  induction n with
  | zero => intro G _ I hI; omega
  | succ n ih =>
    intro G hG
    refine lowCoeffsVanish_succ_of_pderiv ?_ fun l => ih _ ?_
    · have := hG 0 (by simp)
      rwa [coeff_zero_eq_constantCoeff_apply, onL_constantCoeff] at this
    · have e : onL (RingHom.id ℂ_[p]) β (pderiv (R := ℂ_[p]) l G) = ex (-fun i => β i (Pi.single l 1)) *
          ∑ k, C (R l k) * pderiv (R := ℂ_[p]) k (onL (RingHom.id ℂ_[p]) β G) := by
        simp only [pderiv_onL, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ l', ∑ k, ex (-fun i => β i (Pi.single l 1)) * (C (R l k) *
            (onL (RingHom.id ℂ_[p]) β (pderiv (R := ℂ_[p]) l' G) *
              (C (β k (Pi.single l' 1)) * ex fun i => β i (Pi.single l' 1)))) =
            C (∑ k, R l k * β k (Pi.single l' 1)) * (onL (RingHom.id ℂ_[p]) β (pderiv (R := ℂ_[p]) l' G) *
              (ex (-fun i => β i (Pi.single l 1)) * ex fun i => β i (Pi.single l' 1))) := by
          intro l'
          simp only [map_sum, map_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp only [this, hR]
        rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp), expSeries_neg_mul_self]
        simp
      rw [e]
      exact lowCoeffsVanish_mul (lowCoeffsVanish_sum fun k => lowCoeffsVanish_mul (V_der hG k) _) _

theorem constantCoeff_eq_sum_weights_of_Eu_eq_mul (w : Fin (m + 1) → ℤ) {G A : PS m ℂ_[p]} (hE : WeightedEulerOperator w G = A * G) {n : ℕ} (hn : ¬ LowCoeffsVanish (n + 1) G) :
    ∃ I : Fin (m + 1) →₀ ℕ, I.degree ≤ n ∧ constantCoeff A = ((∑ i, w i * (I i : ℤ) : ℤ) : ℂ_[p]) := by
  classical
  have hex : ∃ d : ℕ, ∃ I : Fin (m + 1) →₀ ℕ, I.degree = d ∧ coeff I G ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hn fun I _ => hc _ I rfl
  obtain ⟨I, hI, hI0⟩ := Nat.find_spec hex
  have hmin : ∀ J : Fin (m + 1) →₀ ℕ, J.degree < I.degree → coeff J G = 0 := fun J hJ => by
    by_contra hc
    exact Nat.find_min hex (hI ▸ hJ) ⟨J, rfl, hc⟩
  refine ⟨I, ?_, ?_⟩
  · by_contra hc
    exact hn fun J hJ => hmin J (by omega)
  · have h1 := congrArg (coeff I) hE
    rw [coeff_seriesEuler, coeff_mul, Finset.sum_eq_single (0, I) ?_ (by simp), coeff_zero_eq_constantCoeff_apply] at h1
    · exact (mul_right_cancel₀ hI0 h1).symm
    · intro x hx hx0
      have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h2 : x.1 ≠ 0 := fun h0 => hx0 (Prod.ext h0 (by rw [h0, zero_add] at e; exact e))
      have h3 := congrArg Finsupp.degree e
      rw [map_add] at h3
      have h4 : x.1.degree ≠ 0 := fun h0 => h2 ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [hmin x.2 (by omega), mul_zero]

theorem constantCoeff_eigenvalue_eq_nat_le_sum_weights {N : Matrix (Fin h) (Fin h) ℂ_[p]} {c : Fin h → Fin h → ℂ_[p]} {w : Fin h → ℕ}
    (hc : LinearIndependent ℂ_[p] c) (hN : ∀ l, N.mulVec (c l) = (w l : ℂ_[p]) • c l) {G A : padicComplexPowerSeries p h}
    (hE : LogarithmicVectorField p N G = A * G) {n : ℕ} (hn : ¬ LowCoeffsVanish (n + 1) G) :
    ∃ γ : ℕ, γ ≤ n * ∑ l, w l ∧ constantCoeff A = γ := by
  classical
  have hU : IsUnit (Matrix.of c) := Matrix.linearIndependent_rows_iff_isUnit.1 hc
  have hRC : (Matrix.of c)⁻¹ * Matrix.of c = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  let β : Fin (h + 1) → (Fin h → ℤ_[p]) → ℂ_[p] := Fin.cons (fun _ => 0) fun i => form (c i)
  let w' : Fin (h + 1) → ℕ := Fin.cons 0 w
  have h1 := leafRestriction_discEuler (RingHom.id ℂ_[p]) β N (fun i => (w' i : ℤ)) (fun i l => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [β]
    · have := congrFun (hN i) l
      simpa [β, w', form_pi_single_one₂, Matrix.mulVec, dotProduct] using this) G
  rw [hE, onL_mul] at h1
  have h2 := V_onL β (fun l => Fin.cons 0 fun k => (Matrix.of c)⁻¹ l k) (fun l l' => by
    have := congrFun (congrFun hRC l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Fin.sum_univ_succ]
    simpa [β, form_pi_single_one₂, eq_comm] using this) (n + 1) G
  obtain ⟨I, hI, hA⟩ := constantCoeff_eq_sum_weights_of_Eu_eq_mul _ h1.symm fun hv => hn (h2 hv)
  rw [onL_constantCoeff] at hA
  refine ⟨∑ i, w' i * I i, ?_, by simpa using hA⟩
  have h3 : ∑ l, w l = ∑ i, w' i := by simp [w', Fin.sum_univ_succ]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ ((Finsupp.le_degree i I).trans hI)

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
