import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumIntegrality.Smallness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.MatrixIdentityNearUnits
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem map_smul_pow (j : ℕ) (d : Matrix (Fin n) (Fin n) A) :
    ((p : A) ^ j • d).map ((rB p A).comp (aR p A)) = (p : BmaxPlusWithCoefficients p A) ^ j • d.map ((rB p A).comp (aR p A)) := by
  ext i l; simp [Matrix.map_apply, Matrix.smul_apply]

theorem entry_dvd {h c₀ : ℕ}
    (hc : ∀ (a : A) (m : ℕ), IsPowMultipleOfAmax p A (m + c₀) (tB p A ^ h * rB p A (aR p A a)) → (p : A) ^ m ∣ a)
    (U U' : BmaxPlusWithCoefficients p A) (hU : U' * U = 1) (hU' : ∃ w : AmaxWithCoefficients p A, U' = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w)
    (hUm : ∃ w : AmaxWithCoefficients p A, U = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w)
    (R c' : Matrix (Fin n) (Fin n) A) (X gX : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (hX : ∀ i j, IsPowMultipleOfAmax p A (1 + c₀) (X i j)) (hgX : ∀ i j, IsPowMultipleOfAmax p A (1 + c₀) (gX i j)) (k : ℕ)
    (hstar : (U * tB p A ^ h) • ((p : BmaxPlusWithCoefficients p A) ^ k • R.map ((rB p A).comp (aR p A)) - c'.map ((rB p A).comp (aR p A))) =
      gX * c'.map ((rB p A).comp (aR p A)) - ((p : BmaxPlusWithCoefficients p A) ^ k * U) • (R.map ((rB p A).comp (aR p A)) * X))
    (j : ℕ) (hj : j ≤ k) (d : Matrix (Fin n) (Fin n) A) (hd : c' = (p : A) ^ j • d) (i l : Fin n) :
    (p : A) ∣ ((p : A) ^ (k - j) • R - d) i l := by
  set φ := (rB p A).comp (aR p A) with hφ
  have hk : (p : BmaxPlusWithCoefficients p A) ^ k = (p : BmaxPlusWithCoefficients p A) ^ j * (p : BmaxPlusWithCoefficients p A) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hd, map_smul_pow, Matrix.mul_smul, hk, ← hφ] at hstar
  have e := congrArg (fun M => M i l) hstar
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at e
  have e2 : U * tB p A ^ h * ((p : BmaxPlusWithCoefficients p A) ^ (k - j) * R.map φ i l - d.map φ i l) =
      (gX * d.map φ) i l - (p : BmaxPlusWithCoefficients p A) ^ (k - j) * U * (R.map φ * X) i l := by
    apply (IsUnit.pow j (isUnit_p_bmaxPlus (p := p) (A := A))).mul_left_cancel
    linear_combination e
  have ha : ((p : BmaxPlusWithCoefficients p A) ^ (k - j) * R.map φ i l - d.map φ i l) = φ (((p : A) ^ (k - j) • R - d) i l) := by
    simp [Matrix.map_apply, Matrix.smul_apply, φ, map_sub, map_mul, map_pow, map_natCast]
  rw [ha] at e2
  have hφm : ∀ a b, ∃ w : AmaxWithCoefficients p A, d.map φ a b = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w := fun a b => φ_mem (d a b)
  have hRm : ∀ a b, ∃ w : AmaxWithCoefficients p A, R.map φ a b = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w := fun a b => φ_mem (R a b)
  have s1 := small_matrix_mul_right gX (d.map φ) hgX hφm i l
  have s2 := small_matrix_mul_left (R.map φ) X hRm hX i l
  obtain ⟨u, hu⟩ := hUm
  obtain ⟨u', hu'⟩ := hU'
  have s3 : IsPowMultipleOfAmax p A (1 + c₀) ((p : BmaxPlusWithCoefficients p A) ^ (k - j) * U * (R.map φ * X) i l) := by
    rw [hu, show (p : BmaxPlusWithCoefficients p A) ^ (k - j) * algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) u =
      algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) ((p : AmaxWithCoefficients p A) ^ (k - j) * u) by simp]
    exact small_algebraMap_mul _ s2
  have s4 := small_sub₂ s1 s3
  rw [← e2] at s4
  have s5 := small_algebraMap_mul u' s4
  rw [← hu', show U' * (U * tB p A ^ h * φ (((p : A) ^ (k - j) • R - d) i l)) =
    (U' * U) * (tB p A ^ h * φ (((p : A) ^ (k - j) • R - d) i l)) by ring, hU, one_mul] at s5
  simpa using hc _ 1 s5

theorem integral {h c₀ : ℕ}
    (hc : ∀ (a : A) (m : ℕ), IsPowMultipleOfAmax p A (m + c₀) (tB p A ^ h * rB p A (aR p A a)) → (p : A) ^ m ∣ a)
    (U U' : BmaxPlusWithCoefficients p A) (hU : U' * U = 1) (hU' : ∃ w : AmaxWithCoefficients p A, U' = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w)
    (hUm : ∃ w : AmaxWithCoefficients p A, U = algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w)
    (R c' : Matrix (Fin n) (Fin n) A) (X gX : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (hX : ∀ i j, IsPowMultipleOfAmax p A (1 + c₀) (X i j)) (hgX : ∀ i j, IsPowMultipleOfAmax p A (1 + c₀) (gX i j)) (k : ℕ)
    (hstar : (U * tB p A ^ h) • ((p : BmaxPlusWithCoefficients p A) ^ k • R.map ((rB p A).comp (aR p A)) - c'.map ((rB p A).comp (aR p A))) =
      gX * c'.map ((rB p A).comp (aR p A)) - ((p : BmaxPlusWithCoefficients p A) ^ k * U) • (R.map ((rB p A).comp (aR p A)) * X)) :
    ∃ d : Matrix (Fin n) (Fin n) A, c' = (p : A) ^ k • d ∧ ∀ i l, (p : A) ∣ (R - d) i l := by
  have ind : ∀ j, j ≤ k → ∃ d : Matrix (Fin n) (Fin n) A, c' = (p : A) ^ j • d := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨c', by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨d, hd⟩ := ih (Nat.le_of_succ_le hj)
      have hdv : ∀ i l, (p : A) ∣ d i l := fun i l => by
        have h1 := entry_dvd hc U U' hU hU' hUm R c' X gX hX hgX k hstar j (Nat.le_of_succ_le hj) d hd i l
        have h2 : (p : A) ∣ ((p : A) ^ (k - j) • R) i l := by
          rw [Matrix.smul_apply, smul_eq_mul]
          exact (dvd_pow_self _ (by omega)).mul_right _
        have := dvd_sub h2 h1
        simpa using this
      choose e he using hdv
      refine ⟨Matrix.of e, ?_⟩
      rw [hd]; ext i l
      simp [Matrix.smul_apply, he i l, pow_succ, mul_assoc]
  obtain ⟨d, hd⟩ := ind k le_rfl
  refine ⟨d, hd, fun i l => ?_⟩
  have := entry_dvd hc U U' hU hU' hUm R c' X gX hX hgX k hstar k le_rfl d hd i l
  simpa using this

end ArtinAllFieldsProofs.MatrixIdentityNearUnits
