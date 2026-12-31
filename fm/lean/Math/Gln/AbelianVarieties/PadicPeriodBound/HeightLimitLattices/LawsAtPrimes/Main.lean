import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformRows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open Setup Reg Ba

theorem Ba.cast_shift (hT : MonomialMatrixTauStatement) {V : Type} [Fintype V] (T : ℕ) (F : Type) [CommRing F] (c : V → ℤ) :
    intCastMatrix₂ F (shift T c) = shift T fun v => (c v : F) := ((hT.2 V T).map (Int.castRingHom F) c).symm
theorem Ba.cast_tau (hT : MonomialMatrixTauStatement) {R C C' : Type} [Fintype R] [DecidableEq R] [Fintype C] [Fintype C'] (T : ℕ) (F : Type)
    [CommRing F] (h : Aff R C ℤ) : intCastMatrix₂ F (h.tau C' T) = (Aff.map (Int.castRingHom F) h).tau C' T :=
  ((hT.1 R C C' T).map (Int.castRingHom F) h).symm

theorem Ba.row_sh {R Kd F : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} [CommRing F] {j} (x : S.V j → F)
    (l : R → F) (r r' : R) (c : F) (ω : S.Hat j) : l ⬝ᵥ Setup.row (x + fun v => if v.1 = r then c * x (r', v.2) else 0) ω =
      (l + Pi.single r' (c * l r)) ⬝ᵥ Setup.row x ω := by
  have : Setup.row (x + fun v => if v.1 = r then c * x (r', v.2) else 0) ω =
      Setup.row x ω + Pi.single r (c * Setup.row x ω r') := by
    funext v
    simp only [Setup.row, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum]
    split_ifs
    · simp only [mul_assoc]
    · simp only [zero_mul, Finset.sum_const_zero]
  rw [this, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct]
  ring

theorem laws_at_primes (hN : MonomialMatrixLimitStatement) (hT : MonomialMatrixTauStatement) (hG : GridCoordinateInvariance) : ValueAlongCurveStatement := by
  intro A R Kd _ _ _ P₀ T hP hl hle
  obtain ⟨Tt, rp⟩ := rpow_le hP hl
  let n : ℕ → ℕ := fun k => card R * ((card Kd + 1) * (k + 1))
  choose ε hε p₀ hg using fun k : ℕ => hG (n k) (1 / ((k : ℝ) + 1)) (by positivity)
  have hP' : Tendsto (fun j => (P₀ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hP
  obtain ⟨b, bt, hb⟩ := diag (fun k j => p₀ k + 4 ≤ P₀ j ∧ (∀ P : ℕ, P₀ j < P → P ≤ 2 * P₀ j → (P : ℝ) ^ (1 - ε k) ≤ T j) ∧
      8 / ε k ≤ P₀ j ∧ ((k : ℝ) + 1) ^ 2 ≤ Real.log (P₀ j) ∧ card R * (n k).factorial * (k + 1) ≤ T j) fun k =>
    (hP.eventually_ge_atTop _).and ((rp _ (hε k)).and ((hP'.eventually_ge_atTop _).and
      (((Real.tendsto_log_atTop.comp hP').eventually_ge_atTop _).and (Tt.eventually_ge_atTop _))))
  refine ⟨b, bt, ?_⟩
  rintro S rfl rfl hJ Z B
  replace hb := S.le hb
  have t0 : Tendsto (fun j => 1 / ((b j : ℝ) + 1)) S.U (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp bt).mono_left S.le
  have cV : ∀ j, card (S.V j) ≤ n (b j) := fun j => by
    simp only [card_prod, card_sum, card_fin, n]
    exact Nat.mul_le_mul_left _ (by nlinarith [hJ j, Nat.mul_le_mul_left (card Kd) (hJ j)])
  have hu := ev_unit hT hle
  have Jl : Tendsto (fun j => (S.J j : ℝ) / S.LevelLogScale j) S.U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (levelLogScale_pos j).le) ?_ t0
    filter_upwards [hb] with j h
    have : (S.J j : ℝ) ≤ b j + 1 := by exact_mod_cast hJ j
    rw [div_le_div_iff₀ (levelLogScale_pos j) (by positivity), one_mul]
    exact le_trans (by rw [sq]; gcongr) h.2.2.2.1
  have ga : ∀ η > 0, ∀ᶠ j in (S.U : Filter ℕ), GridAt S A j η := fun η hη => by
    filter_upwards [hb, t0.eventually (ge_mem_nhds hη)] with j h l P E₀ E a V₁ c h₁ h₂ h₃ h₄
    classical
    obtain ⟨q, q'⟩ := S.MemDyadicInterval j P.1 P.2
    have p4 : 4 ≤ S.P₀ j := by have := h.1; omega
    have e : (8 / S.P₀ j : ℝ) ≤ ε (b j) := (div_le_comm₀ (by positivity) (hε _)).2 h.2.2.1
    refine (hg (b j) (S.V j) P.1 (A.res P.1) (S.Hat j) _ (S.ν j) E₀ E (S.T j) a V₁ c (cV j) (by have := h.1; omega)
      (le_trans ?_ (Nat.pow_le_pow_right (by omega) p4)) (h.2.1 _ q q') ((hle j).trans_lt q) (fun x => ((h₁ x).mono e).nu)
      (fun v => (h₂ v).imp_right fun k x => ((k x).mono e).nu) h₃ h₄).trans
        (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))
    rw [show S.P₀ j ^ 4 = (S.P₀ j * S.P₀ j) ^ 2 by ring]
    exact Nat.pow_le_pow_left (by nlinarith) 2
  refine ⟨hle, Jl, sys B hu hN, act_perm_partitionPoint B hu hN, const B hu hN, red B hu hN hT hle, fun G l c hs => ?_,
    fun G l r r' e c hs => ?_, unif hT hle Jl ?_⟩
  · have m : ∀ j (P : S.Pm j), intCastMatrix₂ (Kbar P) (shift (S.T j) (c j)) = shift (S.T j) fun v => (c j v : Kbar P) :=
      fun j P => cast_shift hT _ _ _
    refine grid B hu hN ga G l hs _ (fun j P => ?_) (fun _ => Set.univ) (fun j _ _ v => c j v)
      (fun _ _ _ _ h => absurd trivial h) (fun _ _ _ _ _ => rfl) fun j P => ?_
    · rw [m]
      have := (hT.2 _ (S.T j)).add (fun v => (c j v : Kbar P)) (-fun v => (c j v : Kbar P))
      rw [add_neg_cancel, this.2] at this
      exact IsUnit.of_mul_eq_one _ this.1.symm
    · rw [m, (hT.2 _ _).ev]
      simp only [map_intCast]
      rfl
  · have τ := fun j => hT.1 R (S.C j) (Fin (S.J j)) (S.T j)
    have m : ∀ j (P : S.Pm j) h, intCastMatrix₂ (Kbar P) (S.τ j h) = S.τ j (Aff.map (Int.castRingHom _) h) :=
      fun j P h => cast_tau hT _ _ _
    refine (grid B hu hN ga G l hs _ (fun j P => ?_) (fun _ => {v | v.1 = r})
      (fun j _ x v => if v.1 = r then c j * x (r', v.2) else 0)
      (fun _ _ _ _ h => if_neg h) (fun _ _ x x' h => funext fun v => by rw [h (r', v.2) e.symm]) fun j P => ?_).trans
        (congrArg _ (funext fun i => congrArg Setoid.ker (funext fun ω => congrArg _ ?_)))
    · rw [m]
      refine IsUnit.of_mul_eq_one (S.τ j (Aff.map (Int.castRingHom _) (Aff.sh e (c j))⁻¹.1)) ?_
      rw [Setup.τ, Setup.τ, ← (τ j).mul, ← map_mul, Units.inv_mul, map_one, (τ j).one]
    · rw [m, Setup.τ, (τ j).ev]
      congr 1
      funext s ⟨v, w⟩
      have z : Sum.elim (fun _ : S.C j => (0 : Kbar P)) (0 : Fin (S.J j) → Kbar P) w = 0 := by cases w <;> rfl
      by_cases h : v = r
      · cases w <;> simp [Aff.map, Aff.sh, Aff.nil, h, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Matrix.single_apply, ptM]
      · cases w <;> simp [Aff.map, Aff.sh, Aff.nil, h, Ne.symm h, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Matrix.single_apply]
    · exact row_sh _ _ _ _ _ _
  · refine squeeze_zero' (.of_forall fun j => by positivity) ?_ t0
    filter_upwards [hb] with j h
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.factorial_le (cV j)))).trans
      (h.2.2.2.2.trans (Nat.le_succ _))

end HeightLimitLattices
