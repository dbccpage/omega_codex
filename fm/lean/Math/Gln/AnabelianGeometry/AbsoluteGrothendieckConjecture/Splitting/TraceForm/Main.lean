import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.Existence

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : ChainFormData p)
attribute [local instance] instIsDomainPadicIntMvPowerSeries

theorem exists_b_eq_det_snoc {r : ℕ} (m : Fin r → A.P) (y : A.P) : ∃ c : Fin r → padicIntMvPowerSeries p A.h, ∀ v,
    A.b ((Matrix.of fun i j => A.b (m i) (m j)).det • y + ∑ i, c i • m i) v =
      (Matrix.of fun i j => A.b ((Fin.snoc m y : Fin (r + 1) → A.P) i) ((Fin.snoc m v : Fin (r + 1) → A.P) j)).det := by
  refine ⟨fun k => (-1) ^ (k.val + r) * (Matrix.of fun i j =>
    A.b ((Fin.snoc m y : Fin (r + 1) → A.P) (k.castSucc.succAbove i)) (m j)).det, fun v => ?_⟩
  rw [det_succ_column _ (Fin.last r), Fin.sum_univ_castSucc, ap_b_add_left, ap_b_smul_left, b_sum_left, add_comm]
  have hs : ∀ k : Fin (r + 1), (Matrix.of fun i j => A.b ((Fin.snoc m y : Fin (r + 1) → A.P) i)
      ((Fin.snoc m v : Fin (r + 1) → A.P) j)).submatrix k.succAbove (Fin.last r).succAbove =
      Matrix.of fun i j => A.b ((Fin.snoc m y : Fin (r + 1) → A.P) (k.succAbove i)) (m j) := fun k =>
    Matrix.ext fun i j => by simp only [submatrix_apply, of_apply, Fin.succAbove_last, Fin.snoc_castSucc]
  simp only [hs]
  simp only [of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Fin.succAbove_last]
  rw [Even.neg_one_pow ⟨r, rfl⟩, one_mul, mul_comm (A.b y v)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _)

theorem proj_of_traceForm_eq_pow_mul_unit (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) (hK : Kos_Cut p) (hA : A.Ok) (h3 : 3 ≤ A.h) {r : ℕ}
    (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) (m : Fin r → A.P) (a : padicIntMvPowerSeries p A.h)
    (lam : (Fin (r + 1) → Fin A.R) → padicIntMvPowerSeries p A.h) (g : padicIntMvPowerSeries p A.h) (hT : A.WedgeDeterminantFactorisation r m a lam g) (μ : ℕ)
    (e : padicIntMvPowerSeries p A.h) (he : IsUnit e) (hg : g = (p : padicIntMvPowerSeries p A.h) ^ μ * e) : A.Proj := by
  obtain ⟨hρ, hnil, -, hrefl⟩ := hK A hA h3
  obtain ⟨hm, ha, -, hN, hl, hG⟩ := hT
  obtain ⟨π, hπ⟩ := exists_prime_of_uniqueFactorization A hF
  obtain ⟨I, hI⟩ := hl π hπ
  have hi := linearIndependent_of_columnMinor_ne_zero (Fin.cons A.ρ m : Fin (r + 1) → A.P) I (by
    rw [columnMinor, hN]; exact mul_ne_zero ha fun h => hI (h ▸ dvd_zero π))
  have hd := fun i => hA.2.2.2.2.2.2 _ (hm i)
  refine ⟨μ, fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := exists_b_eq_det_snoc A m y
  set Y := (Matrix.of fun i j => A.b (m i) (m j)).det • y + ∑ i, c i • m i with hY
  have hX : ∑ i, c i • m i ∈ A.J := A.J.sum_mem fun i _ => A.J.smul_mem _ (hm i)
  have dY : A.d Y = 0 := by
    rw [hY, ← boundaryLinearMap_apply, map_add, map_smul, boundaryLinearMap_apply, boundaryLinearMap_apply, hy, hA.2.2.2.2.2.2 _ hX, smul_zero, add_zero]
  have hYJ := b_eq_zero_of_cycle_of_orthogonal A hA hr m hm hi Y dY fun j => by
    rw [hc]
    exact det_zero_of_column_eq (Fin.castSucc_ne_last j) fun k => by simp
  have pre : ∀ (v : A.P) (i : Fin r) (j : Fin (r + 1)), j.val = i.val → (Fin.snoc m v : Fin (r + 1) → A.P) j = m i :=
    fun v i j h => by rw [show j = i.castSucc from Fin.ext h, Fin.snoc_castSucc]
  have dsn : ∀ v : A.P, A.d v = 0 → ∀ j, A.d ((Fin.snoc m v : Fin (r + 1) → A.P) j) = 0 := fun v hv j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc, hd]
  have hq : a * inv p A.h a * e ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha fun h => ha (ap_inv_eq_zero.1 h)) he.ne_zero
  have hdvd : ∀ i j, a * inv p A.h a * e ∣ A.ρ i * Y j - A.ρ j * Y i := by
    intro i j
    obtain ⟨v, hv⟩ := exists_b_eq_dotProduct A hA (Pi.single j (A.ρ i) - Pi.single i (A.ρ j))
    simp only [sub_dotProduct, single_dotProduct] at hv
    have dv : A.d v = 0 := ap_inv_eq_zero.1 (by rw [← hA.2.2.1, hv]; ring)
    rw [he.mul_right_dvd, ← hv, hc]
    exact mul_inv_dvd_det_b_of_cycles A hF hA hρ (e := 1) m a lam ha hN hl rfl _ _ (pre y) (pre v) (dsn y hy) (dsn v dv)
  choose w hw using hdvd
  obtain ⟨z, hz⟩ := hrefl w (fun i j => mul_left_cancel₀ hq (by rw [mul_neg, ← hw, ← hw]; ring))
    fun i j l => mul_left_cancel₀ hq (by
      linear_combination -(A.ρ i * hw j l) + A.ρ j * hw i l - A.ρ l * hw i j)
  obtain ⟨t, ht⟩ := hnil (Y - (a * inv p A.h a * e) • z) fun i j => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hw i j + a * inv p A.h a * e * hz i j
  have hz2 : (a * inv p A.h a * e) • z = Y - t • A.ρ := by rw [← ht]; abel
  refine ⟨(p : padicIntMvPowerSeries p A.h) ^ μ • y - z, ⟨_, hq, ?_⟩, fun v hv => ?_⟩
  · have : (a * inv p A.h a * e) • ((p : padicIntMvPowerSeries p A.h) ^ μ • y - z) = t • A.ρ - ∑ i, c i • m i := by
      rw [smul_sub, hz2, hY, hG, hg, smul_smul,
        show a * inv p A.h a * e * (p : padicIntMvPowerSeries p A.h) ^ μ = a * inv p A.h a * ((p : padicIntMvPowerSeries p A.h) ^ μ * e) by ring]
      abel
    rw [this]
    exact A.J.sub_mem (A.J.smul_mem _ hA.2.2.2.2.2.1) hX
  · rw [sub_sub_cancel]
    refine mul_left_cancel₀ hq ?_
    rw [← ap_b_smul_left, hz2, ← formLeftLinearMap_apply, map_sub, map_smul, formLeftLinearMap_apply, formLeftLinearMap_apply, hYJ v hv, hA.2.2.1,
      hA.2.2.2.2.2.2 v hv, ap_inv_zero, smul_zero, sub_zero, mul_zero]

theorem traceFormAndProjector_of_factorial_of_koszul (p : ℕ) [Fact p.Prime] : Fact_Cut p → Kos_Cut p → TraceFormAndProjector p :=
  fun hF hK A _ hA h3 h1 hr => ⟨exists_traceFormData A (hF A.h) hA (hK A hA h3).1 h1 hr,
    fun m a lam g hT ⟨μ, e, he, hg⟩ => proj_of_traceForm_eq_pow_mul_unit A (hF A.h) hK hA h3 hr m a lam g hT μ e he hg⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
