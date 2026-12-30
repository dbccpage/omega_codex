import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NoncommutativeSeries

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.ConjugationScalar
variable {C : Type} [NormedField C] [IsUltrametricDist C] {ν : Type} [Fintype ν] [DecidableEq ν]

theorem select_rows {E : Type} (row : E → ν → C) (h : ∀ x, (∀ e, row e ⬝ᵥ x = 0) → x = 0) :
    ∃ (sel : ν → E) (δ : ℝ), 0 < δ ∧ ∀ M : Matrix ν ν C, (∀ i j, ‖M i j - row (sel i) j‖ ≤ δ) → M.det ≠ 0 := by
  have top : Submodule.span C (Set.range row) = ⊤ := by
    by_contra c
    obtain ⟨φ, h0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top c)
    obtain ⟨x, rfl⟩ := (dotProductEquiv C ν).surjective φ
    exact h0 (by rw [h x fun e => (dotProduct_comm _ _).trans (k (Submodule.subset_span ⟨e, rfl⟩)), map_zero])
  let b₀ := Module.Basis.ofSpan top.ge
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun C ν))
  choose sel hs using fun i => show b i ∈ Set.range row from Module.Basis.ofSpan_subset top.ge ⟨_, (b₀.reindex_apply _ i).symm⟩
  have d0 : (Matrix.of b).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 b.linearIndependent)).ne_zero
  have ct : Continuous fun M : ν → ν → C => (Matrix.of M).det := continuous_id.matrix_det
  obtain ⟨δ, δ0, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (ct.continuousAt.eventually_ne d0)
  refine ⟨sel, δ, δ0, fun M k => H (x := fun i j => M i j) ?_⟩
  simpa only [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg δ0.le, Pi.sub_apply, hs] using k

def rows {G S : Type} [Group G] [CommRing S] (V A : G → Matrix ν ν S) (i₀ : ν) : Option (G × G × ν × ν) → ν × ν → S
  | .none, e => if e = (i₀, i₀) then 1 else 0
  | .some (g, h, i, j), e => V (g * h) i e.1 * V (g * h)⁻¹ e.2 j - V (h * g) i e.1 * V (h * g)⁻¹ e.2 j -
      (V g * A h * V g⁻¹ * A g - V h * A g * V h⁻¹ * A h) i e.1 * (1 : Matrix ν ν S) e.2 j

theorem rows_dot {G : Type} [Group G] (V A : G → Matrix ν ν C) (i₀ : ν) (X : Matrix ν ν C) (g h i j) :
    rows V A i₀ (some (g, h, i, j)) ⬝ᵥ (fun e => X e.1 e.2) = (V (g * h) * X * V (g * h)⁻¹ - V (h * g) * X * V (h * g)⁻¹ -
      (V g * A h * V g⁻¹ * A g - V h * A g * V h⁻¹ * A h) * X * 1 : Matrix ν ν C) i j := by
  have (P Q : Matrix ν ν C) : ∑ e : ν × ν, P i e.1 * Q e.2 j * X e.1 e.2 = (P * X * Q) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, mul_right_comm _ (Q _ _)]
  simp only [rows, dotProduct, sub_mul (α := C), Finset.sum_sub_distrib, this]; rfl

theorem scalar {G : Type} [Group G] (V : G →* Matrix ν ν C) (V1 : ∀ g, EntriesNormLe₅ (V g) 1)
    (hV : ∀ X, (∀ g g', Commute X (V (g * g' * g⁻¹ * g'⁻¹))) → ∃ c : C, X = c • 1) :
    ∃ δ > 0, ∀ (S : Type) [CommRing S] (V' A : G → Matrix ν ν S), ∃ Y : Matrix ν ν S, ∀ φ : ℕ → S →+* C,
      (∀ n g, (V' g).map (φ n) = V g) → (∀ g, ∀ᶠ n in atTop, ∃ a : C, ‖a‖ ≤ 2 ∧ EntriesNormLe₅ ((A g).map (φ n) - a • 1) δ) →
      ∀ᶠ n in atTop, ∀ X, (∀ g, V g * X * V g⁻¹ = (A g).map (φ n) * X) → ∃ c : C, X = c • Y.map (φ n) := by
  rcases isEmpty_or_nonempty ν with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun _ _ _ _ => ⟨0, fun _ _ _ => .of_forall fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  have c1 (g) : V g * V g⁻¹ = 1 := by simp [← map_mul]
  have c2 (g) (X : Matrix ν ν C) : V g⁻¹ * (V g * X) = X := by simp [← mul_assoc, ← map_mul]
  obtain ⟨sel, δ, δ0, H⟩ := select_rows (rows V 0 i₀) fun x h => by
    obtain ⟨X, rfl⟩ : ∃ X : Matrix ν ν C, x = fun e => X e.1 e.2 := ⟨fun i j => x (i, j), rfl⟩
    obtain ⟨c, rfl⟩ := hV X fun g g' => by
      have e : V (g'⁻¹ * g⁻¹) * X * V (g'⁻¹ * g⁻¹)⁻¹ = V (g⁻¹ * g'⁻¹) * X * V (g⁻¹ * g'⁻¹)⁻¹ := by
        ext i j
        simpa [rows_dot, sub_eq_zero] using h (some (g'⁻¹, g⁻¹, i, j))
      have c3 (g) (X : Matrix ν ν C) : V g * (V g⁻¹ * X) = X := by rw [← mul_assoc, c1, one_mul]
      simpa [commute_iff_eq, mul_assoc, c1, c3] using congrArg (V (g * g') * · * V (g⁻¹ * g'⁻¹)) e
    obtain rfl : c = 0 := by simpa [rows, dotProduct] using h .none
    ext; simp
  refine ⟨min 2 (δ / 2), by positivity, fun S _ V' A => ?_⟩
  let M : Matrix (ν × ν) (ν × ν) S := .of fun e => rows V' A i₀ (sel e)
  refine ⟨.of fun i j => (M.adjugate *ᵥ fun e => (sel e).elim 1 0) (i, j), fun φ hφ hA => ?_⟩
  have mp (n r e) : φ n (rows V' A i₀ r e) = rows V (fun g => (A g).map (φ n)) i₀ r e := by
    rcases r with _ | ⟨g, h, i, j⟩
    · simp [rows]
    · simp only [rows, ← hφ n, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply, map_sub, RingHom.map_mul, Matrix.one_apply,
        apply_ite (φ n), map_one, map_zero]
  have sm (r) : ∀ᶠ n in atTop, ∀ e, ‖φ n (rows V' A i₀ r e) - rows V 0 i₀ r e‖ ≤ δ := by
    simp only [mp]
    rcases r with _ | ⟨g, h, i, j⟩
    · simp [rows, δ0.le]
    filter_upwards [hA g, hA h] with n ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ e
    have k (g) {P Q : Matrix ν ν C} {a b : C} (a1 : ‖a‖ ≤ 2) (b1 : ‖b‖ ≤ 2) (a2 : EntriesNormLe₅ (P - a • 1) (min 2 (δ / 2)))
        (b2 : EntriesNormLe₅ (Q - b • 1) (min 2 (δ / 2))) : EntriesNormLe₅ (V g * Q * V g⁻¹ * P - (b * a) • 1) δ := by
      have P2 : EntriesNormLe₅ P 2 := by simpa using (a2.mono (min_le_left _ _)).add ((EntriesNormLe₅.one.smul a1).mono (mul_one _).le)
      have l := min_le_right 2 (δ / 2)
      have := (((((V1 g).mul b2).mul (V1 g⁻¹)).mul P2).mono (s := δ) (by linarith)).add ((a2.smul b1).mono (by linarith))
      simpa [mul_sub, sub_mul, c1, smul_sub, smul_smul] using this
    have := (k g a1 b1 a2 b2).sub (k h b1 a1 b2 a2)
    rw [mul_comm b, sub_sub_sub_cancel_right] at this
    simpa [rows] using nmul' (this i e.1) (EntriesNormLe₅.one e.2 j)
  filter_upwards [eventually_all.2 fun e => sm (sel e)] with n hn X hX
  have d0 := H (M.map (φ n)) hn
  have eq : M.map (φ n) *ᵥ (fun e => X e.1 e.2) = X i₀ i₀ • (φ n ∘ fun e => (sel e).elim 1 0) := by
    ext e
    simp only [Matrix.mulVec, M, Matrix.map_apply, Matrix.of_apply, mp, Pi.smul_apply, Function.comp]
    rcases sel e with _ | ⟨g, h, i, j⟩
    · simp [rows, dotProduct]
    have k (g h) : V (g * h) * X * V (g * h)⁻¹ = V g * (A h).map (φ n) * V g⁻¹ * (A g).map (φ n) * X := by
      rw [mul_assoc _ _ X, ← hX g]
      simpa [mul_assoc, c2] using congrArg (V g * · * V g⁻¹) (hX h)
    rw [rows_dot, k, k]; simp [sub_mul]
  have := congrArg ((M.map (φ n)).adjugate *ᵥ ·) eq
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at this
  rw [← eq_inv_smul_iff₀ d0, smul_smul] at this
  generalize (M.map (φ n)).det⁻¹ * X i₀ i₀ = c at this
  refine ⟨c, Matrix.ext fun i j => (congrFun this (i, j)).trans (congrArg (c * ·) ?_)⟩
  rw [Matrix.map_apply, Matrix.of_apply, RingHom.map_mulVec]
  exact congrArg (fun N => (N *ᵥ _) (i, j)) ((φ n).map_adjugate M).symm

end ArtinSoluble.P.Phase.ConjugationScalar
