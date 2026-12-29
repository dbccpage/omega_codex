/-!
# Component repair: raw versus quotient defect, and the 4/3 projection floor

Lean-core statements for the finite parts of the derivation proposals DP-3
and DP-4 (`coda_wdp_derivations_20261006`) over cleared denominators (`Int`).
Zero `Classical.choice`, AuthorityEffect: None.
-/
namespace WitnessedDifference.ComponentRepair

/-- Absolute value on `Int`. -/
def qabs (x : Int) : Int := if x < 0 then -x else x

theorem qabs_nonneg (x : Int) : 0 ≤ qabs x := by
  unfold qabs; split <;> omega

theorem le_qabs (x : Int) : x ≤ qabs x := by
  unfold qabs; split <;> omega

theorem neg_le_qabs (x : Int) : -x ≤ qabs x := by
  unfold qabs; split <;> omega

/-! ## DP-3: raw versus quotient defect -/

/-- `v` is the attained minimum of `f`. -/
def IsMinValue {U : Type} (f : U → Int) (v : Int) : Prop :=
  (∃ u, f u = v) ∧ ∀ u, v ≤ f u

/-- DP-3 weak duality, general form: every lower bound of an objective that
admits `u = 0` is at most its value at `0`. -/
theorem lower_bound_le_raw {U : Type} [Zero U] (f : U → Int) (m : Int)
    (hm : ∀ u, m ≤ f u) : m ≤ f 0 :=
  hm 0

/-- DP-3: the quotient minimum never exceeds the raw value. -/
theorem quot_le_raw {U : Type} [Zero U] (f : U → Int) (v : Int)
    (hv : IsMinValue f v) : v ≤ f 0 :=
  hv.2 0

/-- The weighted `ℓ¹` norm of `Dx + Au = (x + u, x)` with weights `(w₁,w₂)`. -/
def residual (w₁ w₂ x u : Int) : Int := w₁ * qabs (x + u) + w₂ * qabs x

/-- DP-3 countermodel, weights `(1,1)`: `Γraw(1) = 2`. -/
theorem countermodel_raw : residual 1 1 1 0 = 2 := by
  decide

/-- DP-3 countermodel, weights `(1,1)`: `Γquot(1) = 1`, attained at `u = -1`;
the lower bound is the dual vector `z = (0,1)`, which annihilates `im A`. -/
theorem countermodel_quot : IsMinValue (residual 1 1 1) 1 := by
  refine ⟨⟨-1, by decide⟩, ?_⟩
  intro u
  have := qabs_nonneg (1 + u)
  unfold residual
  have h1 : qabs 1 = 1 := rfl
  omega

/-- DP-3: the dual vector `z = (0,1)` annihilates `Au = (u,0)` and pairs to
`1` with `Dx = (1,1)`. -/
theorem countermodel_dual (u : Int) : 0 * u + 1 * 0 = (0 : Int) ∧
    0 * (1 : Int) + 1 * 1 = 1 := by
  constructor <;> omega

/-- DP-3: the zero tests agree on the countermodel. `Dx = 0` iff `x = 0`, and
`Dx = Au` for some `u` iff `x = 0`. -/
theorem countermodel_zero_tests (x : Int) :
    ((x, x) = ((0 : Int), (0 : Int)) ↔ x = 0) ∧
      ((∃ u : Int, (x, x) = (u, (0 : Int))) ↔ x = 0) := by
  constructor
  · constructor
    · intro h; exact congrArg Prod.fst h
    · intro h; rw [h]
  · constructor
    · rintro ⟨u, h⟩; exact congrArg Prod.snd h
    · intro h; exact ⟨0, by rw [h]⟩

/-- DP-3: the raw and quotient values differ although the zero tests agree. -/
theorem countermodel_values_differ :
    residual 1 1 1 0 = 2 ∧ IsMinValue (residual 1 1 1) 1 ∧ (1 : Int) < 2 :=
  ⟨countermodel_raw, countermodel_quot, by decide⟩

/-- DP-3: weights `(2,3)` give raw value `5` and quotient value `3`. -/
theorem weighted_countermodel :
    residual 2 3 1 0 = 5 ∧ IsMinValue (residual 2 3 1) 3 := by
  refine ⟨by decide, ⟨-1, by decide⟩, ?_⟩
  intro u
  have := qabs_nonneg (1 + u)
  have h1 : qabs 1 = 1 := rfl
  unfold residual
  omega

/-! ## DP-4: the 4/3 floor for rank-one projectors onto `span(1,1,1)` (scaled by 3) -/

/-- The `3`-scaled `ℓ¹` norm of column `j` of `I - e aᵀ`: `|3 - a_j| + 2|a_j|` where `a_j = 3 * α_j`. -/
def colNorm (aj : Int) : Int := qabs (3 - aj) + 2 * qabs aj

/-- DP-4: each scaled column norm is at least `3 + a_j`. -/
theorem colNorm_ge (aj : Int) : 3 + aj ≤ colNorm aj := by
  have h1 := le_qabs (3 - aj)
  have h2 := le_qabs aj
  unfold colNorm
  omega

/-- DP-4: some column of `3(I - e aᵀ)` (with `a₁ + a₂ + a₃ = 3`) has `ℓ¹` norm at least `4` (i.e. `4/3` unscaled). -/
theorem some_column_ge_four_thirds (a₁ a₂ a₃ : Int) (hsum : a₁ + a₂ + a₃ = 3) :
    4 ≤ colNorm a₁ ∨ 4 ≤ colNorm a₂ ∨ 4 ≤ colNorm a₃ := by
  have h1 := colNorm_ge a₁
  have h2 := colNorm_ge a₂
  have h3 := colNorm_ge a₃
  if hc1 : 4 ≤ colNorm a₁ then
    exact Or.inl hc1
  else if hc2 : 4 ≤ colNorm a₂ then
    exact Or.inr (Or.inl hc2)
  else
    exact Or.inr (Or.inr (by omega))

/-- DP-4: the floor `4` (`4/3` unscaled) is attained at `a = (1,1,1)` (`(1/3,1/3,1/3)` unscaled). -/
theorem uniform_column_norm : colNorm 1 = 4 := by
  decide

/-- The `ℓ¹` norm of a vector of `Int³`. -/
def norm3 (v₁ v₂ v₃ : Int) : Int := qabs v₁ + qabs v₂ + qabs v₃

/-- DP-4: for `3x = (3,0,0)` and the uniform projector, `3 Lx = (2,-1,-1)`, of norm `4`. -/
theorem repaired_example_norm :
    norm3 (3 - 1) (0 - 1) (0 - 1) = 4 := by
  decide

/-- DP-4: the scaled distance of `3x = (3,0,0)` to `R` is `3`, attained at `t = 0`. -/
theorem example_distance_to_R :
    IsMinValue (fun t : Int => norm3 (3 - t) (0 - t) (0 - t)) 3 := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro t
  have h1 := le_qabs (3 - t)
  have h2 := neg_le_qabs (0 - t)
  have h3 := qabs_nonneg (0 - t)
  dsimp [norm3]
  omega

/-- DP-4: on the example the repair increases the scaled defect from `3` to `4` (ratio `4/3`). -/
theorem example_ratio :
    3 * norm3 (3 - 1) (0 - 1) (0 - 1) = 4 * 3 := by
  decide

/-- DP-4 two-dimensional control: `C = (1/2)[[1,1],[1,1]]`, `x = (3,1)`,
`Lx = (1,-1)` has norm `2`, equal to the distance of `x` to `span(1,1)`. -/
theorem planar_control :
    qabs (3 - 2) + qabs (1 - 2) = 2 ∧
      IsMinValue (fun t : Int => qabs (3 - t) + qabs (1 - t)) 2 := by
  refine ⟨by decide, ⟨1, by decide⟩, ?_⟩
  intro t
  have h1 := le_qabs (3 - t)
  have h2 := neg_le_qabs (1 - t)
  dsimp
  omega

end WitnessedDifference.ComponentRepair
