import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open Complex
noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSeriesBound
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SatakeSystemBackground

theorem tensor_singleton_one₃ (a : Multiset ℂ) : ten a {1} = a := by
  unfold ten
  simp only [mul_one, Multiset.map_singleton]
  rw [show (fun z : ℂ => ({z} : Multiset ℂ)) = fun z => {id z} from rfl, Multiset.bind_singleton, Multiset.map_id]

theorem pieri_one : Pieri (n := 1) ({1} : Multiset ℂ) (fun _ => (1 : ℂ)) := by
  refine ⟨by simp, by simp, fun l hl => absurd (fun i j _ => by rw [Subsingleton.elim i j]) hl, ?_⟩
  intro l _ i hi
  interval_cases i <;> simp [Multiset.esymm, Finset.card_powersetCard, Multiset.powersetCard_one]

theorem eul_erase (a : Multiset ℂ) (z X : ℂ) (hz : z ∈ a) : eulerFactorPolynomial a X = (1 - z * X) * eulerFactorPolynomial (a.erase z) X := by
  conv_lhs => rw [← Multiset.cons_erase hz]
  simp [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons]

theorem eul_bound (b : Multiset ℂ) (X : ℂ) (r : ℝ) (hX : ‖X‖ ≤ r) :
    ‖eulerFactorPolynomial b X‖ ≤ (b.map fun w => 1 + ‖w‖ * r).prod := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  induction b using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons w b ih =>
    simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [norm_mul]
    have h1 : ‖1 - w * X‖ ≤ 1 + ‖w‖ * r := by
      calc ‖1 - w * X‖ ≤ ‖(1 : ℂ)‖ + ‖w * X‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ * ‖X‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖w‖ * r := by gcongr
    have h2 : 0 ≤ (b.map fun w => 1 + ‖w‖ * r).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        positivity
    exact mul_le_mul h1 ih (norm_nonneg _) (by positivity)

theorem am_gm_inequality (u w P l : ℝ) (hP : 0 < P) (hl : 0 < l) : u * w ≤ (l * u ^ 2 / P + P * w ^ 2 / l) / 2 := by
  have key : (l * u ^ 2 / P + P * w ^ 2 / l) / 2 - u * w = (l * u - P * w) ^ 2 / (2 * l * P) := by
    field_simp; ring
  have : 0 ≤ (l * u - P * w) ^ 2 / (2 * l * P) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem series_bound (c : ℕ → ℂ) (Q : ℝ) (hQ : 0 < Q) (hs : Summable fun j => ‖c j‖ ^ 2 / Q ^ j) (X : ℂ)
    (hX : Q * ‖X‖ ^ 2 < 1) (l : ℝ) (hl : 0 < l) :
    Summable (fun j => c j * X ^ j) ∧
      ‖∑' j, c j * X ^ j‖ ≤ l / 2 * (∑' j, ‖c j‖ ^ 2 / Q ^ j) + 1 / (2 * l) * (1 - Q * ‖X‖ ^ 2)⁻¹ := by
  have h0 : 0 ≤ Q * ‖X‖ ^ 2 := by positivity
  have hb : HasSum (fun j => l / 2 * (‖c j‖ ^ 2 / Q ^ j) + 1 / (2 * l) * (Q * ‖X‖ ^ 2) ^ j)
      (l / 2 * (∑' j, ‖c j‖ ^ 2 / Q ^ j) + 1 / (2 * l) * (1 - Q * ‖X‖ ^ 2)⁻¹) :=
    (hs.hasSum.mul_left (l / 2)).add ((hasSum_geometric_of_lt_one h0 hX).mul_left (1 / (2 * l)))
  have hle : ∀ j, ‖c j * X ^ j‖ ≤ l / 2 * (‖c j‖ ^ 2 / Q ^ j) + 1 / (2 * l) * (Q * ‖X‖ ^ 2) ^ j := by
    intro j
    have hP : 0 < Q ^ j := pow_pos hQ j
    have := am_gm_inequality ‖c j‖ (‖X‖ ^ j) (Q ^ j) l hP hl
    rw [norm_mul, norm_pow]
    have e : (l * ‖c j‖ ^ 2 / Q ^ j + Q ^ j * (‖X‖ ^ j) ^ 2 / l) / 2 =
        l / 2 * (‖c j‖ ^ 2 / Q ^ j) + 1 / (2 * l) * (Q * ‖X‖ ^ 2) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j, pow_mul]
      field_simp
    linarith
  exact ⟨Summable.of_norm_bounded hb.summable hle, tsum_of_norm_bounded hb hle⟩

theorem exists_params_mul_lt (A K S : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hS : 0 < S) :
    ∃ t l : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 < l ∧ (l / 2 * A * (1 - t) + 1 / (2 * l)) * K < S := by
  set l := (K + 1) / S with hl
  have hl0 : 0 < l := by positivity
  set E := K * l * A with hE
  have hE0 : 0 ≤ E := by positivity
  set d := S / (E + S + 1) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < 1 := by rw [hd, div_lt_one (by positivity)]; linarith
  have hEd : E * d ≤ S := by
    rw [hd, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨1 - d, l, by linarith, by linarith, hl0, ?_⟩
  have e1 : (l / 2 * A * (1 - (1 - d)) + 1 / (2 * l)) * K = E * d / 2 + K * S / (2 * (K + 1)) := by
    rw [hE, hl]; field_simp; ring
  rw [e1]
  have e2 : K * S / (2 * (K + 1)) < S / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

end GeneralLinearForms.Proofs₂.JacquetShalikaSeriesBound
