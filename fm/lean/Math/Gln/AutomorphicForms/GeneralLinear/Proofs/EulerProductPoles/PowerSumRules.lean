import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.TensorPowerSums

open GeneralLinearForms.SatakeSystemBackground
noncomputable section
namespace GeneralLinearForms.Proofs₂.PowerSumRules

theorem exteriorSquare_map_pow (a : Multiset ℂ) (j : ℕ) : exteriorSquareParameters (a.map (· ^ j)) = (exteriorSquareParameters a).map (· ^ j) := by
  simp only [exteriorSquareParameters, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def, Multiset.prod_map_pow, Multiset.map_id']

theorem asaiParameter_map_pow (a : Multiset ℂ) (x y : ℂ) (j : ℕ) :
    asP (a.map (· ^ j)) (x ^ j) (y ^ j) = (asP a x y).map (· ^ j) := by
  simp only [asP, sym2, exteriorSquare_map_pow, Multiset.map_add, Multiset.map_map, Function.comp_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> exact Multiset.map_congr rfl fun w _ => by ring

theorem asaiParameter_add_swap (a : Multiset ℂ) (x y : ℂ) :
    asP a x y + asP a y x = (ten a a).map (· * x) + (ten a a).map (· * y) := by
  rw [tensor_self_eq_symSquare_add_exteriorSquare]
  simp only [asP, Multiset.map_add]
  abel

theorem powerSum_asaiParameter (a : Multiset ℂ) (x y : ℂ) (j : ℕ) :
    ((asP a x y).map (· ^ j)).sum = x ^ j * ((a.map (· ^ (2 * j))).sum + ((exteriorSquareParameters a).map (· ^ j)).sum) +
      y ^ j * ((exteriorSquareParameters a).map (· ^ j)).sum := by
  simp only [asP, sym2, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_right, pow_mul]
  ring

theorem powerSum_asaiParameter_sub_swap (a : Multiset ℂ) (x y : ℂ) (j : ℕ) :
    ((asP a x y).map (· ^ j)).sum - ((asP a y x).map (· ^ j)).sum = (x ^ j - y ^ j) * (a.map (· ^ (2 * j))).sum := by
  rw [powerSum_asaiParameter, powerSum_asaiParameter]
  ring

theorem card_asaiParameter (a : Multiset ℂ) (x y : ℂ) : (asP a x y).card = a.card * a.card := by
  rw [← tensor_card, tensor_self_eq_symSquare_add_exteriorSquare]
  simp [asP]

theorem norm_lt_of_mem_exteriorSquare (a : Multiset ℂ) (t : ℝ) (hz : ∀ z ∈ a, ‖z‖ ^ 2 < t) (u : ℂ) (hu : u ∈ exteriorSquareParameters a) : ‖u‖ < t := by
  simp only [exteriorSquareParameters, Multiset.mem_map, Multiset.mem_powersetCard] at hu
  obtain ⟨s, ⟨hle, hc⟩, rfl⟩ := hu
  obtain ⟨p, r, rfl⟩ := Multiset.card_eq_two.1 hc
  have hp := hz p (Multiset.mem_of_le hle (by simp))
  have hr := hz r (Multiset.mem_of_le hle (by simp))
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, norm_mul]
  nlinarith [sq_nonneg (‖p‖ - ‖r‖)]

theorem norm_lt_of_mem_asaiParameter (a : Multiset ℂ) (x y : ℂ) (t : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ∀ z ∈ a, ‖z‖ ^ 2 < t) :
    ∀ z ∈ asP a x y, ‖z‖ < t := by
  intro w hw
  simp only [asP, Multiset.mem_add, Multiset.mem_map] at hw
  rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [norm_mul, hx, mul_one]
    simp only [sym2, Multiset.mem_add, Multiset.mem_map] at hu
    rcases hu with ⟨z, hz', rfl⟩ | hu
    · rw [norm_pow]; exact hz z hz'
    · exact norm_lt_of_mem_exteriorSquare a t hz u hu
  · rw [norm_mul, hy, mul_one]
    exact norm_lt_of_mem_exteriorSquare a t hz u hu

theorem main : GeneralLinearForms.EulerProductPoles.St_ps :=
  ⟨powerSum_tensor₄, tensor_map_pow, tensor_card, tensor_self_eq_symSquare_add_exteriorSquare, asaiParameter_map_pow, asaiParameter_add_swap, powerSum_asaiParameter_sub_swap, card_asaiParameter, norm_lt_of_mem_asaiParameter⟩

end GeneralLinearForms.Proofs₂.PowerSumRules
