import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.ProjectionsAndTails
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.OrdersOfMagnitude
import Gln.GaussianModel.AbcAndZeta.Lift.Residue.OneDigit
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  EuclideanCone.Ultralimit InterpolationProblem
open scoped NNReal RealInnerProductSpace

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : HeightScales F n} {κ : ℝ≥0}

section ProximalPoint

variable {x : S.Cone}

variable (κ x) in
theorem exists_isGradientOn_inner_sub :
    ∃ y, IsGradientOn .univ (fun w => ⟪x, w⟫ - κ * S.ht w) y := by
  have bound (w) : ⟪x, w⟫ - κ * S.ht w ≤ ‖x‖ * ‖w‖ := by
    grw [← ht_nonneg, mul_zero, sub_zero, inner_le_norm_mul_norm]
  refine exists_isGradientOn (by fun_prop) bound (fun t w => ?_) fun w w' => ?_
  · simp only [EuclideanCone.inner_smul_right, lipschitzHeight_smul]
    ring
  · grw [ht, ht, ht, lipschitzHeight_coneAdd_le, ← inner_add_inner_le]
    exact le_of_eq (by ring)

variable (κ x) in
noncomputable def proximalPoint : S.Cone := (exists_isGradientOn_inner_sub κ x).choose

local notation "y" => proximalPoint κ x

variable (κ x) in
theorem isGradientOn_proximalPoint : IsGradientOn .univ (fun w => ⟪x, w⟫ - κ * S.ht w) y :=
  Exists.choose_spec _

theorem dist_sq_add_le : dist x y ^ 2 + 2 * (κ * S.ht y) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  linarith [dist_sq_eq x y, (isGradientOn_proximalPoint κ x).norm_sq_le]

theorem norm_proximalPoint_le : ‖y‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (EuclideanCone.norm_nonneg _)
  linarith [dist_sq_add_le (κ := κ) (x := x), sq_nonneg (dist x y),
    mul_nonneg κ.coe_nonneg (ht_nonneg (w := y))]

theorem two_mul_ht_le : 2 * (κ * S.ht x) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 + (κ * S.Λ) ^ 2 := by
  grw [← dist_sq_add_le,
    show S.ht x ≤ S.ht y + S.Λ * dist x y from lipschitzHeight_le_add_dist]
  linarith [two_mul_le_add_sq (κ * S.Λ : ℝ) (dist x y)]

theorem add_dist_add_ht_smul_le {ρ : ℝ} (x_le : ‖x‖ ≤ ρ) (short : ρ ≤ S.U) (ε : ℝ≥0) :
    ε * ‖y‖ ^ 2 - S.U ^ 2 * ε ^ 2 + ρ * dist (ε • y) ((2⁻¹ : ℝ≥0) • x) + κ * S.ht (ε • y) ≤
      (2⁻¹ : ℝ≥0) * ρ ^ 2 := by
  have short_y : ‖y‖ ≤ S.U := norm_proximalPoint_le.trans (x_le.trans short)
  have near : ρ * dist (ε • y) ((2⁻¹ : ℝ≥0) • x) ≤
      (2⁻¹ : ℝ≥0) * ρ ^ 2 - ε * ⟪x, y⟫ + (ε * S.U) ^ 2 := by
    have nonneg := EuclideanCone.norm_nonneg y
    grw [mul_comm ρ, dist_smul_mul_le x_le (ε • y) (by norm_num), EuclideanCone.inner_smul_right,
      EuclideanCone.norm_smul, short_y]
    exact le_of_eq (by push_cast; ring)
  have value : ‖y‖ ^ 2 ≤ ⟪x, y⟫ - κ * S.ht y := (isGradientOn_proximalPoint κ x).norm_sq_le
  have price : S.ht (ε • y) = ε * S.ht y := lipschitzHeight_smul ..
  linear_combination near + (ε : ℝ) * value + (κ : ℝ) * price

end ProximalPoint

variable {𝒞 : InterpolationProblem S.Cone} {h : ℝ} {τ : ℝ≥0}

open Classical in
variable (𝒞) in
noncomputable def heightPenalizedInterpolation (hκ : κ * S.Λ ≤ (1 : ℝ)) {𝒩 : Finset (OnePoint (𝓞 F))}
    (few : (#𝒩 : ℝ) ≤ 2 * S.V ^ 21)
    (small : ∀ s ∈ 𝒩, house ((s.elim 0 id : 𝓞 F) : F) ≤ Real.exp (S.U ^ 4))
    {r : OnePoint (𝓞 F) → ℝ≥0} (sum_le : ∑ s ∈ 𝒩, (r s : ℝ) ≤ 3 * S.U * S.V ^ 7) :
    InterpolationProblem S.Cone where
  fibre s := proximalPoint (if s ∈ 𝒩 then κ else 0) (𝒞.fibre s)
  norm := 𝒞.norm
  degree := 𝒞.degree + 1 / S.V ^ 7
  IsCondition s y b := s ∈ 𝒩 ∧ ‖y‖ ≤ r s ∧
    ∃ y' b', 𝒞.IsCondition s y' b' ∧ b + 𝒞.norm * dist y y' + κ * S.ht y ≤ b'
  isCondition_mono := fun ⟨mem, short, y', b', test, near⟩ le =>
    ⟨mem, short, y', b', test, by grw [le, near]⟩
  norm_fibre_le s := norm_proximalPoint_le.trans (𝒞.norm_fibre_le s)
  sum_sub_le_inner {C _ s y c u} tests apart off := by
    choose mem short y' c' tests near using tests
    have notMem : ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
      fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq)
    have seen := 𝒞.sum_sub_le_inner tests apart off
    grw [inner_comm, inner_le_inner_add_of_dist_le (dist_harderNarasimhanFibre_le _ y ..), ← near,
      inner_comm, 𝒞.norm_fibre_le u, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at seen
    set w := harderNarasimhanFibre (markedPointEmbedding apart) y (u : F)
    have law : (if ↑u ∈ 𝒩 then κ else 0 :) * S.ht w ≤
        κ * ∑ i, S.ht (y i) + 1 / S.V ^ 7 := by
      split_ifs with inside
      · have card_le : Fintype.card C ≤ #𝒩 := card_le_card_of_injOn s (fun i _ => mem i) apart.injOn
        have norms : ∑ i, ‖y i‖ ≤ ∑ s ∈ 𝒩, (r s : ℝ) := sum_le_sum_of_injOn s apart.injOn
          (image_subset_iff.2 fun i _ => mem i) (fun i _ => short i) (by simp)
        have nonneg := sum_nonneg fun i (_ : i ∈ univ) => EuclideanCone.norm_nonneg (y i)
        have pos := S.Λ_pos
        let H : ℝ≥0 := .mk _ (Real.exp_nonneg (S.U ^ 4))
        have log_le : Real.log (2 * H) ≤ 2 + S.U ^ 4 := by
          simp [H, Real.log_mul, Real.log_le_self]
        grw [ht, lipschitzHeight_harderNarasimhanFibre_le (N := H) (fun _ => rfl) notMem
          (Real.one_le_exp (by positivity)) (Option.rec (small u inside) fun i => small _ (mem i)),
          mul_add, add_le_add_iff_left, log_le, (le_div_iff₀ pos).2 hκ, norms, sum_le, card_le, few]
        exact S.scales.le_monomial
      · simpa using by positivity [sum_nonneg fun i (_ : i ∈ univ) => ht_nonneg (w := y i)]
    refine le_trans ?_ ((isGradientOn_proximalPoint ..).le_inner w trivial)
    linear_combination seen + law

theorem exists_card_eq_notMem {m : ℕ} (m_le : (m + 8 : ℝ) ≤ 2 * S.V ^ 21)
    {𝒱 : Finset (OnePoint (𝓞 F))} (few : #𝒱 ≤ 7) : ∃ T : Finset (𝓞 F), #T = m + 1 ∧
      (∀ s ∈ T, ↑s ∉ 𝒱) ∧ ∀ s ∈ T, house (s : F) ≤ Real.exp (S.U ^ 4) := by
  classical
  obtain ⟨T, subset, card_eq⟩ := ((range (m + 8)).image Nat.cast \ 𝒱.image (·.elim 0 id) :
    Finset (𝓞 F)).exists_subset_card_eq (n := m + 1) <| by
      grw [← le_card_sdiff, card_image_of_injective _ Nat.cast_injective, card_image_le, few]
      simp
  refine ⟨T, card_eq, fun _ hs mem => (mem_sdiff.1 (subset hs)).2 (mem_image.2 ⟨_, mem, rfl⟩),
    fun s hs => ?_⟩
  obtain ⟨k, lt, rfl⟩ := mem_image.1 (mem_sdiff.1 (subset hs)).1
  calc house ((k : 𝓞 F) : F) = k := by simp [house]
    _ ≤ m + 8 := mod_cast (mem_range.1 lt).le
    _ ≤ S.J := m_le.trans S.scales.le_monomial
    _ ≤ _ := S.J_le_exp.trans (Real.exp_le_exp.2 S.scales.le_monomial)

open Classical in
theorem exists_limitBundleFiltration_ht_le (exact : 𝒞.HasFullContact 2⁻¹) (short : 𝒞.norm ≤ S.U)
    (light : h ≤ S.U ^ 4) (hτ : τ ≤ S.U) (hκ : κ * S.Λ ≤ (1 : ℝ)) {𝒱 : Finset (OnePoint (𝓞 F))}
    (few : #𝒱 ≤ 7) (small : ∀ s ∈ 𝒱, house ((s.elim 0 id : 𝓞 F) : F) ≤ Real.exp (S.U ^ 4)) :
    ∃ ζ : LimitBundleFiltration S.Cone,
      (∃ s : 𝓞 F, 2 * (κ * S.ht (𝒞.fibre s)) ≤ 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 + (κ * S.Λ) ^ 2) ∧
      (∀ (o : S.Cone) b, (∀ s : 𝓞 F, b ≤ ⟪𝒞.fibre s, o⟫) → b - κ * S.ht o ≤ ⟪ζ, .const o⟫) ∧
      ζ.MeetsConditions (𝒞.IsInfoCondition h 𝒱 τ) (𝒞.degree + 1 / S.V ^ 6) := by
  let N := S.V ^ 7
  have N_eq : N = (S.V : ℝ) ^ 7 := Nat.cast_pow ..
  have m_le : ((N ^ 3 : ℕ) + 8 : ℝ) ≤ 2 * S.V ^ 21 := by
    push_cast [N]
    exact S.scales.le_monomial
  obtain ⟨T, card_eq, off, T_le⟩ := exists_card_eq_notMem m_le few
  let 𝒩 := T.image (↑) ∪ 𝒱
  have card_le : (#𝒩 : ℝ) ≤ 2 * S.V ^ 21 :=
    m_le.trans' (mod_cast by grw [card_union_le, card_image_le, card_eq, few])
  let ε := (N : ℝ≥0)⁻¹ ^ 2
  let r (s) := ε * S.U + if s ∈ 𝒱 then (S.U : ℝ≥0) ^ 3 else 0
  have sum_le := calc ∑ s ∈ 𝒩, (r s : ℝ)
    _ = #𝒩 * (S.U / S.V ^ 14) + #𝒱 * S.U ^ 3 := by
        simp [r, ε, N, 𝒩, sum_add_distrib, apply_ite NNReal.toReal, ← pow_mul, inv_mul_eq_div]
    _ ≤ 3 * S.U * S.V ^ 7 := by
        grw [card_le, few, Nat.cast_ofNat]
        exact S.scales.le_monomial
  let 𝒟 := heightPenalizedInterpolation 𝒞 hκ card_le
      (forall_mem_union.2 ⟨forall_mem_image.2 T_le, small⟩) sum_le
  have mem {s} (hs : s ∈ T) : ↑s ∈ 𝒩 := mem_union_left _ (mem_image_of_mem _ hs)
  have fibre_eq {s} (hs : s ∈ T) : 𝒟.fibre s = proximalPoint κ (𝒞.fibre s) :=
    congrArg (proximalPoint · _) (if_pos (mem hs))
  have tests (s) (hs : s ∈ T) :
      𝒟.IsCondition s (ε • 𝒟.fibre s) (ε * ‖𝒟.fibre s‖ ^ 2 - S.U ^ 2 * ε ^ 2) := by
    refine ⟨mem hs, ?_, _, _, exact.isCondition s,
      fibre_eq hs ▸ add_dist_add_ht_smul_le (𝒞.norm_fibre_le s) short ε⟩
    grw [EuclideanCone.norm_smul, (𝒟.norm_fibre_le s).trans short]
    simp [r, off s hs]
  have views {s z b} (test : 𝒞.IsInfoCondition h 𝒱 τ s z b) :
      𝒟.IsCondition s z b ∧ s ∈ 𝒱 ∧ ‖z‖ ^ 2 ≤ (S.U ^ 3) ^ 2 := by
    have bound : ‖z‖ ^ 2 ≤ (S.U ^ 3) ^ 2 := by
      grw [test.norm_sq_le, light, hτ]
      simp [← pow_add, ← pow_mul]
    have norm_le : ‖z‖ ≤ S.U ^ 3 := le_of_sq_le_sq bound (by positivity)
    obtain ⟨test, node, -⟩ := test
    refine ⟨⟨mem_union_right _ node, norm_le.trans ?_, _, _, test, ?_⟩, node, bound⟩
    · simpa [r, mem_coe.1 node] using by positivity
    · simp [ht, lipschitzHeight_smul_info]
  have V_pos : 0 < S.V := Nat.cast_pos.1 (S.scales.pos_of_isMonomial : (0 : ℝ) < S.V)
  have error := calc 𝒟.degree + (N ^ 3 : ℕ) * (S.U ^ 2 * ε ^ 2) +
        #𝒱 ^ 2 * (S.U ^ 3) ^ 2 / ((N ^ 3 : ℕ) * ε)
    _ = 𝒞.degree + (1 + S.U ^ 2 + #𝒱 ^ 2 * S.U ^ 6) / S.V ^ 7 := by
        push_cast [show 𝒟.degree = 𝒞.degree + 1 / S.V ^ 7 from rfl, ε, N]
        field
    _ ≤ 𝒞.degree + 1 / S.V ^ 6 := by
        grw [few, add_le_add_iff_left, Nat.cast_ofNat]
        exact S.scales.le_monomial
  obtain ⟨ζ, hζ, meets, s, hs, long⟩ :=
    exists_isMean_meetsConditions (by positivity) (by positivity)
    off card_eq tests views (by positivity) error
  refine ⟨ζ, ⟨s, ?cheap⟩, fun o b le => hζ.le_inner fun s => ?sees, meets⟩
  case cheap =>
    grw [two_mul_ht_le, long, fibre_eq hs, ← 𝒞.norm_fibre_le s]
    all_goals exact EuclideanCone.norm_nonneg _
  case sees =>
    refine le_trans ?_ ((isGradientOn_proximalPoint ..).le_inner o trivial)
    grw [le s, ite_le_sup, sup_of_le_left zero_le]
    exact ht_nonneg

end DigitHeight.HeightScales
