import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.OneDigit
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.Fractions
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone FastGrowingBounds
  RealFiltration MetricLattice Filter Topology EuclideanCone
open LocalComparison (Margins gridLevel abs_gridLevel_le)
open scoped NNReal RealInnerProductSpace

noncomputable section

open CatZeroCone in
theorem RealFiltration.submodularGap_inner_nonneg {L : Type*} [CompleteMetricLattice L]
    {x y z : RealFiltration L} (h : ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫) :
    0 ≤ submodularGap (⟪·, z⟫) x y := by
  have sorted : (x ⊓ y) ∔ (x ⊔ y) = x ∔ y := by
    simpa [translate_zero] using sort_shift_coneAdd (x := x) (y := y) 0
  have le : ⟪z, x ⊓ y⟫ + ⟪z, x ⊔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫ := by grw [inner_add_inner_le, sorted, h]
  simp only [submodularGap, inner_comm _ z]
  linarith

theorem Finset.fold_induction_count {κ τ : Type*} {α : κ → Type*} {op : ∀ k, α k → α k → α k}
    [∀ k, Std.Commutative (op k)] [∀ k, Std.Associative (op k)] {P : ℕ → (∀ k, α k) → Prop}
    {m a} {f : τ → ∀ k, α k} {s : Finset τ} (base : P m a)
    (step : ∀ t ∈ s, ∀ {j b}, P j b → P (j + 1) fun k => op k (f t k) (b k)) :
    P (m + #s) fun k => s.fold (op k) (a k) (f · k) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons t s _ ih =>
    rw [forall_mem_cons] at step
    simpa only [fold_cons, card_cons, add_assoc] using step.1 (ih step.2)

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  [DecidableEq C] {dep : C → ℕ} (X : JetScales R n dep)

local notation "𝒰" => stageUltrafilter F

namespace JetScales

open HeightScales

abbrev N : ℝ := X.errorRatio / 2 ^ 31

abbrev Corner : Type := WittIndex dep ⊕ WittIndex dep → Fin (X.errorRatio ^ 2)

variable {X} in
abbrev Corner.level (c : X.Corner) : WittIndex dep ⊕ WittIndex dep → ℝ :=
  (gridLevel X.errorRatio <| c ·)

abbrev window (c : X.Corner) (k : Stage F) :
    DistributionFiltrations dep (C → ℤ_[k.2.p]) ((X.fibre k.2.toResiduePoint).M.Sub Unit) :=
  ⟨fun z β => X.modelDigits k z (Pi.single β 1) 0, X.modelDigits k 0 0,
    c.level ∘ .inl, c.level ∘ .inr, X.errorRatio / 2⟩

end JetScales

structure DualityLevels (c : X.Corner) (o : ∀ k : Stage F, C → ℤ_[k.2.p]) where
  stage : Stage F
  unit : ℕ
  unit_pos : 0 < unit
  jetDuality : JetDuality stage.2.p dep X.N (Fintype.card (WittIndex dep)) unit (X.window c stage)
    (o stage) (1 / (40 * X.errorRatio ^ (10 * Fintype.card (WittIndex dep) + 1)))

namespace JetScales

open HeightScales

theorem eventually_exists_dualityLevels (o) :
    ∀ᶠ k in 𝒰, ∀ a : ℕ, ∃ c, ∃ Y : DualityLevels X c o, Y.stage = k ∧ a ≤ Y.unit := by
  let b := Fintype.card (WittIndex dep)
  obtain ⟨j, ρ_eq⟩ := X.exists_errorRatio_eq
  filter_upwards [eventually_le_depth F (X.errorRatio ^ 3 + n), eventually_le_depth F j,
    eventually_le_prime (X.errorRatio ^ (10 * b) * dyadicScale ·), X.eventually_hasStandardDigit]
    with k deep j_le mul_le standard a
  let P : Margins := ⟨b, n, n + a, X.errorRatio, k.2.p ^ (n + a) * dyadicScale k.1⟩
  have le_ρ := X.thousand_le_errorRatio
  have cube_le : (X.errorRatio : ℝ) ^ 3 ≤ dyadicScale k.1 := by
    rw [dyadicScale]
    exact_mod_cast (le_self_add.trans deep).trans k.1.lt_two_pow_self.le
  have hP : P.IsAdmissible k.2.p :=
    { b_pos := @Fintype.card_pos _ _ X.nonempty_wittIndex
      n_pos := X.depth_pos
      n_le := le_self_add
      mul_le_ρ := X.mul_le_errorRatio
      le_σ := by grw [cube_le, mul_comm]
      σ_le := (le_inv_mul_iff₀ (by positivity)).2 <| by grw [mul_left_comm, mul_le, pow_succ] }
  obtain ⟨c, ⟨duality⟩⟩ := X.exists_jetDuality k hP rfl (le_add_self.trans deep) standard
    rfl (X.depth_mem · |>.2) (X.smallIntegers.uniform_uniformModel k) (o k)
  let δ := k.2.p ^ (n + a) * 2 ^ (k.1 - j + 1)
  have δ_eq : δ = 10 * P.Δ := by
    push_cast [δ, P, Margins.Δ, dyadicScale, ρ_eq, pow_succ, pow_sub₀ (2 : ℝ) two_ne_zero j_le]
    field
  have prime : k.2.p.Prime := Fact.out
  have large : a ≤ δ := le_mul_of_le_of_one_le
    (le_add_self.trans (Nat.lt_pow_self prime.one_lt).le) Nat.one_le_two_pow
  refine ⟨c, ⟨k, δ, by positivity [prime.pos], ?_⟩, rfl, large⟩
  convert duality using 1
  rw [Margins.relLowerBound]
  field

variable {X} {c : X.Corner} {θ γ : ℝ}

omit [DecidableEq C] in
theorem N_mem : X.N ∈ Set.Icc 0 X.N := ⟨by positivity, le_rfl⟩

omit [DecidableEq C] in
theorem abs_div_le (l : ℝ) : |l / (X.errorRatio / 2)| ≤ |l| := by
  have le_ρ : (1000 : ℝ) ≤ X.errorRatio := mod_cast X.thousand_le_errorRatio
  rw [abs_div]
  exact div_le_self (abs_nonneg l) (le_abs.2 (.inl (by linarith)))

variable {κ b : WittIndex dep → ℝ≥0} {η : X.Cone} {m m' : ℕ} {E E' : X.FiltrationsModP}
  {o z : ∀ k : Stage F, C → ℤ_[k.2.p]}

local notation "P" => X.window c

variable (η m E) in
def HasSmallResidualHeight : Prop :=
  ∃ T, X.smallIntegers.ReducesAddingUniformNoise E T ∧ residualHeight X.u η T ≤ m * X.J

variable (X) in
abbrev HasSmallHeight := HasSmallResidualHeight (X := X) 0

theorem HasSmallResidualHeight.mono (h : HasSmallResidualHeight η m E) (le : m ≤ m') :
    HasSmallResidualHeight η m' E :=
  have J_pos := X.J_pos
  h.imp fun _ => .imp_right (·.trans (by grw [le]))

theorem HasSmallResidualHeight.translate (h : HasSmallResidualHeight η m E) {l : ℝ}
    (hl : |l| ≤ X.U ^ 2) :
    HasSmallResidualHeight η (m + 1) fun k => (E k).translate l :=
  let ⟨_, name, tight⟩ := h
  ⟨_, name.translate l, by grw [residualHeight_translate_le hl, tight, Nat.cast_succ, add_one_mul]⟩

theorem HasSmallHeight.sup_and_inf (h : X.HasSmallHeight m E) (h' : X.HasSmallHeight m' E') :
    X.HasSmallHeight (m + m') (E ⊔ E') ∧ X.HasSmallHeight (m + m') (E ⊓ E') := by
  obtain ⟨⟨T, name, low⟩, T', name', low'⟩ := And.intro h h'
  have sum : residualHeight X.u 0 T + residualHeight X.u 0 T' ≤ (m + m' : ℕ) * X.J := by
    grw [low, low', Nat.cast_add, add_mul]
  exact residualHeight_sup_and_inf_le.imp (⟨_, name.sup name', ·.trans sum⟩)
    (⟨_, name.inf name', ·.trans sum⟩)

omit [DecidableEq C] in
variable (X) in
theorem meanLogAbs_u : meanLogAbs ((X.u : 𝓞 F) : F) = X.J := by simp [X.log_eq]

variable (X) in
def HasPoleOrderLE (z : ∀ k : Stage F, ℤ_[k.2.p]) (t : ℝ≥0) : Prop :=
  ∃ i : ℕ, i ≤ t ∧ ∃ N ∈ R.logHouseBall ((i + 1) * X.J),
    ∀ᶠ k in 𝒰, X.u ^ i * z k = k.2.toPadicInt N

theorem hasSmallResidualHeight_weightGE (hb : ∀ β, b β ≤ X.Q) (hγ : γ ∈ Set.Icc 0 X.N) :
    HasSmallResidualHeight (X := X) η 3 fun k => (P k).weightGE b γ := by
  have term (β) : |b β * c.level (.inr β)| ≤ X.Q * (X.errorRatio ^ 2 / 2 ^ 31) := by
    grw [abs_mul, NNReal.abs_eq, hb β, abs_gridLevel_le, NNReal.coe_natCast]
  have index : |-(∑ β, b β * c.level (.inr β) + γ) / (X.errorRatio / 2)| ≤ X.U ^ 2 := by
    grw [abs_div_le, abs_neg, abs_add_le, abs_of_nonneg hγ.1, hγ.2, abs_sum_le_sum_abs, term,
      sum_const, nsmul_eq_mul, card_univ]
    exact X.scales.le_monomial
  refine .translate ⟨_, reducesAddingUniformNoise_weightPoint hb, ?_⟩ index
  have J_pos := X.J_pos
  grw [residualHeight_le_zero, residualHeight_zero, ht_weightPoint_le hb, norm_weightPoint_le hb]
  exact X.scales.le_monomial (y := 2 * X.J)

theorem HasSmallResidualHeight.inf (hκ : ∀ β, κ β ≤ X.Q)
    (h : HasSmallResidualHeight (X.weightPoint κ) m E)
    (h' : HasSmallResidualHeight (X.weightPoint κ) m' E')
    (gap : ∀ k, 0 ≤ submodularGap (⟪·, X.modelDigits k 0 0 κ⟫) (E k) (E' k)) :
    HasSmallResidualHeight (X.weightPoint κ) (2 * (m + m')) (E ⊓ E') := by
  obtain ⟨⟨T, name, tight⟩, T', name', tight'⟩ := And.intro h h'
  have η_name := reducesAddingUniformNoise_weightPoint hκ
  set η := X.weightPoint κ
  have gap_limit : 0 ≤ submodularGap (⟪·, η⟫) T T' := ge_of_tendsto'
    ((((name.tendsto_inner η_name).add (name'.tendsto_inner η_name)).sub
      ((name.sup name').tendsto_inner η_name)).sub ((name.inf name').tendsto_inner η_name)) gap
  have meet : residualHeight X.u η (T ⊓ T') + X.J * submodularGap (⟪·, η⟫) T T' ≤
      2 * (residualHeight X.u η T + residualHeight X.u η T') := by
    simpa [submodularGap, BusemannPairing.zero_right, X.log_eq] using
      residualHeight_inf_add_le (X.meanLogAbs_u.trans_le X.scales.le_monomial)
        (ht_weightPoint_le hκ)
        (norm_weightPoint_le hκ) isCoprime_one_right (by simp [X.J_pos]) (ξ := 0) (by simp)
  refine ⟨T ⊓ T', name.inf name', ?_⟩
  push_cast
  linarith [mul_nonneg X.J_pos.le gap_limit]

theorem hasSmallResidualHeight_distributionsAt (hκ : ∀ β, κ β ≤ X.Q) {I}
    (poles : ∀ β ∈ I, X.HasPoleOrderLE (z · β.1) (κ β)) (hθ : θ ∈ Set.Icc 0 X.N) :
    HasSmallResidualHeight (X := X) (X.weightPoint κ) X.baseError fun k =>
      (P k).distributionsAt (z k) I θ := by
  choose D _ flat steps using fun k => IsFlat.exists_isDistributive <|
    (X.spectralMeasure k).isFlat_range_piFiltration
      (shear (PadicInt.toZModPow k.1 <| z k ·.1) ∘ X.smallIntegers.uniformModel _)
  have weights (k b) : (X.modelDigits k 0 0 b).StepsIn (D k) := by
    rw [← modelDigits_zero_left (z := z k)]
    exact steps k _ ⟨_, rfl⟩
  have le_ρ := X.thousand_le_errorRatio
  let Good (j) (E : X.FiltrationsModP) :=
    HasSmallResidualHeight (X.weightPoint κ) (X.errorRatio ^ (j + 1)) E ∧ ∀ k, (E k).StepsIn (D k)
  have grows (j) : 2 * (X.errorRatio ^ 1 + X.errorRatio ^ (j + 1)) ≤ X.errorRatio ^ (j + 2) :=
    calc _ ≤ 2 * (X.errorRatio ^ (j + 1) + X.errorRatio ^ (j + 1)) := by
          grw [Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 j)]
      _ = 4 * X.errorRatio ^ (j + 1) := by ring
      _ ≤ X.errorRatio * X.errorRatio ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have inf {j E E'} (h : Good 0 E) (h' : Good j E') : Good (j + 1) fun k => E k ⊓ E' k := by
    obtain ⟨⟨tight, E_steps⟩, tight', E'_steps⟩ := And.intro h h'
    have gap (k) : 0 ≤ submodularGap (⟪·, X.modelDigits k 0 0 κ⟫) (E k) (E' k) :=
      submodularGap_inner_nonneg <| (flat k).subset_commutant (weights k κ) (E_steps k) (E'_steps k)
    exact ⟨(tight.inf hκ tight' gap).mono (grows j),
      fun k a => (D k).inf_mem (E_steps k a) (E'_steps k a)⟩
  have weight (β) {j : ℝ≥0} (le : j ≤ X.Q) : Good 0 fun k => (P k).weightGE (Pi.single β j) 0 :=
    ⟨(hasSmallResidualHeight_weightGE (by grind [zero_le]) ⟨le_rfl, N_mem.1⟩).mono (by lia),
      fun k => (weights k _).translate _⟩
  have zero : Good 0 fun _ => 0 := by
    simpa [DistributionFiltrations.weightGE, modelDigits_zero,
      RealFiltration.translate_zero] using weight X.nonempty_wittIndex.some zero_le
  let b := Fintype.card (WittIndex dep)
  have b_le : b ≤ X.Q := by linarith [X.card_le_errorRatio, X.errorRatio_le]
  have ambient : Good (0 + b) fun k => (P k).ambient :=
    fold_induction_count zero fun β _ _ _ => inf (weight β (mod_cast b_le))
  have order (β) (hβ : β ∈ I) :
      Good 0 fun k => ((P k).x (z k) β).translate ((θ - (P k).A β) / (P k).q) := by
    obtain ⟨i, hi, N, hN, eq⟩ := poles β hβ
    have line : HasSmallResidualHeight (X := X) (X.weightPoint κ) (12 * (b * n ^ 2)) fun k =>
        (P k).x (z k) β :=
      ⟨_, reducesAddingUniformNoise_linePoint (pow_ne_zero i (mod_cast X.u_ne_zero)) (by simpa using eq),
        residualHeight_linePoint_le hκ hi hN⟩
    have index : |(θ - c.level (.inl β)) / (X.errorRatio / 2)| ≤ X.U ^ 2 := by
      grw [abs_div_le, abs_sub, abs_of_nonneg hθ.1, hθ.2, abs_gridLevel_le]
      exact X.scales.le_monomial
    have budget : 12 * (b * n ^ 2) + 1 ≤ X.errorRatio ^ 1 := by
      lia [show 100 * (b * n ^ 2) ≤ X.errorRatio from X.mul_sq_le_errorRatio]
    exact ⟨(line.translate index).mono budget, fun k => .translate (steps k _ ⟨_, rfl⟩) _⟩
  have meet : Good (0 + b + #I) fun k => (P k).distributionsAt (z k) I θ :=
    fold_induction_count ambient fun β hβ _ _ => inf (order β hβ)
  have count : 0 + b + #I + 1 ≤ 3 * b := by
    lia [show #I ≤ b from card_le_univ I,
      show 0 < b from @Fintype.card_pos _ _ X.nonempty_wittIndex]
  exact meet.1.mono (Nat.pow_le_pow_right (by omega) count)

theorem hasSmallHeight_weightGE (hb : b ≤ 1) (hγ : γ ∈ Set.Icc 0 X.N) :
    X.HasSmallHeight X.baseError fun k => (P k).weightGE b γ :=
  have le : X.errorRatio ≤ X.baseError :=
    Nat.le_self_pow (by lia [@Fintype.card_pos _ _ X.nonempty_wittIndex]) _
  .mono (hasSmallResidualHeight_weightGE (fun β => (hb β).trans X.one_le_Q) hγ)
    (by linarith [X.thousand_le_errorRatio])

theorem hasSmallHeight_distributionsAt {I} (small : ∀ β ∈ I, X.HasPoleOrderLE (z · β.1) 0)
    (hθ : θ ∈ Set.Icc 0 X.N) :
    X.HasSmallHeight X.baseError fun k => (P k).distributionsAt (z k) I θ := by
  have zero : X.weightPoint 0 = 0 := by
    simpa [EuclideanCone.zero_smul] using! weightPoint_mul (X := X) 0 0
  rw [HasSmallHeight, ← zero]
  exact hasSmallResidualHeight_distributionsAt (fun _ => zero_le) small hθ

variable (X z) in
structure HasPolesAndNumerator (T : Finset (WittIndex dep)) (τ : C → ℝ≥0) (c₀ : C) : Prop where
  hasPoleOrderLE : ∀ β ∈ T, X.HasPoleOrderLE (z · β.1) (X.Q * τ β.1)
  τ_le : τ ≤ 1
  first_mem : X.firstWittCoord c₀ ∈ T
  exists_numerator : ∃ j : ℕ, 0 < j ∧ j = X.Q * τ c₀ ∧ ∃ M : 𝓞 F,
    HasDominantDenominator M (X.u ^ j) ∧ ∀ᶠ k in 𝒰, X.u ^ j * z k c₀ = k.2.toPadicInt (X.u ^ j + M)

theorem mul_relMean_lt {τ : C → ℝ≥0} (τ_le : τ ≤ 1) {c₀} {M : 𝓞 F} {j : ℕ} (j_pos : 0 < j)
    (j_eq : j = X.Q * τ c₀) (far : HasDominantDenominator M (X.u ^ j)) {T Y K : X.Cone}
    (m_pos : 0 < m) (tight : residualHeight X.u (X.weightPoint fun β => X.Q * τ β.1) T ≤ m * X.J)
    (Y_low : residualHeight X.u 0 Y ≤ m * X.J) (K_low : residualHeight X.u 0 K ≤ m * X.J)
    {a a' l l' l'' : ℝ} (small : l - l' = 1 / 2 ^ 30) (hg : a' - a ∈ Set.Icc 0 1)
    (gap : l - l'' + 4 / X.errorRatio ≤ (a' - a) * τ c₀) :
    let ζ := X.weightPoint (τ ·.1)
    let ξ := X.linePoint (X.firstWittCoord c₀)
    T ≤ ζ.translate l ⊓ (ξ (X.u ^ j) (X.u ^ j + M)).translate a → (T ⊔ Y) ⊓ ζ.translate l' ≤ Y →
      K ∈ Set.Icc (Y ⊓ ζ.translate l'' ⊔ Y ⊓ (ξ 1 0).translate a') Y →
        X.Q * T.relMean K < X.errorRatio * (X.Q * T.relMean Y + 8 * m) := by
  intro ζ ξ T_le heavy mem
  have poles (β : WittIndex dep) : X.Q * τ β.1 ≤ X.Q := mul_le_of_le_one_right' (τ_le β.1)
  have j_le : j ≤ X.Q := mod_cast j_eq.trans_le (poles (X.firstWittCoord c₀))
  obtain ⟨coprime, le_ν, ν_le⟩ := isCoprime_and_meanLogAbs_mem ⟨j_pos, j_le⟩ far
  set ν := meanLogAbs ((X.u ^ j + M : 𝓞 F) : F)
  have J_pos := X.J_pos
  have rule : ((a' - a) * ν - (l - l'') * (X.Q * X.J)) * (T ⊓ Y).relMean K ≤
      3 * ((l - l') * (X.Q * X.J)) * T.relMean Y + 15 * (m * X.J) := by
    let η := X.weightPoint fun β => X.Q * τ β.1
    have η_eq : η = (X.Q : ℝ≥0) • ζ := weightPoint_mul _ (τ ·.1)
    have ⟨short, low⟩ : ‖ξ 1 0‖ ≤ X.U ^ 2 ∧ X.ht (ξ 1 0) ≤ X.J / X.U ^ 24 :=
      norm_le_and_ht_linePoint_one_zero_le
    have congruent : (X.divisorPairing (X.u ^ j + M)).defect (ξ (X.u ^ j) (X.u ^ j + M)) (ξ 1 0) ≤
        X.J / X.U ^ 7 := defect_linePoint_le rfl j_le far
    have liouville : ((a' - a) * ν - (l - l'') * (X.Q * X.J)) * (T ⊓ Y).relMean K ≤
        3 * ((l - l') * (X.Q * X.J)) * T.relMean Y + (6 * residualHeight X.u η T +
          7 * residualHeight X.u 0 Y + 2 * residualHeight X.u 0 K) :=
      X.meanLogAbs_u ▸ mul_relMean_le (X.meanLogAbs_u.trans_le X.scales.le_monomial)
        (ht_weightPoint_le poles) (norm_weightPoint_le poles) coprime ν_le short η_eq low congruent
        T_le heavy mem
    linarith
  have le_ρ : (1000 : ℝ) ≤ X.errorRatio := mod_cast X.thousand_le_errorRatio
  let r : ℝ := X.Q / X.errorRatio
  have one_le : 1 ≤ r := (one_le_div (by positivity)).2 (mod_cast X.errorRatio_le)
  have slope := calc 2 * r * X.J
    _ ≤ (X.Q * (4 / X.errorRatio) - (a' - a)) * X.J := by
        gcongr
        linarith [hg.2, show X.Q * (4 / X.errorRatio) = 4 * r by ring]
    _ ≤ (X.Q * ((a' - a) * τ c₀ - (l - l'')) - (a' - a)) * X.J := by
      grw [← gap, add_sub_cancel_left]
    _ = (a' - a) * ((j - 1) * X.J) - (l - l'') * (X.Q * X.J) := by
        rw [show (j : ℝ) = X.Q * τ c₀ from mod_cast j_eq]
        ring
    _ ≤ (a' - a) * ν - (l - l'') * (X.Q * X.J) := by grw [le_ν]; exact hg.1
  have ⟨nonneg, nonneg'⟩ := And.intro (T.relMean_nonneg Y) ((T ⊓ Y).relMean_nonneg K)
  grw [← slope, small] at rule
  replace rule : 2 * r * (T ⊓ Y).relMean K ≤ 3 * (1 / 2 ^ 30 * X.Q) * T.relMean Y + 15 * m :=
    le_of_mul_le_mul_right (by linarith) J_pos
  calc _ = X.Q * T.relMean Y + X.errorRatio / 2 * (2 * r * (T ⊓ Y).relMean K) := by
        simp [Ultralimit.relMean, inf_assoc, mem.2, r, field]
    _ ≤ X.Q * T.relMean Y + X.errorRatio / 2 * (3 * (1 / 2 ^ 30 * X.Q) * T.relMean Y + 15 * m) := by
        grw [rule]
    _ < _ := by nlinarith only [le_ρ, Nat.cast_pos (α := ℝ).2 m_pos, mul_nonneg X.Q.cast_nonneg nonneg]

theorem mul_relVal_distributionsAt_le {I τ c₀} (x : X.HasPolesAndNumerator o I τ c₀) {g : ℝ}
    (hg : g ∈ Set.Icc 0 X.N) (gap : γ + 2 * Fintype.card (WittIndex dep) ≤ g * τ c₀)
    (hm : X.baseError ≤ m) {Y} (hY : X.HasSmallHeight m Y) :
    let Z (t : ℝ) : X.FiltrationsModP := fun k => (P k).weightGE (τ ·.1) t
    let E : X.FiltrationsModP := fun k => (P k).distributionsAt (o k) I 0
    let K := Y ⊓ Z γ ⊔ Y ⊓ fun k => (P k).distributionsAt 0 {X.firstWittCoord c₀} g
    X.HasSmallHeight m K → (∀ᶠ k in 𝒰, (P k).ambient ≤ Z 0 k) →
      (∀ k, Y k ∈ Set.Icc (Z X.N k ⊓ (P k).ambient) (P k).ambient) →
      ∀ᶠ k in 𝒰,
        X.Q * relVal (E k) (K k) ≤ X.errorRatio * (X.Q * relVal (E k) (Y k) + 8 * m) := by
  intro Z E K hK inside mem
  set β := X.firstWittCoord c₀
  obtain ⟨j, j_pos, j_eq, M, far, fraction⟩ := x.exists_numerator
  obtain ⟨T, E_name, tight⟩ : HasSmallResidualHeight (X.weightPoint fun β => X.Q * τ β.1) m E :=
    (hasSmallResidualHeight_distributionsAt
      (fun β => mul_le_of_le_one_right' (x.τ_le β.1)) x.hasPoleOrderLE
      ⟨le_rfl, N_mem.1⟩).mono hm
  obtain ⟨⟨Y₀, Y_name, Y_low⟩, K₀, K_name, K_low⟩ := And.intro hY hK
  let a (θ : ℝ) := (θ - c.level (.inl β)) / (X.errorRatio / 2)
  let l (t : ℝ) := -(∑ β : WittIndex dep, τ β.1 * c.level (.inr β) + t) / (X.errorRatio / 2)
  let ζ := X.weightPoint (τ ·.1)
  let ξ' := X.linePoint β (X.u ^ j) (X.u ^ j + M)
  let ξ := X.linePoint β 1 0
  have Z_name (t) : X.smallIntegers.ReducesAddingUniformNoise (Z t) (ζ.translate (l t)) :=
    (reducesAddingUniformNoise_weightPoint fun β => (x.τ_le β.1).trans X.one_le_Q).translate (l t)
  have o_name : X.smallIntegers.ReducesAddingUniformNoise (fun k => ((P k).x (o k) β).translate (a 0))
      (ξ'.translate (a 0)) :=
    (reducesAddingUniformNoise_linePoint (mod_cast far.pos.ne') (by simpa using fraction)).translate _
  have zero_name : X.smallIntegers.ReducesAddingUniformNoise (fun k => ((P k).x 0 β).translate (a g))
      (ξ.translate (a g)) := (reducesAddingUniformNoise_linePoint one_ne_zero (by simp)).translate _
  choose E_le E_high using fun k => DistributionFiltrations.le_distributionsAt_iff.1 (le_refl (E k))
  have below : ∀ᶠ k in 𝒰, E k ≤ Z 0 k ⊓ ((P k).x (o k) β).translate (a 0) :=
    inside.mono fun k inside => le_inf ((E_le k).trans inside) (E_high k _ x.first_mem)
  have T_le : T ≤ ζ.translate (l 0) ⊓ ξ'.translate (a 0) := E_name.le ((Z_name 0).inf o_name) below
  have inf_le (k) : (E k ⊔ Y k) ⊓ Z X.N k ≤ Y k := by
    grw [sup_le (E_le k) (mem k).2, inf_comm, (mem k).1]
  have heavy : (T ⊔ Y₀) ⊓ ζ.translate (l X.N) ≤ Y₀ :=
    ((E_name.sup Y_name).inf (Z_name _)).le Y_name (.of_forall inf_le)
  have order (k) : Y k ⊓ ((P k).x 0 β).translate (a g) ≤ Y k ⊓ (P k).distributionsAt 0 {β} g :=
    le_inf inf_le_left (DistributionFiltrations.le_distributionsAt_iff.2
      ⟨inf_le_of_left_le (mem k).2, by simpa only [mem_singleton, forall_eq] using! inf_le_right⟩)
  have K_mem : K₀ ∈ Set.Icc (Y₀ ⊓ ζ.translate (l γ) ⊔ Y₀ ⊓ ξ.translate (a g)) Y₀ :=
    ⟨((Y_name.inf (Z_name γ)).sup (Y_name.inf zero_name)).le K_name
      (.of_forall fun k => sup_le_sup_left (order k) _), K_name.le Y_name (by simp [K])⟩
  have ρ_pos : (0 : ℝ) < X.errorRatio := by positivity [X.thousand_le_errorRatio]
  have a_sub : a g - a 0 = g / (X.errorRatio / 2) := by ring
  have l_sub (t) : l 0 - l t = t / (X.errorRatio / 2) := by ring
  have small : l 0 - l X.N = 1 / 2 ^ 30 := by
    rw [l_sub]
    field
  have order_mem : a g - a 0 ∈ Set.Icc 0 1 := by
    have g_le : g ≤ X.errorRatio / 2 := by linarith [show g ≤ X.errorRatio / 2 ^ 31 from hg.2]
    rw [a_sub]
    exact ⟨by positivity [hg.1], div_le_one_of_le₀ g_le (by positivity)⟩
  have slope := calc l 0 - l γ + 4 / X.errorRatio
    _ = (γ + 2 * 1) / (X.errorRatio / 2) := by
        rw [l_sub]
        field
    _ ≤ g * τ c₀ / (X.errorRatio / 2) := by
        grw [← gap, ← (@Fintype.card_pos _ _ X.nonempty_wittIndex).nat_succ_le, Nat.cast_one]
    _ = (a g - a 0) * τ c₀ := by rw [a_sub, div_mul_eq_mul_div]
  have m_pos : 0 < m := hm.trans_lt' (by positivity [X.thousand_le_errorRatio])
  have limit : X.Q * T.relMean K₀ < X.errorRatio * (X.Q * T.relMean Y₀ + 8 * m) :=
    mul_relMean_lt x.τ_le j_pos j_eq far m_pos (tight := tight) (Y_low := Y_low) (K_low := K_low)
      (small := small) (hg := order_mem) (gap := slope) T_le heavy K_mem
  have left : Tendsto (fun k => X.Q * relVal (E k) (K k)) 𝒰 (𝓝 (X.Q * T.relMean K₀)) :=
    (E_name.tendsto_relVal K_name).const_mul _
  have right : Tendsto (fun k => X.errorRatio * (X.Q * relVal (E k) (Y k) + 8 * m)) 𝒰
      (𝓝 (X.errorRatio * (X.Q * T.relMean Y₀ + 8 * m))) :=
    (((E_name.tendsto_relVal Y_name).const_mul _).add_const _).const_mul _
  exact (left.eventually_lt right limit).mono fun _ => le_of_lt

end JetScales

end WittVanishing
