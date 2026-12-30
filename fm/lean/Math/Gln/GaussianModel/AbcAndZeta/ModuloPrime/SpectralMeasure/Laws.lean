import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Defs
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Saturation.PencilFibre
later_mathlib

open Function Discrete CatZeroCone EuclideanCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

namespace SpectralMeasure

open DigitProfile CenteredFamily IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {W : GaussianModel K} [W.IsModP p] (S : SpectralMeasure W p) {k n : ℕ}
  {a c : DigitProfile} {E : SampleSpace → ZMod (p ^ n)} {ϱ θ : ℝ≥0}

local notation "ζ" => S.filtration n
local notation "P" => nsmulAddMonoidHom

theorem filtration_leAlong_pow_mul (h : ∀ i, i + k < n → a (i + k) ≤ c i) :
    (ζ a).LeAlong ((p : ZMod (p ^ n)) ^ k * ·) (ζ c) := by
  refine (leAlong_of_step (g := P (p ^ k)) fun θ pos => ?_).congr (by simp)
  simp only [S.step_filtration n _ pos, le_digitPart_iff]
  intro i
  rw [Indicator.restrict_nsmul_restrict_nsmul, ← pow_add, add_comm]
  obtain lt | ge := lt_or_ge (i + k) n
  · exact S.restrict_digitPart_le (by grw [h i lt])
  · exact (Indicator.restrict_pow_eq_bot ge).trans_le bot_le

theorem filtration_mono (h : ∀ i < n, a i ≤ c i) : ζ a ≤ ζ c :=
  (S.filtration_leAlong_pow_mul (k := 0) h).congr (by simp)

theorem step_filtration_onAllDigits (γ : Profile) (pos : 0 < θ) :
    (ζ (onAllDigits γ)).step θ = S.part n (γ.superlevelSet θ) := by
  rw [S.step_filtration n _ pos]
  exact (S.digitPart_le_part le_rfl).antisymm
    (S.le_digitPart_iff.2 fun _ => Indicator.restrict_nsmul_le _)

theorem filtration_one : ζ 1 = 1 := by
  refine eq_of_step fun θ pos => (S.step_filtration_onAllDigits 1 pos).trans ?_
  obtain le | lt := le_or_gt θ 1
  · have all : Profile.superlevelSet 1 θ = ⊤ := Subtype.ext (by simp [Profile.superlevelSet, le])
    rw [all, map_top, eq_comm, eq_top_iff, le_step_iff]
    grw [le, one_smul, Indicator.le_one]
  · have none : Profile.superlevelSet 1 θ = ⊥ := Subtype.ext (by simp [Profile.superlevelSet, lt.not_ge])
    rw [none, map_bot, step_eq_bot (by rw [one_smul]) lt]

theorem step_filtration_onLowDigits (γ : Profile) (pos : 0 < θ) :
    (ζ (onLowDigits k γ)).step θ = S.part n (γ.superlevelSet θ) ⊓ .torsion _ p n k := by
  let U (i) := if i < k then γ.superlevelSet θ else ⊥
  have sets (i) : (onLowDigits k γ i).superlevelSet θ = U i := by
    by_cases i < k <;> ext <;> simp [*, U, Profile.superlevelSet, pos.ne']
  have inside : S.digitPart n U ≤ S.part n (γ.superlevelSet θ) :=
    S.digitPart_le_part (by by_cases 0 < k <;> simp [*, U])
  have killed : S.digitPart n U ≤ .torsion _ p n k := by
    simpa [Indicator.le_torsion_iff, U] using S.restrict_digitPart_le (le_refl (U k))
  rw [S.step_filtration n _ pos, funext sets]
  exact (le_inf inside killed).antisymm (S.part_inf_torsion_le_digitPart (by simp +contextual [U]))

theorem filtration_onLowDigits_apply (hk : k ≤ n) (γ : Profile) (hE : Uniform E) :
    ζ (onLowDigits k γ) E = S.filtration k (onAllDigits γ) (reduction p k ∘ E) := by
  have pullback : ζ (onLowDigits k γ) =
      (S.filtration k (onAllDigits γ)).comap _ (isBalanced_reduction hk) :=
        eq_of_step fun θ pos => by
    rw [S.step_filtration_onLowDigits γ pos, ← restrict_eq_comap, step_restrict pos,
      S.step_filtration_onAllDigits γ pos, S.part_inf_torsion hk]
  rw [pullback]
  exact comap_apply _ _ _ hE

theorem restrict_pow {j : ℕ} (le : j + k ≤ n) (γ : Profile) :
    (ζ (onLowDigits (j + k) γ)).restrict (P (p ^ j)) = ζ (onLowDigits k γ) :=
  eq_of_step fun θ pos => by
    simp only [step_restrict pos, S.step_filtration_onLowDigits γ pos]
    rw [← S.restrict_part_pow (Nat.sub_add_cancel le), Indicator.restrict_nsmul_restrict_nsmul,
      ← pow_add, S.restrict_part_pow (k := k) (by omega)]

theorem filtration_add_mul_coneAdd (γ : Profile) {V} (hEV : Uniform (pair E V)) (z) :
    ζ (onLowDigits k γ) (fun ω => E ω + z * V ω) ∔ ζ (onAllDigits γ) V =
      ζ (onLowDigits k γ) E ∔ ζ (onAllDigits γ) V :=
  (leAlong_const_mul_of_le (S.filtration_mono fun i _ μ => by by_cases i < k <;> simp [*]) z).eq hEV

theorem meetAlong_zero_eq_restrict {j : ℕ} (sum : j + k = n) (γ : Profile) :
    (ζ (onAllDigits γ)).meetAlong 0 (P (p ^ k)) = (ζ (onAllDigits γ)).restrict (P (p ^ j)) :=
  eq_of_step fun θ pos => by
    rw [step_meetAlong, step_eq_bot (zero_le _) pos, step_restrict pos,
      S.step_filtration_onAllDigits γ pos, S.restrict_part_pow sum]

local notation "π" => (p : ZMod (p ^ n)) ^ (n - 1)

theorem saturates_filtration_self {γ : Profile} (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = S.scale * μ) :
    Saturates (primeFieldPoint p K) (multiples p (.mulLeft (-π))) (ζ (onAllDigits γ))
      (ζ (onAllDigits γ)) := by
  let U : {U // MeasurableSet U} := ⟨_, measurableSet_support γ.measurable⟩
  let Y := S.part n U ⊓ .torsion _ p n 1
  let c := ζ (onLowDigits 1 γ)
  have killed : Y.restrict (P p) = ⊥ := by
    simpa using (Indicator.le_torsion_iff (k := 1)).1 inf_le_right
  have least : Y.family.leastSaturating p = c := eq_of_step fun θ pos => by
    have sets : ⟨.Ici (θ / S.scale), measurableSet_Ici⟩ ⊓ U = γ.superlevelSet θ := by
      ext μ
      suffices (θ : ℝ) / S.scale ≤ μ ∧ γ μ ≠ 0 ↔ θ ≤ γ μ by simpa [U, Profile.superlevelSet]
      obtain zero | linear := full μ
      · simp [zero, pos.ne']
      · have iff : (θ : ℝ) / S.scale ≤ μ ↔ θ ≤ γ μ := by simp [div_le_iff₀', NeZero.pos, ← linear]
        rw [iff, and_iff_left_of_imp fun le => (pos.trans_le le).ne']
    rw [S.step_leastSaturating pos killed, S.step_filtration_onLowDigits γ pos, ← inf_assoc,
      ← map_inf, sets]
  have self : Saturates (primeFieldPoint p K) (multiples p (-.id _)) c c :=
    least ▸ saturates_leastSaturating_self (congrArg Indicator.family killed)
  have above : c ≤ ζ (onAllDigits γ) :=
    S.filtration_mono fun i _ _ => by by_cases i < 1 <;> simp [*]
  have below : (ζ (onAllDigits γ)).LeAlong (AddMonoidHom.mulLeft π) c :=
    S.filtration_leAlong_pow_mul fun i lt => by simp [show i < 1 by omega]
  have larger : Saturates (primeFieldPoint p K) (multiples p (-.id _)) c (ζ (onAllDigits γ)) :=
    self.mono_right (g := .id _) above
  exact larger.mono_left below (by simp [mul_left_comm])

variable (n) in
theorem inner_filtration (a b : DigitProfile) :
    ⟪ζ a, ζ b⟫ = ∑ i ∈ .range n, ∫ μ, (a i μ * b i μ : ℝ) ∂S.measure := by
  rw [inner_eq_integral, ← Profile.integral_integral_sum_superlevelSet]
  refine setIntegral_congr_fun measurableSet_Ioi fun t pos =>
    setIntegral_congr_fun measurableSet_Ioi fun t' pos' => ?_
  simp only [S.step_filtration n _ (Real.toNNReal_pos.2 pos),
    S.step_filtration n _ (Real.toNNReal_pos.2 pos'), ← digitPart_inf]
  exact S.val_digitPart n (.inf (a.antitone_superlevelSet _) (b.antitone_superlevelSet _))

theorem inner_filtration_add (a b c : DigitProfile) :
    ⟪ζ a, ζ (b + c)⟫ = ⟪ζ a, ζ b⟫ + ⟪ζ a, ζ c⟫ := by
  simp [inner_filtration, mul_add, integral_add, Profile.integrable_mul, Finset.sum_add_distrib]

theorem filtration_add : ζ (a + c) = ζ a ∔ ζ c := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_filtration_add

theorem filtration_smul : ζ (ϱ • a) = ϱ • ζ a := by
  have inner_eq (c) : ⟪ζ (ϱ • a), ζ c⟫ = ϱ * ⟪ζ a, ζ c⟫ := by
    simp [inner_filtration, mul_assoc, integral_const_mul, Finset.mul_sum]
  apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
  simp only [← inner_self, EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right,
    inner_comm (ζ a), inner_eq, two_mul, le_refl]

theorem filtration_zero : ζ 0 = 0 := by
  simpa [EuclideanCone.zero_smul] using S.filtration_smul (ϱ := 0) (a := 0)

theorem inner_filtration_onLowDigits (hk : k ≤ n) {γ : Profile} (eq : ∀ i < k, a i = γ) :
    ⟪ζ a, ζ (onLowDigits k γ)⟫ = k * ‖S.filtration 1 (onAllDigits γ)‖ ^ 2 := by
  rw [inner_filtration, ← Finset.sum_subset (Finset.range_mono hk) (by simp +contextual [not_lt.2])]
  simp +contextual [Finset.mem_range.1, eq, ← inner_self, inner_filtration]

end SpectralMeasure

end ModP
