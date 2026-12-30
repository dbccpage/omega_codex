import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Distributive
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Constants
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset Fintype Function Discrete LocalComparison MetricLattice CompleteMetricLattice
  CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

theorem RealFiltration.step_coneAdd_le {L : Type*} [CompleteMetricLattice L]
    {u v : RealFiltration L} {J : L} {a b s : ℝ} (hu : u.step a ≤ J) (hv : v.step b ≤ J)
    (le : a + b ≤ s) : (u ∔ v).step s ≤ J :=
  ((u ∔ v).antitone_step le).trans ((step_coneAdd_le_sup ..).trans (sup_le hu hv))

noncomputable abbrev LocalComparison.Margins.outsideCell (P : Margins) {B L : Type*}
    [CompleteMetricLattice L] (z : B ⊕ B → RealFiltration L) (t : B → RealFiltration L)
    (a : B ⊕ B → ℝ) : L :=
  ⨆ β, (t β).step (a (.inl β) + (a (.inl β) - P.N)) ⊔
    (z (.inl β) ∔ z (.inr β)).step (a (.inl β) + a (.inr β) + P.Δ / 8)

namespace LocalComparison.Margins.IsAdmissible

open RealFiltration

variable {P : Margins} {p : ℕ} [NeZero p] (hP : P.IsAdmissible p)
include hP

variable {B : Type*} [Fintype B] (card_le : card B ≤ P.b)
include card_le

theorem chebyshev_add_unionBound_lt [DecidableEq B] :
    5 * (8 * P.b * P.n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 +
      card (B ⊕ B → Fin P.ρ) * (P.ρ ^ 2 : ℕ) ^ card (B ⊕ B) * (2 * P.relLowerBound) + P.b / P.ρ <
      (2 ^ 23)⁻¹ ^ 2 := by
  have σ_pos := hP.σ_pos
  have v_pos := hP.relLowerBound_pos
  have one_le_ρ : (1 : ℝ) ≤ P.ρ := by linarith [hP.le_ρ]
  have choices : (card (B ⊕ B → Fin P.ρ) * (P.ρ ^ 2 : ℕ) ^ card (B ⊕ B) : ℝ) ≤ P.ρ ^ (6 * P.b) := by
    grw [card_fun, card_sum, Fintype.card_fin, ← card_le]
    exact mod_cast le_of_eq (by ring)
  grw [choices]
  let A : ℝ := 2 ^ 60 * (P.b * P.n) ^ 2
  have le_A : 2 ^ 60 * (P.b * P.n : ℝ) ≤ A := by
    unfold A
    gcongr
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le hP.one_le_b hP.one_le_n) two_ne_zero
  have b_le : P.b ≤ A := by
    grw [← le_A, ← hP.one_le_n, ← one_le_pow₀ one_le_two, one_mul, mul_one]
  have large : 2 ^ 20 * A ≤ P.ρ / 2 ^ 46 := by
    rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_right_comm, ← pow_add, ← pow_add]
    exact mod_cast hP.mul_le_ρ
  calc _ = (40 * (2 ^ 60 * (P.b * P.n : ℝ)) + P.b) / P.ρ + 2 / P.ρ ^ (4 * P.b) := by
        unfold N relLowerBound
        field
    _ < 2 ^ 20 * A / P.ρ := by
        grw [← le_self_pow₀ one_le_ρ (by positivity [hP.b_pos]), ← add_div, le_A]
        clear_value A
        gcongr
        linarith only [b_le, hP.one_le_b]
    _ ≤ _ := by
        grw [large]
        exact le_of_eq (by field)

theorem exists_columns_cell_probability_ge [Nonempty B] {L τ : Type*} [CompleteMetricLattice L]
    [Fintype τ] (rows_le : card τ ≤ 4 * P.b) (x y h w : B → τ) {f : τ → Fin P.ρ → RealFiltration L}
    {K} (flat : IsFlat K) (mem : ∀ t i, f t i ∈ K) (short : ∀ t i, ‖f t i‖ ^ 2 ≤ P.n * P.σ ^ 2)
    (sum_short : ∀ t, ‖coneSum univ (f t)‖ ^ 2 ≤ P.ρ * (P.n * P.σ ^ 2))
    (often : (2 ^ 23)⁻¹ ^ 2 ≤ relVal ⊤ (⨆ β, ⨅ j, (f (w β) j).step (-(8 * P.N))) + P.b / P.ρ) :
    let Z (i : B ⊕ B → Fin P.ρ) (α) := f (α.elim x y) (i α)
    let T (i : B ⊕ B → Fin P.ρ) (β) :=
      f (x β) (i (.inl β)) ∔ f (h β) (i (.inl β)) ∔ f (w β) (i (.inr β))
    ∃ i, ∃ k : B ⊕ B → Fin (P.ρ ^ 2), letI a (α) := gridLevel P.ρ (k α) * (10 * P.Δ)
      2 * P.relLowerBound ≤ relVal (⨅ α, (Z i α).step (a α)) (P.outsideCell (Z i) (T i) a) := by
  classical
  intro Z T
  obtain ⟨D, distrib, flat, steps⟩ := flat.exists_isDistributive
  have ⟨σ_pos, N_pos, le_ρ⟩ : _ ∧ _ ∧ _ := ⟨hP.σ_pos, hP.N_pos, hP.le_ρ⟩
  have : NeZero P.ρ := ⟨Nat.cast_ne_zero.1 (by positivity : (P.ρ : ℝ) ≠ 0)⟩
  have : Nonempty τ := .map x ‹_›
  let u (q : τ × Option (Fin P.ρ)) := q.2.elim (coneSum univ (f q.1)) (f q.1)
  have u_mem : ∀ q, (u q).StepsIn D
    | (t, none) => coneSum_induction_on (P := fun _ (x : RealFiltration L) => x.StepsIn D) _
        flat.zero_mem fun i _ _ _ _ => flat.coneAdd_mem (steps _ (mem t i))
    | (t, some i) => steps _ (mem t i)
  have high_mem : ⨆ β, ⨅ j, (f (w β) j).step (-(8 * P.N)) ∈ D :=
    D.supClosed.iSup_mem_of_nonempty fun _ => D.infClosed.iInf_mem_of_nonempty fun _ =>
      steps _ (mem ..) _
  have total := calc ∑ q, ‖u q‖ ^ 2
    _ = ∑ t, (‖coneSum univ (f t)‖ ^ 2 + ∑ i, ‖f t i‖ ^ 2) := by simp [sum_prod_type, u]
    _ ≤ 8 * P.b * P.n * P.ρ * P.σ ^ 2 := by
        grw [sum_short, short, sum_const, card_univ, rows_le]
        simp only [sum_const, Finset.card_fin]
        exact le_of_eq (by ring)
  let δ := 2 * P.N / P.ρ
  have grid : (P.ρ ^ 2 : ℕ) * δ = 2 * (P.ρ * P.N) := by
    push_cast [δ]
    field
  have δ_le : δ ≤ P.Δ / 16 := by
    simp only [δ, N, Δ]
    field_simp
    norm_num
  have level_eq (k : ℕ) : gridLevel P.ρ k * (10 * P.Δ) = k * δ - P.ρ * P.N := by
    simp only [gridLevel, δ, N, Δ]
    field
  simp only [level_eq]
  have count : 5 * (∑ q, ‖u q‖ ^ 2) / (P.ρ * P.N) ^ 2 +
      card (B ⊕ B → Fin P.ρ) * (P.ρ ^ 2 : ℕ) ^ card (B ⊕ B) * (2 * P.relLowerBound) <
      relVal ⊤ (⨆ β, ⨅ j, (f (w β) j).step (-(8 * P.N))) := by
    grw [total]
    linarith [hP.chebyshev_add_unionBound_lt card_le]
  refine exists_le_relVal_iInf_step (by positivity) distrib u_mem high_mem grid
    (fun i α => (α.elim x y, some (i α))) (fun i => P.outsideCell (Z i) (T i))
    (fun V J c ne low range values => ?_) count
  have above (q) : V ≤ (u q).step (c q) := (values q).1
  have below (q) : (u q).step (c q + δ) ≤ J := (values q).2
  have lt {u : RealFiltration L} {a b} (le : V ≤ u.step a) (ge : u.step b ≤ J) : a < b :=
    lt_of_not_ge fun b_le => ne (le.trans ((u.antitone_step b_le).trans ge))
  have sum_lt (t) : ∑ i, c (t, some i) < c (t, none) + δ :=
    lt (le_step_coneSum fun i => above (t, some i)) (below (t, none))
  have le_sum (t) : c (t, none) ≤ ∑ i, (c (t, some i) + δ) := le_of_forall_gt fun a gt =>
    lt (above (t, none)) (step_coneSum_le (below <| ⟨t, some ·⟩) a gt)
  have near (β) : ∃ i, c (h β, some i) < c (x β, some i) + δ + 2 * P.N := by
    suffices ∑ i, c (h β, some i) < ∑ i, (c (x β, some i) + δ + 2 * P.N) by
      simpa using exists_lt_of_sum_lt this
    rw [sum_add_distrib, sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith [sum_lt (h β), le_sum (x β), range (h β, none), range (x β, none)]
  have small (β) : ∃ j, c (w β, some j) < -(8 * P.N) := by
    by_contra! high
    have whole : V ≤ ⨅ j, (f (w β) j).step (-(8 * P.N)) :=
      le_iInf fun j => (above (w β, some j)).trans (antitone_step _ (high j))
    exact ne (whole.trans (iSup_le_iff.1 low β))
  choose i near using near
  choose j small using small
  have Δ_le := hP.Δ_le_N
  have upper (t i) : (f t i).step (c (t, some i) + δ) ≤ J := below (t, some i)
  refine ⟨Sum.elim i j, iSup_le fun β => ?_⟩
  let a := c (x β, some (i β))
  let a' := c (y β, some (j β))
  have triple : (f (x β) (i β) ∔ f (h β) (i β) ∔ f (w β) (j β)).step (a + (a - P.N)) ≤ J :=
    step_coneAdd_le (step_coneAdd_le (upper ..) (upper ..) le_rfl) (upper ..)
      (by linarith [near β, small β])
  have pair : (f (x β) (i β) ∔ f (y β) (j β)).step (a + a' + P.Δ / 8) ≤ J :=
    step_coneAdd_le (upper ..) (upper ..) (by linarith)
  exact sup_le triple pair

end LocalComparison.Margins.IsAdmissible

open IsValuedAction in
theorem ModP.CenteredFamily.card_mul_relVal_le {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {W : GaussianModel K} [W.IsModP p] {Γ ι : Type} [Fintype Γ] [Nonempty Γ] [Fintype ι]
    [DecidableEq ι] (w : CenteredFamily W.M.Filtration Γ) {Q : SampleSpace → Option ι → Γ}
    (hQ : Uniform Q)
    (c : ℝ) : card ι * relVal (⨅ i, (w (Q · (some i))).step c) ((w (Q · none)).step c) ≤ 1 := by
  let C (q) := (w (Q · q)).step c
  suffices ∀ s : Finset ι, #s * relVal (s.inf (C ∘ some)) (C none) ≤ 1 - val (s.inf (C ∘ some)) by
    simpa [inf_univ_eq_iInf] using! (this univ).trans (sub_le_self _ (val_nonneg _))
  refine cons_induction (by simp [W.M.val_top_unit]) fun i s notMem ih => ?_
  obtain ⟨g, hg⟩ := hQ.exists_smul_eq (hQ.subfamily (Equiv.swap (some i) none).injective)
  have moved (q) : g • C q = C (Equiv.swap (some i) none q) :=
    congrArg (RealFiltration.step
      · c) ((w.smul_apply_eq_apply_smul g (hQ.apply q)).trans congr(w ($hg · q)))
  have fixed : g • s.inf (C ∘ some) = s.inf (C ∘ some) := (map_finset_inf (orderIso g) ..).trans <|
    inf_congr rfl fun j mem => (moved _).trans (by rw [Equiv.swap_apply_of_ne_of_ne] <;> grind)
  have same : relVal (s.inf (C ∘ some)) (C none) = relVal (s.inf (C ∘ some)) (C (some i)) := by
    rw [← relVal_smul g, fixed, moved, Equiv.swap_apply_right]
  calc _ ≤ #s * relVal (s.inf (C ∘ some)) (C none) + relVal (s.inf (C ∘ some)) (C (some i)) := by
        grw [card_cons, inf_cons, relVal_mono inf_le_right le_rfl, ← same,
          Nat.cast_succ, add_one_mul]
    _ ≤ _ := by
        grw [ih]
        simp [relVal, inf_comm]

namespace ModP.SpectralMeasure

open DigitProfile RealFiltration

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
    (S : SpectralMeasure W p)

structure HasStandardDigit (γ : Profile) (σ : ℝ) : Prop where
  norm_eq : ‖S.filtration 1 (onAllDigits γ)‖ = σ
  le_relVal Z : (2 ^ 23)⁻¹ ^ 2 ≤ relVal ⊤ ((S.filtration 1 (onAllDigits γ) Z).step (-(σ / 2 ^ 27)))

variable {γ : Profile} {B : Type} [Fintype B] [Nonempty B] {m : B → ℕ} {P : Margins}
  {E : SampleSpace → B ⊕ B → ZMod (p ^ P.n)}

local notation "ζ" j:max => S.filtration P.n (onLowDigits j γ)
local notation "x" => fun β => (ζ (m β + 1)) (E · (Sum.inl β))
local notation "y" => fun β => S.filtration P.n (onAllDigits γ) (E · (Sum.inr β))
local notation "l" => fun β => (ζ (m β + 1)) fun ω => E ω (Sum.inl β) + p ^ m β * E ω (Sum.inr β)

open IsValuedAction in
theorem exists_cell_probability_ge (hE : Uniform E) (hP : P.IsAdmissible p)
    (depth_le : ∀ β, m β + 1 ≤ P.n) (card_le : card B ≤ P.b)
    (digit : S.HasStandardDigit γ P.σ) :
    ∃ k : B ⊕ B → Fin (P.ρ ^ 2), letI a (α) := gridLevel P.ρ (k α) * (10 * P.Δ)
      2 * P.relLowerBound ≤ relVal (⨅ α, (Sum.elim x y α).step (a α))
        (P.outsideCell (Sum.elim x y) (fun β => x β ∔ l β) a) := by
  classical
  let Q := uniformVariable (Option ((B ⊕ B) × Fin P.ρ) → ZMod (p ^ P.n))
  have hQ : Uniform Q := uniform_uniformVariable _
  have pool (α : B ⊕ B) : Injective fun i : Fin P.ρ => (α, i) := Prod.mk_right_injective α
  let d : (B ⊕ B) × Bool → ℕ
    | (.inl β, true) => m β + 1
    | (.inl β, false) => m β
    | (.inr _, true) => P.n
    | (.inr _, false) => 1
  let f (t i) := (ζ (d t)) (Q · (some (t.1, i)))
  have short (t) : ‖ζ (d t)‖ ^ 2 ≤ P.n * P.σ ^ 2 := by
    have le : d t ≤ P.n := by grind [hP.n_pos]
    grw [← inner_self, S.inner_filtration_onLowDigits le (by simp +contextual), digit.norm_eq, le]
  have sum_short (t) : ‖coneSum univ (f t)‖ ^ 2 ≤ P.ρ * (P.n * P.σ ^ 2) := by
    have sum : _ = coneSum univ (f t) :=
      S.piFiltration_eq_coneSum _ _ (hQ.subfamily ((Option.some_injective _).comp (pool t.1)))
    calc ‖coneSum univ (f t)‖ ^ 2
      _ = P.ρ * ‖ζ (d t)‖ ^ 2 := by
        simp [← sum, ← inner_self, piFiltration, CenteredFamily.inner_pi]
      _ ≤ _ := by grw [short]
  let H := ⨆ β, ⨅ j, (f (.inr β, false) j).step (-(8 * P.N))
  let last := ((ζ 1) (Q · none)).step (-(8 * P.N))
  have rare (β) : relVal (⨅ j, (f (.inr β, false) j).step (-(8 * P.N))) last ≤ 1 / P.ρ := by
    rw [le_div_iff₀' (by linarith [hP.le_ρ])]
    simpa using! (ζ 1).card_mul_relVal_le (hQ.subfamily (Option.map_injective (pool (.inr β)))) _
  have often := calc ((2 : ℝ) ^ 23)⁻¹ ^ 2
    _ ≤ relVal ⊤ last := by
        convert digit.le_relVal _ using 3
        · exact S.filtration_onLowDigits_apply hP.n_pos γ (hQ.apply none)
        · rw [Margins.N]
          ring
    _ ≤ relVal ⊤ H + relVal H last := relVal_triangle ⊤ H last
    _ ≤ relVal ⊤ H + ∑ β, relVal (⨅ j, (f (.inr β, false) j).step (-(8 * P.N))) last := by
        grw [← relVal_finset_sup_le_sum, sup_univ_eq_iSup]
    _ ≤ relVal ⊤ H + P.b / P.ρ := by
        grw [rare, ← card_le]
        simp [div_eq_mul_inv]
  have rows_le : card ((B ⊕ B) × Bool) ≤ 4 * P.b := by
    simp only [card_prod, card_sum, card_bool]
    omega
  have mem (t i) : f t i ∈ Set.range (S.piFiltration P.n · Q) := ⟨_, S.piFiltration_single _ _ hQ⟩
  obtain ⟨i, k, cell⟩ := hP.exists_columns_cell_probability_ge card_le rows_le
    (fun β => (.inl β, true)) (fun β => (.inr β, true)) (fun β => (.inl β, false))
    (fun β => (.inr β, false)) (S.isFlat_range_piFiltration Q) mem
    (fun t _ => by simpa [f] using short t) sum_short often
  have chosen : Uniform fun ω α => Q ω (some (α, i α)) :=
    hQ.subfamily (by simp +contextual [Injective])
  obtain ⟨g, hg⟩ := chosen.exists_smul_eq hE
  have moved (α s) : g • f (α, s) (i α) = (ζ (d (α, s))) (E · α) :=
    hg ▸ CenteredFamily.smul_apply_eq_apply_smul _ g (hQ.apply _)
  have full : ζ P.n = S.filtration P.n (onAllDigits γ) := CenteredFamily.eq_of_le_of_ge
    (S.filtration_mono (by simp +contextual)) (S.filtration_mono (by simp +contextual))
  let Z (α : B ⊕ B) := f (α.elim (.inl ·, true) (.inr ·, true)) (i α)
  let T (β) := f (.inl β, true) (i (.inl β)) ∔ f (.inl β, false) (i (.inl β)) ∔
    f (.inr β, false) (i (.inr β))
  have z_eq : ∀ α, Sum.elim x y α = g • Z α := by simp [Z, moved, d, full]
  have sum_eq (β) : x β ∔ l β = g • T β := by
    simp only [S.filtration_coneAdd_pow_mul γ (depth_le β) (hE.blocks.apply β), T, moved,
      group_smul_coneAdd, d]
  let a (α) := gridLevel P.ρ (k α) * (10 * P.Δ)
  have corner : g • ⨅ α, (Z α).step (a α) = ⨅ α, (Sum.elim x y α).step (a α) := by
    simp only [z_eq, step_group_smul]
    exact (orderIso g).map_iInf _
  have outside : g • P.outsideCell Z T a = P.outsideCell (Sum.elim x y) (fun β => x β ∔ l β) a := by
    simp only [Margins.outsideCell, sum_eq, z_eq, ← group_smul_coneAdd, step_group_smul,
      ← smul_sup]
    exact (orderIso g).map_iSup _
  use k
  calc 2 * P.relLowerBound
    _ ≤ relVal (⨅ α, (Z α).step (a α)) (P.outsideCell Z T a) := cell
    _ = _ := by rw [← relVal_smul g, corner, outside]

end ModP.SpectralMeasure
