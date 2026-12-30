import Mathlib

open Filter Topology MeasureTheory
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row

section seq
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def dl : List ℂ → (ℤ → V) → ℤ → V
  | [], a => a
  | z :: l, a => fun e => (-z) • dl l a (e - 1) + dl l a e

theorem recurrenceOperator_apply {α : Type} (l : List ℂ) (a : ℤ → α → ℂ) (e : ℤ) (g : α) : dl l a e g = dl l (fun e => a e g) e := by
  induction l generalizing e with
  | nil => rfl
  | cons z l ih => simp [dl, ih]

theorem recurrenceOperator_eq_zero_of_neg (l : List ℂ) {a : ℤ → V} (h : ∀ e < 0, a e = 0) : ∀ e < 0, dl l a e = 0 := by
  induction l with
  | nil => exact h
  | cons z l ih => intro e he; simp [dl, ih e he, ih (e - 1) (by omega)]

theorem hasSum_recurrenceOperator (l : List ℂ) {a : ℤ → ℂ} {X Z : ℂ} (hX : X ≠ 0) (h : HasSum (fun e : ℤ => X ^ e * a e) Z) :
    HasSum (fun e : ℤ => X ^ e * dl l a e) ((l.map (1 - · * X)).prod * Z) := by
  induction l with
  | nil => simpa [dl] using h
  | cons z l ih =>
    have := (((Equiv.subRight (1 : ℤ)).hasSum_iff.2 ih).mul_left (-z * X)).add ih
    convert this using 1
    · funext e
      simp only [dl, Function.comp_apply, Equiv.subRight_apply, smul_eq_mul, zpow_sub₀ hX, zpow_one]
      field_simp
    · simp only [List.map_cons, List.prod_cons]; ring

variable {P : V → Prop} {N : V → ℝ} (hP : ∀ (c : ℂ) f f', P f → P f' → P (c • f + f') ∧ N (c • f + f') ≤ ‖c‖ * N f + N f')
include hP

theorem recurrenceOperator_mem (l : List ℂ) {a : ℤ → V} (h : ∀ e, P (a e)) : ∀ e, P (dl l a e) := by
  induction l with
  | nil => exact h
  | cons z l ih => exact fun e => (hP _ _ _ (ih _) (ih _)).1

theorem recurrenceOperator_norm_le (l : List ℂ) {a : ℤ → V} (h : ∀ e, P (a e)) {Q M : ℝ} {D : ℤ} (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) (hl : ∀ z ∈ l, ‖z‖ ≤ Q) (ha : ∀ e ≤ D, N (a e) ≤ M) :
    ∀ e ≤ D, N (dl l a e) ≤ (Q + 1) ^ l.length * M := by
  induction l with
  | nil => simpa [dl] using ha
  | cons z l ih =>
    intro e he
    have ih := ih fun w hw => hl w (by simp [hw])
    have h1 := (hP (-z) _ _ (recurrenceOperator_mem hP l h (e - 1)) (recurrenceOperator_mem hP l h e)).2
    have h2 : ‖-z‖ * N (dl l a (e - 1)) ≤ Q * ((Q + 1) ^ l.length * M) :=
      (mul_le_mul_of_nonneg_left (ih _ (by omega)) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (by simpa using hl z (by simp)) (by positivity))
    have h3 := ih e he
    refine h1.trans ?_
    rw [List.length_cons, pow_succ]; nlinarith

theorem norm_le_of_norm_dl_le_geometric (l : List ℂ) {a : ℤ → V} (h : ∀ e, P (a e)) (h0 : ∀ e < 0, a e = 0) {θ ρ B : ℝ} (B0 : 0 ≤ B) (ρ0 : 0 ≤ ρ) (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (hl : ∀ z ∈ l, ‖z‖ ≤ θ * ρ) (ha : ∀ j : ℕ, N (dl l a j) ≤ B * ρ ^ j) : ∀ j : ℕ, N (a j) ≤ (1 - θ)⁻¹ ^ l.length * B * ρ ^ j := by
  have t0 : 0 < 1 - θ := by linarith
  induction l generalizing B with
  | nil => simpa [dl] using ha
  | cons z l ih =>
    have key : ∀ j : ℕ, N (dl l a j) ≤ (1 - θ)⁻¹ * B * ρ ^ j := by
      intro j
      induction j with
      | zero =>
        have := ha 0
        simp only [dl, recurrenceOperator_eq_zero_of_neg l h0 (((0 : ℕ) : ℤ) - 1) (by simp), smul_zero, zero_add] at this
        refine this.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left B0 ((one_le_inv₀ t0).2 (by linarith))) (by positivity))
      | succ j ihj =>
        have h1 := (hP z _ _ (recurrenceOperator_mem hP l h j) (recurrenceOperator_mem hP (z :: l) h (j + 1 : ℕ))).2
        have e : z • dl l a j + dl (z :: l) a (j + 1 : ℕ) = dl l a (j + 1 : ℕ) := by simp [dl]
        rw [e] at h1
        have h2 : ‖z‖ * N (dl l a j) ≤ θ * ρ * ((1 - θ)⁻¹ * B * ρ ^ j) :=
          (mul_le_mul_of_nonneg_left ihj (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hl z (by simp)) (by positivity))
        refine (h1.trans (add_le_add h2 (ha (j + 1)))).trans_eq ?_
        rw [pow_succ]; field_simp; ring
    intro j
    refine (ih (by positivity) (fun w hw => hl w (by simp [hw])) key j).trans_eq ?_
    rw [List.length_cons, pow_succ]; ring

theorem sum_le (z : P 0 ∧ N 0 = 0) {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → V) (h : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, c i • f i) ∧ N (∑ i ∈ s, c i • f i) ≤ ∑ i ∈ s, ‖c i‖ * N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [z]
  | insert i s hi ih =>
    have ih := ih fun j hj => h j (by simp [hj])
    have := hP (c i) _ _ (h i (by simp)) ih.1
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨this.1, this.2.trans (by linarith [ih.2])⟩
end seq

theorem laurent_coeff_eq_zero_of_hasSum_zero {t : ℤ → ℂ} {e₀ : ℤ} (h0 : ∀ e ≤ e₀, t e = 0) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ ≤ δ → HasSum (fun e : ℤ => X ^ e * t e) 0) : t = 0 := by
  have key : FormalMultilinearSeries.ofScalars ℂ (fun j : ℕ => t (e₀ + j)) = 0 := by
    refine HasFPowerSeriesAt.eq_zero (x := 0) (hasFPowerSeriesAt_iff.2 ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hδ] with X hX
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Pi.zero_apply]
    by_cases x0 : X = 0
    · convert hasSum_zero with j
      rcases j with _ | j <;> simp [x0, h0]
    · have h1 := (h X x0 (by simpa using hX)).mul_left (X ^ (-e₀))
      have inj : Function.Injective fun j : ℕ => e₀ + j := fun a b e => by simpa using e
      have h2 := (inj.hasSum_iff (fun e he => by
        rw [h0 e, mul_zero, mul_zero]
        by_contra hc
        exact he ⟨(e - e₀).toNat, by simp only; omega⟩)).2 h1
      rw [mul_zero] at h2
      convert h2 using 2 with j
      simp only [Function.comp_apply, zpow_add₀ x0, zpow_natCast, zpow_neg]
      have := zpow_ne_zero e₀ x0
      field_simp
  rw [FormalMultilinearSeries.ofScalars_series_eq_zero] at key
  funext e
  by_cases he : e ≤ e₀
  · exact h0 e he
  · have := congrFun key (e - e₀).toNat
    rwa [show e₀ + ((e - e₀).toNat : ℤ) = e by omega] at this

theorem poly_le (i : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C ≥ (1 : ℝ), ∀ e : ℕ, ((e : ℝ) + 1) ^ i ≤ C * Real.exp (ε * e) := by
  refine ⟨max 1 (i.factorial * Real.exp ε / ε ^ i), le_max_left _ _, fun e => le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have := Real.pow_div_factorial_le_exp (ε * (e + 1)) (by positivity) i
  rw [mul_add, mul_one, Real.exp_add, ← mul_add_one, mul_pow, div_le_iff₀ (by positivity)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem split {K : Type} [MeasureSpace K] [SigmaFinite (volume : Measure K)] [AddCommGroup K] [MeasurableAdd₂ K] [MeasurableNeg K]
    [(volume : Measure K).IsAddRightInvariant] {r : ℕ} (s : (Fin (r + 1) → K) × (Fin r → K) → Fin r → Fin r → K) (hs : Measurable s)
    (u : (Fin (r + 1) → K) × (Fin r → K) → ℂ) (F : (Fin r → Fin r → K) → ℂ) :
    ∫ x : Fin (r + 1) → Fin (r + 1) → K, u (x (Fin.last r), fun i => x i.castSucc (Fin.last r)) *
      F ((fun i j => x i.castSucc j.castSucc) - s (x (Fin.last r), fun i => x i.castSucc (Fin.last r))) = (∫ p, u p) * ∫ A, F A := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin (r + 1) → K) (Fin.last r)
  let e₂ := (MeasurableEquiv.piCongrRight fun _ : Fin r => MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => K) (Fin.last r)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow K (Fin r → K) (Fin r))
  have p₁ : MeasurePreserving e₁ := volume_preserving_piFinSuccAbove _ _
  have p₂ : MeasurePreserving e₂ := (volume_measurePreserving_arrowProdEquivProdArrow K (Fin r → K) (Fin r)).comp
    (volume_preserving_pi fun _ : Fin r => volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => K) (Fin.last r))
  let e₃ := (MeasurableEquiv.prodAssoc (α := Fin (r + 1) → K) (β := Fin r → K) (γ := Fin r → Fin r → K)).symm
  have p₃ : MeasurePreserving e₃ := MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _)
  let e₄ : ((Fin (r + 1) → K) × (Fin r → K)) × (Fin r → Fin r → K) ≃ᵐ ((Fin (r + 1) → K) × (Fin r → K)) × (Fin r → Fin r → K) :=
    { toFun := fun p => (p.1, p.2 - s p.1)
      invFun := fun p => (p.1, p.2 + s p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (hs.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add (hs.comp measurable_fst)) }
  have p₄ : MeasurePreserving e₄ := (MeasurePreserving.id volume).skew_product (g := fun p A => A - s p)
    (measurable_snd.sub (hs.comp measurable_fst)) (.of_forall fun p => (measurePreserving_sub_right volume (s p)).map_eq)
  have p : MeasurePreserving (((e₁.trans ((MeasurableEquiv.refl _).prodCongr e₂)).trans e₃).trans e₄) :=
    p₄.comp (p₃.comp (((MeasurePreserving.id volume).prod p₂).comp p₁))
  have := p.integral_comp' fun z => u z.1 * F z.2
  rw [← integral_prod_mul]
  refine Eq.trans ?_ this
  simp only [← Fin.succAbove_last]
  rfl

section blk
open Matrix
variable {K : Type} {r : ℕ}
structure HasMirabolicBlocks [CommRing K] (p : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (a : Matrix (Fin r) (Fin r) K) (y : Fin r → K) : Prop where
  top : ∀ i j : Fin r, p i.castSucc j.castSucc = a i j
  col : ∀ i : Fin r, p i.castSucc (Fin.last r) = y i
  row : ∀ j : Fin r, p (Fin.last r) j.castSucc = 0
  one : p (Fin.last r) (Fin.last r) = 1

variable {p p' : Matrix (Fin (r + 1)) (Fin (r + 1)) K} {a a' : Matrix (Fin r) (Fin r) K} {y y' : Fin r → K}
theorem HasMirabolicBlocks.mul [CommRing K] (h : HasMirabolicBlocks p a y) (h' : HasMirabolicBlocks p' a' y') : HasMirabolicBlocks (p * p') (a * a') (a *ᵥ y' + y) := by
  constructor <;> intros <;> simp [mul_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, h.top, h.col, h.row, h.one, h'.top, h'.col, h'.row, h'.one]

theorem HasMirabolicBlocks.det [CommRing K] (h : HasMirabolicBlocks p a y) : p.det = a.det := by
  have : p.submatrix Fin.castSucc Fin.castSucc = a := by ext i j; exact h.top i j
  rw [det_succ_row p (Fin.last r), Fin.sum_univ_castSucc]
  simp [h.row, h.one, this]

theorem HasMirabolicBlocks.uni [CommRing K] (h : HasMirabolicBlocks p 1 y) (i j : Fin (r + 1)) (e : j ≤ i) : p i j = if i = j then 1 else 0 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [h.one]
  · rw [h.row, if_neg (Fin.castSucc_lt_last _).ne']
  · exact absurd e (Fin.castSucc_lt_last _).not_ge
  · simp [h.top, one_apply]

theorem HasMirabolicBlocks.le [NormedField K] (h : HasMirabolicBlocks p a y) (hy : ∀ i, ‖y i‖ ≤ 1) : (∀ i j, ‖p i j‖ ≤ 1) ↔ ∀ i j, ‖a i j‖ ≤ 1 := by
  refine ⟨fun H i j => h.top i j ▸ H _ _, fun H i j => ?_⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [h.top, h.col, h.row, h.one, hy, H]

theorem exists_Mir_block [CommRing K] (a : Matrix (Fin r) (Fin r) K) (y : Fin r → K) : ∃ p, HasMirabolicBlocks p a y :=
  ⟨of (Fin.snoc (α := fun _ => Fin (r + 1) → K) (fun i => Fin.snoc (α := fun _ => K) (a i) (y i)) (Fin.snoc (α := fun _ => K) 0 1)), by constructor <;> simp⟩

theorem det_low [CommRing K] (c : Fin (r + 1) → K) : ((1 : Matrix _ _ K).updateRow (Fin.last r) c).det = c (Fin.last r) := by
  rw [← cramer_transpose_apply, transpose_one, cramer_one]; rfl

theorem HasMirabolicBlocks.fact [Field K] {x : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (d : x (Fin.last r) (Fin.last r) ≠ 0)
    (ha : ∀ i j, a i j = x i.castSucc j.castSucc - x i.castSucc (Fin.last r) * x (Fin.last r) j.castSucc / x (Fin.last r) (Fin.last r))
    (h : HasMirabolicBlocks p a fun i => x i.castSucc (Fin.last r) / x (Fin.last r) (Fin.last r)) : x = p * (1 : Matrix _ _ K).updateRow (Fin.last r) (x (Fin.last r)) := by
  have ne : ∀ i : Fin r, i.castSucc ≠ Fin.last r := fun i => (Fin.castSucc_lt_last i).ne
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, h.top, h.col, h.row, h.one, ha, updateRow_apply, ne, one_apply, d]
  field_simp; ring
end blk

theorem exists_conv {H : Type} [Group H] (s : Finset ℕ) (c : ℕ → ℂ) (ρ μ : ℕ → H →₀ ℂ) : ∃ ν : H →₀ ℂ, ∀ (W : H → ℂ) (g : H),
    (ν.sum fun y a => a * W (g * y)) = ∑ j ∈ s, c j * (ρ j).sum fun y a => a * (μ j).sum fun z b => b * W (g * y * z) := by
  refine ⟨∑ j ∈ s, ∑ y ∈ (ρ j).support, ∑ z ∈ (μ j).support, Finsupp.single (y * z) (c j * ρ j y * μ j z), fun W g => ?_⟩
  refine Eq.trans (Finsupp.linearCombination_apply ℂ (v := fun y => W (g * y)) _).symm ?_
  simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, Finsupp.sum, Finset.mul_sum, mul_assoc]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Row
