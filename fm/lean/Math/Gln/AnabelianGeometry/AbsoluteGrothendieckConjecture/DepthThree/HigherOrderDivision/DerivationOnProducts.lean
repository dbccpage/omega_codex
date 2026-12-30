import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.HigherOrderDivision.Division

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def letterMultiplicity {h : ℕ} : List (Fin h) → Fin h → ℕ
  | [] => 0
  | i :: w => letterMultiplicity w + (Pi.single i 1 : Fin h → ℕ)

def wordFallingFactorial {h : ℕ} (α : Fin h → ℕ) : List (Fin h) → ℕ
  | [] => 1
  | i :: w => wordFallingFactorial α w * (α - letterMultiplicity w) i

theorem letterMultiplicity_sum {h : ℕ} (w : List (Fin h)) : ∑ m, letterMultiplicity w m = w.length := by
  induction w with
  | nil => simp [letterMultiplicity]
  | cons i w ih =>
    simp only [letterMultiplicity, Pi.add_apply, Finset.sum_add_distrib, ih, List.length_cons]
    rw [Finset.sum_pi_single']
    simp

theorem sum_tsub {h : ℕ} (α c : Fin h → ℕ) :
    ∑ m, α m - ∑ m, c m ≤ ∑ m, (α - c) m := by
  have : ∑ m, α m ≤ ∑ m, (α - c) m + ∑ m, c m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => by simp only [Pi.sub_apply]; omega
  omega

theorem wordFallingFactorial_ne_zero {h : ℕ} (α : Fin h → ℕ) :
    ∀ w : List (Fin h), wordFallingFactorial α w ≠ 0 ↔ letterMultiplicity w ≤ α := by
  intro w
  induction w with
  | nil => simp [wordFallingFactorial, letterMultiplicity]
  | cons i w ih =>
    simp only [wordFallingFactorial, letterMultiplicity, mul_ne_zero_iff, ih, Pi.sub_apply]
    constructor
    · rintro ⟨h1, h2⟩ m
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with hm
      · subst hm; omega
      · simpa using h1 m
    · intro h1
      have hle : letterMultiplicity w ≤ α := fun m => le_trans (by simp) (h1 m)
      refine ⟨hle, ?_⟩
      have := h1 i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      omega

theorem exists_letterMultiplicity_eq {h : ℕ} : ∀ n (α : Fin h → ℕ), ∑ m, α m = n →
    ∃ w : List (Fin h), letterMultiplicity w = α := by
  intro n
  induction n with
  | zero =>
    intro α hα
    refine ⟨[], ?_⟩
    funext m
    have := (Finset.sum_eq_zero_iff.1 hα) m (Finset.mem_univ m)
    simp [letterMultiplicity, this]
  | succ n ih =>
    intro α hα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hα
    have hsplit : α = (α - (Pi.single i 1 : Fin h → ℕ)) + (Pi.single i 1 : Fin h → ℕ) := by
      funext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with hm
      · subst hm; omega
      · simp
    have hs : ∑ m, (α - (Pi.single i 1 : Fin h → ℕ)) m = n := by
      have e := congrArg (fun β : Fin h → ℕ => ∑ m, β m) hsplit
      simp only [Pi.add_apply, Finset.sum_add_distrib] at e
      rw [Finset.sum_pi_single'] at e
      simp only [Finset.mem_univ, if_true] at e
      omega
    obtain ⟨w, hw⟩ := ih _ hs
    exact ⟨i :: w, by simp only [letterMultiplicity, hw]; exact hsplit.symm⟩

theorem invariantDerivation_add {h : ℕ} (i : Fin h) (a b : MvPowerSeries (Fin h) ℂ_[p]) :
    invariantDerivationPadicComplex p i (a + b) = invariantDerivationPadicComplex p i a + invariantDerivationPadicComplex p i b := by
  unfold invariantDerivationPadicComplex; rw [map_add, mul_add]

theorem invariantDerivation_sum {h : ℕ} (i : Fin h) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin h) ℂ_[p]) :
    invariantDerivationPadicComplex p i (∑ t ∈ s, F t) = ∑ t ∈ s, invariantDerivationPadicComplex p i (F t) := by
  unfold invariantDerivationPadicComplex; rw [map_sum, Finset.mul_sum]

theorem invariantDerivation_mul {h : ℕ} (i : Fin h) (a b : MvPowerSeries (Fin h) ℂ_[p]) :
    invariantDerivationPadicComplex p i (a * b) = a * invariantDerivationPadicComplex p i b + b * invariantDerivationPadicComplex p i a := by
  unfold invariantDerivationPadicComplex; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem invariantDerivation_pow {h : ℕ} (i : Fin h) (a : MvPowerSeries (Fin h) ℂ_[p]) (n : ℕ) :
    invariantDerivationPadicComplex p i (a ^ n) = (n : MvPowerSeries (Fin h) ℂ_[p]) * a ^ (n - 1) * invariantDerivationPadicComplex p i a := by
  unfold invariantDerivationPadicComplex; rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring

theorem invariantDerivationWord_cons {h : ℕ} (i : Fin h) (w : List (Fin h)) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    invariantDerivationWord p (i :: w) f = invariantDerivationPadicComplex p i (invariantDerivationWord p w f) := rfl

theorem invariantDerivationWord_sum {h : ℕ} (w : List (Fin h)) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin h) ℂ_[p]) :
    invariantDerivationWord p w (∑ t ∈ s, F t) = ∑ t ∈ s, invariantDerivationWord p w (F t) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [invariantDerivationWord_cons, ih, invariantDerivation_sum]; rfl

theorem invariantDerivation_mem_tateAlgebra {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin h) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) : invariantDerivationPadicComplex p i f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
  mul_mem (add_mem (one_mem _) (tate_X p ρ i)) (tate_d p hρ i hf)

theorem invariantDerivationWord_mem {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (w : List (Fin h))
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    invariantDerivationWord p w f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact invariantDerivation_mem_tateAlgebra p hρ i ih

theorem invariantDerivation_torsionIdealGen_self {h : ℕ} (k : ℕ) (i : Fin h) :
    invariantDerivationPadicComplex p i (torsionIdealGen p k i) = C ((p ^ k : ℕ) : ℂ_[p]) * (1 + X i) ^ (p ^ k) := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have e1 : invariantDerivationPadicComplex p i (1 + X i) = 1 + X i := by
    unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
    rw [map_add, Derivation.map_one_eq_zero, zero_add, MvPowerSeries.pderiv_X_self, mul_one]
  have e0 : invariantDerivationPadicComplex p i (1 : MvPowerSeries (Fin h) ℂ_[p]) = 0 := by
    unfold invariantDerivationPadicComplex powerSeriesPartialDeriv; rw [Derivation.map_one_eq_zero, mul_zero]
  unfold torsionIdealGen
  rw [sub_eq_add_neg, invariantDerivation_add, show (-1 : MvPowerSeries (Fin h) ℂ_[p]) = -(1 : _) from rfl]
  have en : invariantDerivationPadicComplex p i (-(1 : MvPowerSeries (Fin h) ℂ_[p])) = 0 := by
    unfold invariantDerivationPadicComplex; rw [map_neg]; unfold invariantDerivationPadicComplex at e0; rw [mul_neg, e0, neg_zero]
  rw [en, add_zero, invariantDerivation_pow, e1, ← map_natCast (C (σ := Fin h) (R := ℂ_[p]))]
  have : (1 + X i : MvPowerSeries (Fin h) ℂ_[p]) ^ (p ^ k - 1) * (1 + X i) =
      (1 + X i) ^ (p ^ k) := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  rw [mul_assoc, this]

theorem invariantDerivation_torsionIdealGen_of_ne {h : ℕ} (k : ℕ) {i m : Fin h} (hm : m ≠ i) :
    invariantDerivationPadicComplex p i (torsionIdealGen p k m) = 0 := by
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv torsionIdealGen
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, map_add,
    Derivation.map_one_eq_zero, zero_add, MvPowerSeries.pderiv_X_of_ne hm]
  simp

theorem invariantDerivation_prod_eq_zero {h : ℕ} (i : Fin h) (s : Finset (Fin h))
    (F : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (hF : ∀ m ∈ s, invariantDerivationPadicComplex p i (F m) = 0) :
    invariantDerivationPadicComplex p i (∏ m ∈ s, F m) = 0 := by
  refine Finset.prod_induction F (fun x => invariantDerivationPadicComplex p i x = 0) (fun a b ha hb => ?_) ?_ hF
  · rw [invariantDerivation_mul, ha, hb]; ring
  · unfold invariantDerivationPadicComplex powerSeriesPartialDeriv; rw [Derivation.map_one_eq_zero, mul_zero]

theorem torsionIdealGenPow_split {h : ℕ} (k : ℕ) (i : Fin h) (γ : Fin h → ℕ) :
    torsionIdealGenPow p k γ = torsionIdealGen p k i ^ γ i * ∏ m ∈ Finset.univ.erase i, torsionIdealGen p k m ^ γ m :=
  (Finset.mul_prod_erase Finset.univ (fun m => torsionIdealGen p k m ^ γ m) (Finset.mem_univ i)).symm

theorem invariantDerivation_torsionIdealGenPow {h : ℕ} (k : ℕ) (i : Fin h) (γ : Fin h → ℕ) :
    invariantDerivationPadicComplex p i (torsionIdealGenPow p k γ) = C ((γ i : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p])) *
      (1 + X i) ^ (p ^ k) * torsionIdealGenPow p k (γ - (Pi.single i 1 : Fin h → ℕ)) := by
  set Rst := ∏ m ∈ Finset.univ.erase i, torsionIdealGen p k m ^ γ m with hRst
  have hR0 : invariantDerivationPadicComplex p i Rst = 0 := invariantDerivation_prod_eq_zero p i _ _ fun m hm => by
    rw [invariantDerivation_pow, invariantDerivation_torsionIdealGen_of_ne p k (Finset.mem_erase.1 hm).1, mul_zero]
  have hR' : ∏ m ∈ Finset.univ.erase i, torsionIdealGen p k m ^ (γ - (Pi.single i 1 : Fin h → ℕ)) m = Rst :=
    Finset.prod_congr rfl fun m hm => by
      simp [Pi.single_apply, (Finset.mem_erase.1 hm).1]
  rw [torsionIdealGenPow_split p k i γ, torsionIdealGenPow_split p k i (γ - (Pi.single i 1 : Fin h → ℕ)), hR', invariantDerivation_mul,
    hR0, mul_zero, zero_add, invariantDerivation_pow, invariantDerivation_torsionIdealGen_self]
  have hc : ((γ i : ℕ) : MvPowerSeries (Fin h) ℂ_[p]) = C ((γ i : ℕ) : ℂ_[p]) :=
    (map_natCast (C (σ := Fin h) (R := ℂ_[p])) (γ i)).symm
  have hs : (γ - (Pi.single i 1 : Fin h → ℕ)) i = γ i - 1 := by simp
  rw [hc, hs, map_mul]
  ring

theorem C_mem_tateAlgebraEqualRadius₆ {h : ℕ} (ρ : ℝ) (c : ℂ_[p]) :
    (C c : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
  MvPowerSeries.isRestricted_C _ c

theorem evalCpPowerSeries_pow {h : ℕ} {ρ : ℝ} {z : Fin h → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ ρ)
    {a : MvPowerSeries (Fin h) ℂ_[p]} (ha : a ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (n : ℕ) :
    evalCpPowerSeries p z (a ^ n) = evalCpPowerSeries p z a ^ n := by
  induction n with
  | zero => simp [evalCpPowerSeries_one]
  | succ n ih => rw [pow_succ, evalCpPowerSeries_mul p hz (pow_mem ha n) ha, ih, pow_succ]

theorem evalCpPowerSeries_prod {h : ℕ} {ρ : ℝ} {z : Fin h → ℂ_[p]} (hz : ∀ m, ‖z m‖ ≤ ρ) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries (Fin h) ℂ_[p])
    (hF : ∀ t ∈ s, F t ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) :
    evalCpPowerSeries p z (∏ t ∈ s, F t) = ∏ t ∈ s, evalCpPowerSeries p z (F t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalCpPowerSeries_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalCpPowerSeries_mul p hz (hF a (Finset.mem_insert_self a s))
        (prod_mem fun t ht => hF t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => hF t (Finset.mem_insert_of_mem ht)]

theorem evalCpPowerSeries_C₃ {h : ℕ} (z : Fin h → ℂ_[p]) (c : ℂ_[p]) :
    evalCpPowerSeries p z (C c : MvPowerSeries (Fin h) ℂ_[p]) = c := by
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0 fun M hM => by rw [coeff_C, if_neg hM, zero_mul]]
  simp [coeff_C]

theorem torsionIdealGenPow_mem {h : ℕ} (k : ℕ) (ρ : ℝ) (γ : Fin h → ℕ) :
    torsionIdealGenPow p k γ ∈ tateAlgebraEqualRadius ℂ_[p] h ρ :=
  prod_mem fun m _ => pow_mem (torsionIdealGen_mem p k ρ m) _

theorem evalCpPowerSeries_torsionIdealGenPow {h k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (γ : Fin h → ℕ) :
    evalCpPowerSeries p z (torsionIdealGenPow p k γ) = if γ = 0 then 1 else 0 := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  unfold torsionIdealGenPow
  rw [evalCpPowerSeries_prod p hzn _ _ fun m _ => pow_mem (torsionIdealGen_mem p k _ m) _]
  simp only [fun m => evalCpPowerSeries_pow p hzn (torsionIdealGen_mem p k _ m), eval_torsionIdealGen_eq_zero p hz]
  split_ifs with hγ
  · simp [hγ]
  · obtain ⟨m, hm⟩ : ∃ m, γ m ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ m) (zero_pow hm)

def memTorsionIdealPow {h : ℕ} (k s : ℕ) (F : MvPowerSeries (Fin h) ℂ_[p]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (γ : ι → Fin h → ℕ) (g : ι → MvPowerSeries (Fin h) ℂ_[p]),
    (∀ t, s ≤ ∑ m, γ t m) ∧ (∀ t, g t ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) ∧
    F = ∑ t, torsionIdealGenPow p k (γ t) * g t

theorem memTorsionIdealPow_zero {h : ℕ} (k s : ℕ) : memTorsionIdealPow p k s (0 : MvPowerSeries (Fin h) ℂ_[p]) :=
  ⟨Empty, inferInstance, fun t => t.elim, fun t => t.elim, fun t => t.elim, fun t => t.elim,
    by simp⟩

theorem memTorsionIdealPow_single {h : ℕ} (k s : ℕ) {γ : Fin h → ℕ} (hγ : s ≤ ∑ m, γ m)
    {g : MvPowerSeries (Fin h) ℂ_[p]} (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) :
    memTorsionIdealPow p k s (torsionIdealGenPow p k γ * g) :=
  ⟨Unit, inferInstance, fun _ => γ, fun _ => g, fun _ => hγ, fun _ => hg, by simp⟩

theorem memTorsionIdealPow_add {h : ℕ} (k s : ℕ) {F F' : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : memTorsionIdealPow p k s F) (hF' : memTorsionIdealPow p k s F') : memTorsionIdealPow p k s (F + F') := by
  obtain ⟨ι, _, γ, g, h1, h2, rfl⟩ := hF
  obtain ⟨ι', _, γ', g', h1', h2', rfl⟩ := hF'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim γ γ', Sum.elim g g', ?_, ?_, ?_⟩
  · rintro (t | t) <;> simp [h1, h1']
  · rintro (t | t) <;> simp [h2, h2']
  · rw [Fintype.sum_sum_type]; rfl

theorem memTorsionIdealPow_mem {h : ℕ} (k s : ℕ) {F : MvPowerSeries (Fin h) ℂ_[p]} (hF : memTorsionIdealPow p k s F) :
    F ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := by
  obtain ⟨ι, _, γ, g, -, h2, rfl⟩ := hF
  exact sum_mem fun t _ => mul_mem (torsionIdealGenPow_mem p k _ _) (h2 t)

theorem memTorsionIdealPow_invariantDerivation {h : ℕ} (k s : ℕ) (i : Fin h) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : memTorsionIdealPow p k s F) : memTorsionIdealPow p k (s - 1) (invariantDerivationPadicComplex p i F) := by
  have hρ := rho_radius_pos p k
  obtain ⟨ι, _, γ, g, h1, h2, rfl⟩ := hF
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim γ (fun t => γ t - (Pi.single i 1 : Fin h → ℕ)),
    Sum.elim (fun t => invariantDerivationPadicComplex p i (g t))
      (fun t => C ((γ t i : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p])) * (1 + X i) ^ (p ^ k) * g t),
    ?_, ?_, ?_⟩
  · rintro (t | t)
    · simp only [Sum.elim_inl]; have := h1 t; omega
    · simp only [Sum.elim_inr]
      have h3 := sum_tsub (γ t) ((Pi.single i 1 : Fin h → ℕ))
      rw [Finset.sum_pi_single'] at h3
      simp only [Finset.mem_univ, if_true] at h3
      have := h1 t
      omega
  · rintro (t | t)
    · exact invariantDerivation_mem_tateAlgebra p hρ i (h2 t)
    · exact mul_mem (mul_mem (C_mem_tateAlgebraEqualRadius₆ p _ _) (pow_mem (add_mem (one_mem _)
        (tate_X p _ i)) _)) (h2 t)
  · rw [Fintype.sum_sum_type, invariantDerivation_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [invariantDerivation_mul, invariantDerivation_torsionIdealGenPow]
    ring

theorem memTorsionIdealPow_ev {h : ℕ} {k s : ℕ} (hs : 1 ≤ s) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : memTorsionIdealPow p k s F) {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) : evalCpPowerSeries p z F = 0 := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  obtain ⟨ι, _, γ, g, h1, h2, rfl⟩ := hF
  rw [evalCpPowerSeries_finset_sum p hzn _ _ fun t _ => mul_mem (torsionIdealGenPow_mem p k _ _) (h2 t)]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [evalCpPowerSeries_mul p hzn (torsionIdealGenPow_mem p k _ _) (h2 t), evalCpPowerSeries_torsionIdealGenPow p hz, if_neg, zero_mul]
  intro h0
  have := h1 t
  simp [h0] at this
  omega

theorem invariantDerivationWord_torsionIdealGenPow_mul_decomp {h k : ℕ} (α : Fin h → ℕ) {g : MvPowerSeries (Fin h) ℂ_[p]}
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) : ∀ w : List (Fin h),
    ∃ H R : MvPowerSeries (Fin h) ℂ_[p], H ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
      memTorsionIdealPow p k (∑ m, α m + 1 - w.length) R ∧
      (∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z H =
        (wordFallingFactorial α w : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ w.length * evalCpPowerSeries p z g) ∧
      invariantDerivationWord p w (torsionIdealGenPow p k α * g) = torsionIdealGenPow p k (α - letterMultiplicity w) * H + R := by
  have hρ := rho_radius_pos p k
  intro w
  induction w with
  | nil =>
    refine ⟨g, 0, hg, memTorsionIdealPow_zero p k _, fun z _ => by simp [wordFallingFactorial], ?_⟩
    simp [invariantDerivationWord, letterMultiplicity]
  | cons i w ih =>
    obtain ⟨H, R, hH, hR, hev, heq⟩ := ih
    set γ := α - letterMultiplicity w with hγ
    refine ⟨C ((γ i : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p])) * (1 + X i) ^ (p ^ k) * H,
      torsionIdealGenPow p k γ * invariantDerivationPadicComplex p i H + invariantDerivationPadicComplex p i R, ?_, ?_, ?_, ?_⟩
    · exact mul_mem (mul_mem (C_mem_tateAlgebraEqualRadius₆ p _ _) (pow_mem (add_mem (one_mem _)
        (tate_X p _ i)) _)) hH
    · refine memTorsionIdealPow_add p k _ (memTorsionIdealPow_single p k _ ?_ (invariantDerivation_mem_tateAlgebra p hρ i hH)) ?_
      · have h3 := sum_tsub α (letterMultiplicity w)
        rw [letterMultiplicity_sum, ← hγ] at h3
        simp only [List.length_cons]
        omega
      · have := memTorsionIdealPow_invariantDerivation p k _ i hR
        simp only [List.length_cons]
        rwa [show ∑ m, α m + 1 - (w.length + 1) = ∑ m, α m + 1 - w.length - 1 by omega]
    · intro z hz
      have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
      have hX1 : (1 + X i : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
        add_mem (one_mem _) (tate_X p _ i)
      rw [evalCpPowerSeries_mul p hzn (mul_mem (C_mem_tateAlgebraEqualRadius₆ p _ _) (pow_mem hX1 _)) hH,
        evalCpPowerSeries_mul p hzn (C_mem_tateAlgebraEqualRadius₆ p _ _) (pow_mem hX1 _), evalCpPowerSeries_C₃, evalCpPowerSeries_pow p hzn hX1,
        evalCpPowerSeries_add p hzn (one_mem _) (tate_X p _ i), evalCpPowerSeries_one, evalCpPowerSeries_X, hz i,
        hev z hz]
      simp only [wordFallingFactorial, List.length_cons, Nat.cast_mul, pow_succ]
      ring
    · have hc : α - letterMultiplicity (i :: w) = γ - (Pi.single i 1 : Fin h → ℕ) := by
        funext m
        simp only [hγ, letterMultiplicity, Pi.sub_apply, Pi.add_apply]
        omega
      rw [invariantDerivationWord_cons, heq, invariantDerivation_add, invariantDerivation_mul, invariantDerivation_torsionIdealGenPow, hc]
      ring

theorem eval_invariantDerivationWord_torsionIdealGenPow_mul {h k : ℕ} (α : Fin h → ℕ) {g : MvPowerSeries (Fin h) ℂ_[p]}
    (hg : g ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (w : List (Fin h))
    (hw : w.length = ∑ m, α m) {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    evalCpPowerSeries p z (invariantDerivationWord p w (torsionIdealGenPow p k α * g)) =
      if letterMultiplicity w = α then
        (wordFallingFactorial α w : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ w.length * evalCpPowerSeries p z g
      else 0 := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  obtain ⟨H, R, hH, hR, hev, heq⟩ := invariantDerivationWord_torsionIdealGenPow_mul_decomp p α hg w
  have hR0 : evalCpPowerSeries p z R = 0 := memTorsionIdealPow_ev p (by omega) hR hz
  rw [heq, evalCpPowerSeries_add p hzn (mul_mem (torsionIdealGenPow_mem p k _ _) hH) (memTorsionIdealPow_mem p k _ hR), hR0,
    add_zero, evalCpPowerSeries_mul p hzn (torsionIdealGenPow_mem p k _ _) hH, evalCpPowerSeries_torsionIdealGenPow p hz, hev z hz]
  by_cases h2 : letterMultiplicity w = α
  · have h1 : α - letterMultiplicity w = 0 := by rw [h2]; simp
    rw [if_pos h1, if_pos h2, one_mul]
  · have h1 : ¬ (α - letterMultiplicity w = 0) := by
      intro h1
      apply h2
      funext m
      have hle : ∀ m ∈ Finset.univ, α m ≤ letterMultiplicity w m := fun m _ => by
        have := congrFun h1 m
        simp only [Pi.sub_apply, Pi.zero_apply] at this
        omega
      exact ((Finset.sum_eq_sum_iff_of_le hle).1 (by rw [letterMultiplicity_sum, hw]) m
        (Finset.mem_univ m)).symm
    rw [if_neg h1, if_neg h2, zero_mul]

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision
