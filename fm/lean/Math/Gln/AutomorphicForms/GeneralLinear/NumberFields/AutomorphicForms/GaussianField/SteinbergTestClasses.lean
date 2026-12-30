import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open RamanujanBound.Change (detPos detPos_mul continuous_detPos)
namespace U
section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
def TestOf (D : Data k n) (m : ℕ) (α : Pl k → Fin m → ℂ) : Prop := ∃ (τ : _) (φ : G k m → ℂ), Arcs.InClass α φ ∧ φ ≠ 0 ∧ Op.Q1 D τ φ ∧ D.Unr φ
def SteinbergTestHypothesis (D : Data k n) (m : ℕ) : Prop := ∀ θ > (1 : ℝ), Arcs.Hyp (fun i v => conj (D.a i v)) n θ m {α | TestOf D m α}
variable (k)
def St_supB : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) ε κ (η : ℝ → ℂ) M (c σ : ℝ), SteinbergTestHypothesis D m → D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η →
  IsModulus₂ D.S M → 0 < c → ∃ C > (0 : ℝ), ∀ x ≥ (0 : ℝ), ∀ τ α φ, ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → TestOf D m α → Arcs.InClass α φ →
    D.FixU M τ φ → Arcs.IsUniformlyBoundedBy φ 1 → Arcs.IsUniformlyBoundedBy (opD D.S (fun y => conj (near η x κ y)) φ) (C * Real.exp (-σ * x))
def St_op : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) ε κ (η : ℝ → ℂ) (c σ : ℝ), Even m → 4 ≤ m → SteinbergTestHypothesis D m → D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η → 0 < c →
  ∃ C : ℝ, ∀ x ≥ (0 : ℝ), ∀ τ (t : ℕ) (φ : G k m → ℂ), ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → Arcs.Aut φ → Arcs.n2 φ < ⊤ →
    (∀ z g, ln z = 0 → φ (blockScalarDiagonal m z * g) = φ g) → D.RightConditionsAtPlaces τ φ → D.Unr φ → D.OddK φ →
    Arcs.n2 (opS D.S (near η x κ) (D.LL t φ)) ≤ .ofReal (C * (Real.exp ((1 - m) / 2 * x) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) + Real.exp (-σ * x))) * Arcs.n2 φ
def St_key : Prop := ∀ n ≥ 1, ∃ s : ℕ, ∀ m (h : n + 1 < m), Even m → 4 ≤ m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (D : Data k n) (X : ConverseChoices D h ε), SteinbergTestHypothesis D m → X.Key s
def ConverseThickness : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ D : Data k n, SteinbergTestHypothesis D m → ∃ V : G k (n + 1) → ℂ, Series D.S D.sys V

def St_converse : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ D : Data k n, SteinbergTestHypothesis D m → LanglandsGroupStatements.IsWeaklyAutomorphic D.sys
end

open SecondSupremumBound Arcs in
theorem s_supB (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_supB k := by
  intro n hn m h D ε κ η M c σ hyp hκ hη hs hM hc
  obtain ⟨Φ, hΦ, hops⟩ := hκ.ops
  set e := min c 1
  have e0 : 0 < e := lt_min hc one_pos
  have e1 : e ≤ 1 := min_le_right _ _
  have ha : Bdd fun i v => conj (D.a i v) := fun i v => by rw [Complex.norm_conj, D.norm]; split_ifs <;> simp
  have hm : 1 ≤ m := by omega
  have hη' : ContDiff ℝ ∞ fun t => conj (η t) := Complex.conjCLE.contDiff.comp hη
  have hs' : HasCompactSupport fun t => conj (η t) := hs.comp_left (g := fun z : ℂ => conj z) (map_zero _)
  obtain ⟨B, hB⟩ := Arcs.s_line _ ha n hn (1 + e) (by linarith) m hm _
    (s_cont Arcs.s_ht s_haar s_class (s_fin Arcs.s_ht s_haar) s_euler (s_inf s_euler) _ ha n hn (1 + e) (by linarith) m hm _ (hyp _ (by linarith)))
    Φ (m + 1) _ hΦ (by linarith) hη' hs'
  set s := (|σ| + m + |B|) / e ^ 2
  have s0 : 0 ≤ s := by positivity
  have s1 : e ^ 2 * s = |σ| + m + |B| := mul_div_cancel₀ _ (by positivity)
  obtain ⟨C, C0, hC⟩ := hB s s0
  obtain ⟨K, K1, hK⟩ := exists_radii D.S (fun v => pv v M.val) (fun v => ⟨(M.isUnit.map (pv v)).ne_zero, hM.2.1 v⟩) D.u (⟨m - 1, by omega⟩ : Fin m)
  set N := (1 + e) * s + |B|
  have N0 : 0 ≤ N := by positivity
  refine ⟨C * (K ^ n) ^ (m + N), by positivity, fun x hx τ α φ τ1 τ2 hα hφ hU h1 g => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at τ2
    exact τ2.not_gt (Real.exp_pos _)
  have τp := norm_pos_iff.2 τ0
  obtain ⟨t, d, b, hR, t1, t2, t3, t4⟩ := hK τ τ0 τ1
  obtain ⟨Cη, hCη⟩ := hη'.continuous.bounded_above_of_compact_support hs'
  have φc : Continuous φ := let ⟨⟨_, h⟩, _⟩ := hφ; h.1.1
  set F := fun y : G k m => conj (η (detPos y - x)) * φ (g * y) with hF
  have Fc : Continuous F := (hη'.continuous.comp (continuous_detPos.sub continuous_const)).mul (φc.comp (continuous_const.mul continuous_id))
  have Fb (y) : ‖F y‖ ≤ Cη * 1 := by
    rw [norm_mul]; exact mul_le_mul (hCη _) (h1 _) (norm_nonneg _) ((norm_nonneg _).trans (hCη 0))
  set Q := (K * ‖τ‖⁻¹) ^ n with hQ
  have Q1 : 1 ≤ Q := one_le_pow₀ (one_le_mul_of_one_le_of_one_le K1 ((one_le_inv₀ τp).2 τ1))
  have key := drops (isOff D.S) hR (a := fun i v => conj (D.a i v)) (φ := Φ) (w := m + 1) (fun i ξ => int_ker hm hΦ (by simp) (ha i) ξ)
    (fun i v hv => by rw [map_eq_zero, ← norm_eq_zero, D.norm, ite_eq_left hv]) n F (C * Q ^ N * Real.exp (-s * x)) ⟨Fc, _, Fb⟩
    (fun y y1 y2 y3 g' => by
      have yK (v) (hv : v ∈ D.S) := cell_K (hR.le v) (hR.det v) (y3 v hv)
      have uS := (Finset.mem_sdiff.1 D.sets.2.2.1).1
      have := KernelSupportBounds.detPos_principal (mem_one y1 fun v => by
        by_cases hv : v ∈ D.S
        exacts [yK v hv, y2 v hv ▸ one_mem _])
      simp only [hF]
      rw [detPos_mul, this, add_zero, ← mul_assoc, hU y _ ⟨y1, y2⟩ (fun v hv => ⟨yK v (Finset.mem_of_mem_erase hv), fun i j =>
        (y3 v (Finset.mem_of_mem_erase hv) i j).trans (t1 v i)⟩) ⟨yK _ uS, fun j hj => ?_⟩]
      have := (y3 _ uS _ j).trans t2
      rw [Matrix.sub_apply, one_apply_ne (fun q => by have := congrArg Fin.val q; simp only at this; omega), sub_zero] at this
      rw [lastRow_eq_row (l := ⟨m - 1, by omega⟩) _ (by simp only; omega)]
      exact this)
    fun ξ hξ => by
      have := hC ξ x α hα φ hφ h1 g
      rw [← mul_one g, ← ops_left, abs_of_nonneg hx] at this
      simp only [mul_one, detPos_mul, add_sub_cancel_left, ofReal_add, ofReal_natCast, ofReal_one] at this
      refine this.trans ?_
      have q : hts ξ n ≤ Q := 
        (Finset.prod_le_prod₀ (fun i _ => AdelicMatrixHeights.ht_nonneg _) fun i _ => t4 _ (hξ i)).trans_eq (by rw [Finset.prod_const, Finset.card_range])
      have q1 := one_le_heights ξ n
      have : hts ξ n ^ ((1 + e) * s + B) ≤ Q ^ N :=
        (Real.rpow_le_rpow_of_exponent_le q1 (by linarith [le_abs_self B])).trans (Real.rpow_le_rpow (by linarith) q N0)
      gcongr
  have eq : opD D.S (fun y => conj (near η x κ y)) φ g = ops (fun i v => conj (D.a i v)) Φ (m + 1) 0 n (fun y => F (off D.S y)) 1 := by
    rw [hops (fun y => F (off D.S y)) ⟨Fc.comp (Base.cont_off _), _, fun _ => Fb _⟩]
    refine congrArg (integral _) (funext fun y => ?_)
    by_cases q : κ y = 0
    · simp [near, q]
    · simp only [near, hF, one_mul, map_mul, (isOff D.S).detPos (hκ.supp y q).2.2.1, Base.detPos_eq y]
      ring
  rw [eq]
  refine key.trans ?_
  have q1 : (∏ v ∈ D.S, ∏ i, ‖t v i‖ ^ m)⁻¹ ^ n ≤ Q ^ (m : ℝ) := by
    rw [Real.rpow_natCast, hQ, ← pow_mul, mul_comm n, pow_mul]
    exact pow_le_pow_left₀ (inv_nonneg.2 (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)) t3 _
  have q2 : Q ≤ K ^ n * Real.exp ((1 - e) * x) := by
    rw [hQ, mul_pow, inv_pow]
    refine mul_le_mul_of_nonneg_left ((inv_anti₀ (Real.exp_pos _) τ2).trans ?_) (by positivity)
    rw [← Real.exp_neg, Real.exp_le_exp]
    nlinarith [min_le_left c 1]
  have q3 : (1 - e) * (m + N) - s ≤ -σ := by
    have : (1 - e) * (m + N) - s = (1 - e) * (m + |B|) - e ^ 2 * s := by simp only [N]; ring
    have p : 0 ≤ e * (m + |B|) := by positivity
    linarith [le_abs_self σ]
  calc _ ≤ Q ^ (m : ℝ) * (C * Q ^ N * Real.exp (-s * x)) := by gcongr
    _ = C * Q ^ (m + N) * Real.exp (-s * x) := by rw [Real.rpow_add (by linarith) m N]; ring
    _ ≤ C * (K ^ n * Real.exp ((1 - e) * x)) ^ (m + N) * Real.exp (-s * x) := by gcongr
    _ = C * (K ^ n) ^ (m + N) * Real.exp (((1 - e) * (m + N) - s) * x) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← mul_assoc C, mul_assoc (C * _), ← Real.exp_add]
      congr 2; ring
    _ ≤ _ := by gcongr

end U
end GeneralLinearForms.Steinberg
