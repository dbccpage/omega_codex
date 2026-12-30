import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.L_c69

theorem bound (Ce C1 Kb D : ℝ) (hKb : 0 ≤ Kb) : ∃ C : ℝ, ∀ lgS l nL : ℝ, 1 ≤ lgS → l ≤ 0 → -l ≤ D * lgS → 0 ≤ nL → nL ≤ Kb →
    Ce * (1 + C1 * nL * Real.exp (-C1 * l)) * Real.exp (-Ce * l) ≤ Real.exp (C * lgS) := by
  refine ⟨|Ce| + |C1| * Kb + |C1| * |D| + |Ce| * |D|, fun lgS l nL h1 hl hD h0 hK => ?_⟩
  have hl' : -l ≤ |D| * lgS := hD.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith))
  have key : ∀ c : ℝ, Real.exp (-c * l) ≤ Real.exp (|c| * |D| * lgS) := by
    intro c
    apply Real.exp_le_exp.2
    have : -c * l = c * (-l) := by ring
    rw [this]
    calc c * (-l) ≤ |c| * (-l) := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
      _ ≤ |c| * (|D| * lgS) := mul_le_mul_of_nonneg_left hl' (abs_nonneg c)
      _ = _ := by ring
  have hE1 : 1 ≤ Real.exp (|C1| * |D| * lgS) := Real.one_le_exp (by positivity)
  have hck : 0 ≤ |C1| * Kb := mul_nonneg (abs_nonneg C1) hKb
  have a1 : Ce * (1 + C1 * nL * Real.exp (-C1 * l)) ≤ |Ce| * (1 + |C1| * Kb * Real.exp (|C1| * |D| * lgS)) := by
    calc _ ≤ |Ce * (1 + C1 * nL * Real.exp (-C1 * l))| := le_abs_self _
      _ = |Ce| * |1 + C1 * nL * Real.exp (-C1 * l)| := abs_mul _ _
      _ ≤ |Ce| * (1 + |C1| * Kb * Real.exp (|C1| * |D| * lgS)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |1 + C1 * nL * Real.exp (-C1 * l)| ≤ |1| + |C1 * nL * Real.exp (-C1 * l)| := abs_add_le _ _
          _ = 1 + |C1| * nL * Real.exp (-C1 * l) := by
            rw [abs_one, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + |C1| * Kb * Real.exp (|C1| * |D| * lgS) := by
            have := key C1
            gcongr
  have a2 : 1 + |C1| * Kb * Real.exp (|C1| * |D| * lgS) ≤ Real.exp (|C1| * Kb * lgS) * Real.exp (|C1| * |D| * lgS) := by
    have : 1 + |C1| * Kb ≤ Real.exp (|C1| * Kb * lgS) := by
      have := Real.add_one_le_exp (|C1| * Kb * lgS)
      nlinarith
    nlinarith
  have a3 : |Ce| ≤ Real.exp (|Ce| * lgS) := by
    have := Real.add_one_le_exp (|Ce| * lgS)
    nlinarith [abs_nonneg Ce]
  calc _ ≤ (|Ce| * (1 + |C1| * Kb * Real.exp (|C1| * |D| * lgS))) * Real.exp (|Ce| * |D| * lgS) :=
        mul_le_mul a1 (key Ce) (Real.exp_pos _).le (by positivity)
    _ ≤ (Real.exp (|Ce| * lgS) * (Real.exp (|C1| * Kb * lgS) * Real.exp (|C1| * |D| * lgS))) * Real.exp (|Ce| * |D| * lgS) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem good_mono {S : Finset (Pl k)} {E : Pl k → ℂ → ℂ} {s₀ : ℂ} {σ₀ R B B' : ℝ} {P P' : Prop} (h : Good S E s₀ σ₀ R B P)
    (hB : B ≤ B') (hP : P → P') : Good S E s₀ σ₀ R B' P' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, fun s a b => (h2 s a b).trans hB, h3, fun a b => hP (h4 a b)⟩

theorem one_le_logSize_places (hq : NumberFieldPlaces.St_q1) (S : Finset (Pl k)) : 1 ≤ lg S := by
  unfold lg
  have : 0 ≤ ∑ v ∈ S, Real.log (q v) := Finset.sum_nonneg fun v _ => Real.log_nonneg (by linarith [(hq k).1 v])
  linarith

theorem ln_pow_and_ln_nonpos_of_modulus {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : ln (M ^ e) = e * ln M ∧ ln M ≤ 0 := by
  have hs : (Function.mulSupport fun v : Pl k => ‖pv v M.val‖).Finite :=
    S.finite_toSet.subset fun v hv => by_contra fun hS => hv (h.2.2 v hS)
  have hp : 0 < (∏ᶠ v : Pl k, ‖pv v M.val‖) ∧ (∏ᶠ v : Pl k, ‖pv v M.val‖) ≤ 1 := by
    refine finprod_induction (fun x : ℝ => 0 < x ∧ x ≤ 1) ⟨one_pos, le_rfl⟩
      (fun x y hx hy => ⟨mul_pos hx.1 hy.1, mul_le_one₀ hx.2 hy.1.le hy.2⟩) fun v => ⟨?_, h.2.1 v⟩
    exact norm_pos_iff.2 ((M.isUnit.map (pv v)).ne_zero)
  constructor
  · unfold ln
    rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow, map_one, one_mul, one_mul]
    simp only [map_pow, norm_pow]
    rw [← finprod_pow hs, Real.log_pow]
  · unfold ln
    rw [h.1, map_one, one_mul]
    exact Real.log_nonpos hp.1.le hp.2

theorem hasAllGauges_mul_bounded {a : ℕ → G k n → ℂ} (h : HasAllGauges a) (b : ℕ → G k n → ℂ) (Kb : ℝ) (hb : ∀ p g, ‖b p g‖ ≤ Kb) :
    HasAllGauges fun p g => a p g * b p g := by
  intro p hp N
  obtain ⟨M, K, hK⟩ := h p hp N
  refine ⟨M, K * Kb, ?_⟩
  intro y t o hy ho
  rw [norm_mul]
  calc _ ≤ (K * ∏ i : Fin n with p ≤ i.val ∧ i.val < n, gz N M (rt t i).val) * Kb :=
        mul_le_mul (hK y t o hy ho) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK y t o hy ho))
    _ = _ := by ring

theorem near_eps {S : Set (Pl k)} {ε ε' : ℝ} {M : (Ad k)ˣ} {y : G k n} (h : Near S ε M y) (he : ε ≤ ε') : Near S ε' M y :=
  ⟨h.1.trans he, h.2⟩

theorem lev_mono {M M' : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev Set.univ M φ) (hM : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) :
    Lev Set.univ M' φ := fun y g hy => h y g (near_univ hy fun v _ => hM v)

theorem close (hc : AdelicGLComponentProperties k n) (W : G k n → ℂ) (hW : Continuous W) (M₁ : (Ad k)ˣ) (hlev : Lev Set.univ M₁ W) (g₀ : G k n)
    (δ : ℝ) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Set (Pl k)) (ε₁ : ℝ) (M : (Ad k)ˣ) (σ : G k n), ε₁ ≤ ε →
      (∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖) → Near S ε₁ M σ → ‖W (g₀ * σ) - W g₀‖ ≤ δ := by
  have hU : {y : G k n | ‖W (g₀ * y) - W g₀‖ < δ} ∈ 𝓝 (1 : G k n) := by
    have hcont : Continuous fun y : G k n => ‖W (g₀ * y) - W g₀‖ :=
      ((hW.comp (continuous_const.mul continuous_id)).sub continuous_const).norm
    refine (isOpen_lt hcont continuous_const).mem_nhds ?_
    simpa using hδ
  obtain ⟨ε, Mc, hε, _, hN⟩ := hc.nhd' _ hU
  refine ⟨ε, hε, fun S ε₁ M σ h1 hM hσ => ?_⟩
  have hf : Near S 0 M ((jE (glInfiniteComponent σ))⁻¹ * σ) := by
    have e1 : ∀ v, gv v ((jE (glInfiniteComponent σ))⁻¹ * σ) = gv v σ := by
      intro v; rw [map_mul, map_inv, (hc.jE _).2 v, inv_one, one_mul]
    refine ⟨?_, fun v hv => by rw [e1]; exact hσ.2.1 v hv, fun v => by rw [e1]; exact hσ.2.2 v⟩
    rw [map_mul, map_inv, (hc.jE _).1, inv_mul_cancel]; simp
  have hi : Near Set.univ ε Mc (jE (glInfiniteComponent σ) : G k n) := by
    refine ⟨by rw [(hc.jE _).1]; exact hσ.1.trans h1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    rw [(hc.jE _).2 v]
    exact ⟨one_mem _, fun a b => by simp⟩
  have e2 : g₀ * σ = g₀ * jE (glInfiniteComponent σ) * ((jE (glInfiniteComponent σ))⁻¹ * σ) := by group
  rw [e2, hlev _ _ (near_univ hf hM)]
  exact (hN _ hi).le

variable [AdeleTopologyProperties k]

theorem co_bd (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) (g : G k n) : ‖co c p φ g‖ ≤ ‖φ‖ := by
  obtain ⟨L, hL1, hL⟩ := (h1 k n c).clm p
  rw [← hL φ]
  calc ‖L φ g‖ ≤ ‖L φ‖ := (L φ).norm_coe_le_norm g
    _ ≤ ‖L‖ * ‖φ‖ := L.le_opNorm φ
    _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
    _ = _ := one_mul _

theorem co_cont (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : Continuous (co c p φ) := by
  obtain ⟨L, _, hL⟩ := (h1 k n c).clm p
  rw [← hL φ]; exact (L φ).continuous

theorem co_lev (h1 : St_co1) (c : k) (p : ℕ) (φ : G k n → ℂ) {S : Set (Pl k)} {M : (Ad k)ˣ} (h : Lev S M φ) : Lev S M (co c p φ) := by
  intro y g hy
  rw [← (h1 k n c).rt p φ y g]
  congr 1
  funext x; exact h y x hy

end GeneralLinearForms.Proofs₂.PairIntegralEqualRank
