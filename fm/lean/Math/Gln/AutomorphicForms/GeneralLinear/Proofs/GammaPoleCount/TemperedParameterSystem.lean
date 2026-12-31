import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GammaFactors.ParameterSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_top
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.PoleCountAdditivity

variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)}

theorem OH_zero_zero : HasContinuationWithZeroOrders S (fun _ => 0) fun _ => 0 :=
  ⟨fun _ => 1, differentiableOn_const _, ⟨0, fun s _ => by simpa [eulerFactorPolynomial] using hasProd_one⟩, fun s _ => by simp⟩

theorem OH_of_eq_outside_of_le {γ γ' : Sys k} {n n' : ℂ → ℕ} (h : HasContinuationWithZeroOrders S γ n) (e : ∀ v ∉ S, γ' v = γ v) (l : ∀ s : ℂ, 1 / 2 ≤ s.re → n' s ≤ n s) : HasContinuationWithZeroOrders S γ' n' := by
  obtain ⟨H, h1, ⟨σ, h2⟩, h3⟩ := h
  refine ⟨H, h1, ⟨σ, fun s hs => ?_⟩, fun s hs => le_trans (by exact_mod_cast l s hs) (h3 s hs)⟩
  have : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ' v) (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹ := funext fun v => by rw [e v.1 v.2]
  rw [this]
  exact h2 s hs

theorem OH_add_add {γ γ' : Sys k} {n n' : ℂ → ℕ} (h : HasContinuationWithZeroOrders S γ n) (h' : HasContinuationWithZeroOrders S γ' n') : HasContinuationWithZeroOrders S (fun v => γ v + γ' v) fun s => n s + n' s := by
  obtain ⟨H, h1, ⟨σ, h2⟩, h3⟩ := h
  obtain ⟨H', h1', ⟨σ', h2'⟩, h3'⟩ := h'
  refine ⟨H * H', h1.mul h1', ⟨max σ σ', fun s hs => ?_⟩, fun s hs => ?_⟩
  · have := (h2 s (lt_of_le_of_lt (le_max_left _ _) hs)).mul (h2' s (lt_of_le_of_lt (le_max_right _ _) hs))
    simpa only [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add, mul_inv, Pi.mul_apply] using this
  · have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    have hm : {s : ℂ | 0 < s.re} ∈ 𝓝 s := ho.mem_nhds (by show 0 < s.re; linarith)
    rw [analyticOrderAt_mul (h1.analyticAt hm) (h1'.analyticAt hm), Nat.cast_add]
    exact add_le_add (h3 s hs) (h3' s hs)

theorem add_tensorMultiset (a a' b : Multiset ℂ) : ten (a + a') b = ten a b + ten a' b := Multiset.add_bind _ _ _
theorem tR_add (a a' b : ArchimedeanParameterMultiset) : tR (a + a') b = tR a b + tR a' b := Multiset.add_bind _ _ _
theorem dualParameter_add (a a' : ArchimedeanParameterMultiset) : dualParameter (a + a') = dualParameter a + dualParameter a' := Multiset.map_add _ _ _
theorem componentProjection_add (a a' : ArchimedeanParameterMultiset) : pR (a + a') = pR a + pR a' := Multiset.map_add _ _ _
theorem symmetric_parameter_add {a a' : ArchimedeanParameterMultiset} (h : IsSignSymmetricList a) (h' : IsSignSymmetricList a') : IsSignSymmetricList (a + a') := by
  unfold IsSignSymmetricList at *
  rw [Multiset.map_add, h, h']

theorem o2_add {γ γ' b : Sys k} {X X' : (k →+* ℂ) → ArchimedeanParameterMultiset} (h : O2 S γ b X) (h' : O2 S γ' b X') : O2 S (fun v => γ v + γ' v) b fun τ => X τ + X' τ :=
  ⟨OH_of_eq_outside_of_le (OH_add_add h.1 h'.1) (fun v _ => add_tensorMultiset _ _ _) fun s _ => by simp only [poleCount_add, Finset.sum_add_distrib, le_refl],
    OH_of_eq_outside_of_le (OH_add_add h.2 h'.2) (fun v _ => by rw [Multiset.map_add, add_tensorMultiset]) fun s _ => by simp only [dualParameter_add, poleCount_add, Finset.sum_add_distrib, le_refl]⟩

theorem o2_mono {γ γ' b : Sys k} {X X' : (k →+* ℂ) → ArchimedeanParameterMultiset} (h : O2 S γ b X) (e : ∀ v ∉ S, γ' v = γ v)
    (l : ∀ s : ℂ, 1 / 2 ≤ s.re → ∑ τ, pc (X' τ) s ≤ ∑ τ, pc (X τ) s ∧ ∑ τ, pc (dualParameter (X' τ)) s ≤ ∑ τ, pc (dualParameter (X τ)) s) : O2 S γ' b X' :=
  ⟨OH_of_eq_outside_of_le h.1 (fun v hv => by rw [e v hv]) fun s hs => (l s hs).1, OH_of_eq_outside_of_le h.2 (fun v hv => by rw [e v hv]) fun s hs => (l s hs).2⟩

theorem dbl_add (κ : Pl k → ℂ) (a b : Sys k) (v : Pl k) : ArchimedeanConverse.dbl κ (fun u => a u + b u) v = ArchimedeanConverse.dbl κ a v + ArchimedeanConverse.dbl κ b v := by
  simp only [ArchimedeanConverse.dbl, Multiset.map_add]; abel

theorem o2_bind (κ : Pl k → ℂ) (P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset) (b : Sys k) (p : (k →+* ℂ) → ArchimedeanParameterMultiset) (m : Multiset (ℝ × Form k × Sys k))
    (h : ∀ x ∈ m, O2 S (ArchimedeanConverse.dbl κ fun u => (x.2.2 u).map (· * ((q u ^ x.1 : ℝ) : ℂ))) b fun τ => tR (shR (P x.2.1 τ) x.1) (p τ)) :
    O2 S (ArchimedeanConverse.dbl κ (shiftedSatakeUnion m)) b fun τ => tR (lsm m P τ) (p τ) := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨OH_of_eq_outside_of_le OH_zero_zero (fun v _ => by simp [ArchimedeanConverse.dbl, shiftedSatakeUnion, ten]) fun s _ => by simp [lsm, tR, pc, lR],
      OH_of_eq_outside_of_le OH_zero_zero (fun v _ => by simp [ArchimedeanConverse.dbl, shiftedSatakeUnion, ten]) fun s _ => by simp [lsm, tR, pc, lR, dualParameter]⟩
  | cons x m ih =>
    refine o2_mono (o2_add (h x (Multiset.mem_cons_self _ _)) (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))) (fun v _ => ?_) fun s _ => ?_
    · rw [← dbl_add]
      simp only [ArchimedeanConverse.dbl, shiftedSatakeUnion, Multiset.cons_bind]
    · simp only [lsm, Multiset.cons_bind, tR_add, le_refl, and_self]

theorem poleCount_eq_zero_of_pos {a : ArchimedeanParameterMultiset} {s : ℂ} (h : ∀ x ∈ a, 0 < s.re + ((|x.1| : ℤ) : ℝ) / 2 + x.2.re) : pc a s = 0 := by
  rw [pc, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  rintro p hp ⟨j, hj⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
  have h1 := congrArg re hj
  have h2 := h x hx
  simp only [add_re, div_ofNat_re, intCast_re, neg_re, natCast_re] at h1
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

theorem pc_eq_zero_of_half_le_re {a : ArchimedeanParameterMultiset} {s : ℂ} (hs : 1 / 2 ≤ s.re) (h : ∀ x ∈ a, -1 / 2 < x.2.re) : pc a s = 0 := poleCount_eq_zero_of_pos fun x hx => by
  have := h x hx
  have : (0 : ℝ) ≤ ((|x.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
  linarith

theorem multisetParameterSum_add (P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset) (m m' : Multiset (ℝ × Form k × Sys k)) (τ) : lsm (m + m') P τ = lsm m P τ + lsm m' P τ := Multiset.add_bind _ _ _
theorem localParameterMultiset_add (m m' : Multiset (ℝ × Form k × Sys k)) (v) : shiftedSatakeUnion (m + m') v = shiftedSatakeUnion m v + shiftedSatakeUnion m' v := Multiset.add_bind _ _ _

theorem sys (c : Form k) (hc : c.IsTemperedAtAlmostAllPlaces) : ∃ (S : Finset (Pl k)) (a : Sys k), Par c S a ∧ ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := by
  have hf : {v | ¬ ∃ a, Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hc
  have : ∀ v, ∃ a, v ∉ hf.toFinset → Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v => by
    by_cases h : ∃ a, Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hf.mem_toFinset.2 h) h'⟩
  choose a ha using this
  exact ⟨_, a, fun v hv => (ha v hv).1, fun v hv => (ha v hv).2⟩

end GeneralLinearForms.Proofs₂.GammaPoleCount_top
