import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem small (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (v : Pl k) : ∃ z : v.adicCompletion k, z ≠ 0 ∧ ‖z‖ < 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h0 : Valued.v (π : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) := by
    rw [← hπ]; exact v.valuedAdicCompletion_eq_valuation' π
  have h1 := ((hb.nrm v (π : v.adicCompletion k)).2.1 1).1 h0
  have h2 : ‖(π : v.adicCompletion k)‖ < 1 := by
    rw [h1, _root_.zpow_neg, zpow_one]; exact inv_lt_one_of_one_lt₀ (by linarith [(hq k).1 v])
  refine ⟨_, fun h => ?_, h2⟩
  rw [h, norm_zero, _root_.zpow_neg, zpow_one] at h1
  have : (0 : ℝ) < (q v)⁻¹ := by
    have := (hq k).1 v
    positivity
  linarith

theorem deep (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (S : Finset (Pl k)) :
    ∃ M : (Ad k)ˣ, IsModulus₂ S M ∧ ∀ v ∈ S, ‖pv v M.val‖ < 1 := by
  choose z hz0 hz1 using small hq hb (k := k)
  have fin : ∀ f : ∀ v : Pl k, v.adicCompletion k, (∀ v ∉ S, f v = 1) → ∀ᶠ v in cofinite, ‖f v‖ ≤ 1 := by
    intro f hf
    refine Filter.Eventually.mono (S.finite_toSet.compl_mem_cofinite : ∀ᶠ v in cofinite, v ∈ ((S : Set (Pl k))ᶜ)) fun v hv => ?_
    rw [hf v (by simpa using hv)]; simp
  obtain ⟨x, x1, x2⟩ := hb.ex 1 (fun v => if v ∈ S then z v else 1) (fin _ fun v hv => by simp [hv])
  obtain ⟨y, y1, y2⟩ := hb.ex 1 (fun v => if v ∈ S then (z v)⁻¹ else 1) (fin _ fun v hv => by simp [hv])
  have hxy : x * y = 1 := by
    refine hb.ext _ _ (by simp [x1, y1]) fun v => ?_
    rw [map_mul, x2, y2, map_one]
    by_cases hv : v ∈ S
    · simp [hv, hz0 v]
    · simp [hv]
  refine ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, ⟨x1, fun v => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [x2]
    by_cases hv : v ∈ S
    · simp [hv, (hz1 v).le]
    · simp [hv]
  · show ‖pv v x‖ = 1
    have hv' : v ∉ S := by simpa using hv
    rw [x2]; simp [hv']
  · show ‖pv v x‖ < 1
    rw [x2]; simp [hv, hz1 v]

theorem near_mono {S : Set (Pl k)} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y)
    (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S 0 M' y :=
  ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => ((h.2.2 v).2 a b).trans (hM v)⟩⟩

theorem act_one (Λ : G k n → ℂ) : act (Finsupp.single 1 1) Λ = Λ := by
  funext g; simp [act]

theorem near_one (S : Set (Pl k)) (M : (Ad k)ˣ) : Near S 0 M (1 : G k n) := by
  refine ⟨by rw [map_one, Units.val_one, sub_self, norm_zero], fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => ?_⟩⟩
  rw [map_one]; simp

theorem base (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (l₀ : ℕ) (h0 : IsModulus₂ S M₀) :
    ∃ μ M U, UnipotentCutoffData (n := n) c S M₀ l₀ l₀ μ M U := by
  obtain ⟨M₁, m1, m2⟩ := deep hq hb S
  have e : ∀ v, ‖pv v (M₀ * M₁).val‖ = ‖pv v M₀.val‖ * ‖pv v M₁.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]
  have le : ∀ v, ‖pv v (M₀ * M₁).val‖ ≤ ‖pv v M₀.val‖ := fun v => by
    rw [e]; exact mul_le_of_le_one_right (norm_nonneg _) (m1.2.1 v)
  refine ⟨Finsupp.single 1 1, M₀ * M₁, {1}, ⟨?_, fun v => (le v).trans (h0.2.1 v), fun v hv => ?_⟩, le, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, h0.1, m1.1, one_mul]
  · rw [e, h0.2.2 v hv, m1.2.2 v hv, one_mul]
  · rw [e]
    calc ‖pv v M₀.val‖ * ‖pv v M₁.val‖ ≤ 1 * ‖pv v M₁.val‖ := mul_le_mul_of_nonneg_right (h0.2.1 v) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact m2 v hv
  · intro y hy
    have : y = 1 := by
      have := Finsupp.support_single_subset hy
      simpa using this
    subst this
    exact ⟨⟨map_one _, fun v _ => map_one _⟩, fun a b _ => by simp [Matrix.one_apply]⟩
  · intro η hη
    rw [Set.mem_singleton_iff] at hη; subst hη
    exact ⟨near_one _ _, fun a b _ => by simp [Matrix.one_apply]⟩
  · intro η h1 h2
    exact ⟨η, 1, rfl, h2, near_mono h1 le, (mul_one _).symm⟩
  · intro Λ hΛ
    rw [act_one]
    exact fun y g hy => hΛ y g (near_mono hy le)
  · intro Λ g x p _ _ _ _ h1 h2
    omega
  · intro Λ g x _ _ hg _ _
    rw [act_one]
    refine ⟨fun b η hη _ h => ?_, fun h => ?_⟩
    · rw [Set.mem_singleton_iff] at hη; subst hη
      rw [h, mul_one]
    · exact absurd (mul_one g).symm (h g 1 rfl hg)

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → CutoffDataInductionStep → WhittakerRays.St_cut := by
  intro hq hb _ _ h1 k _ _ n c S M₀ l₀ l hc hl hn hS h0
  have key : ∀ d, l₀ + d < n → ∃ μ M U, UnipotentCutoffData (n := n) c S M₀ l₀ (l₀ + d) μ M U := by
    intro d
    induction d with
    | zero => intro _; exact base hq (hb k) c S M₀ l₀ h0
    | succ d ih =>
      intro hd
      obtain ⟨μ, M, U, D⟩ := ih (by omega)
      exact h1 k n c S M₀ l₀ (l₀ + d) μ M U hc (by omega) (by omega) hS D
  obtain ⟨μ, M, U, D⟩ := key (l - l₀) (by omega)
  rw [Nat.add_sub_cancel' hl] at D
  exact ⟨μ, M, U, D.md, D.supp, fun η hη => (D.near η hη).1, D.dec, fun Λ hΛ => ⟨D.lev Λ hΛ, fun g x hg hQ hx =>
    ⟨fun p p1 p2 hT => D.zero Λ g x p hΛ hg hQ hx p1 p2 hT, fun hT => D.val Λ g x hΛ hg hQ hx hT⟩⟩⟩

end GeneralLinearForms.Proofs₂.EisensteinCutoff
