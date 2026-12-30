import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.OrbitIntegration

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.Cusp
open MeasureTheory Filter Topology Arithmetic
open _root_.ArthurParameters.Spectrum.Induce (IsWeight exists_weight)
open scoped Pointwise ENNReal

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {e e' : ℕ → X → ℝ≥0∞}

theorem mul_le_sq_add (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  obtain h | h := le_total a b
  exacts [le_add_left (by rw [sq]; gcongr), le_add_right (by rw [sq]; gcongr)]

theorem add_sq_le_three (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2) := by grw [add_sq, mul_assoc, mul_le_sq_add a b]; exact le_of_eq (by ring)

theorem lintegral_add_sq {f g : X → ℝ≥0∞} (m : Measurable f) : ∫⁻ x, (f x + g x) ^ 2 ∂μ ≤ 3 * (∫⁻ x, f x ^ 2 ∂μ + ∫⁻ x, g x ^ 2 ∂μ) := by
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun x => add_sq_le_three _ _

variable (μ e) in
def TendstoZeroL2 : Prop := ∃ f ≥ e, (∀ k, Measurable (f k)) ∧ Tendsto (fun k => ∫⁻ x, f k x ^ 2 ∂μ) atTop (𝓝 0)

namespace TendstoZeroL2

theorem zero : TendstoZeroL2 μ fun _ _ => 0 := ⟨_, le_rfl, by simp⟩
theorem mono (h : TendstoZeroL2 μ e) (le : ∀ k x, e' k x ≤ e k x) : TendstoZeroL2 μ e' := h.imp fun _ h => ⟨le_trans le h.1, h.2⟩

theorem tendsto (h : TendstoZeroL2 μ e) : Tendsto (fun k => ∫⁻ x, e k x ^ 2 ∂μ) atTop (𝓝 0) :=
  h.elim fun _ h => tendsto_nhds_bot_mono' h.2.2 fun k => by gcongr; exact h.1 _ _

theorem add : TendstoZeroL2 μ e → TendstoZeroL2 μ e' → TendstoZeroL2 μ fun k x => e k x + e' k x := fun ⟨f, a, m, t⟩ ⟨g, b, n, s⟩ =>
  ⟨f + g, add_le_add a b, fun k => (m k).add (n k),
    tendsto_nhds_bot_mono' (by simpa using ENNReal.Tendsto.const_mul (a := 3) (t.add s) (by simp)) fun k => lintegral_add_sq (m k)⟩

theorem mul (h : TendstoZeroL2 μ e) {c} (ne : c ≠ ⊤) : TendstoZeroL2 μ fun k x => c * e k x := by
  obtain ⟨f, a, m, t⟩ := h
  refine ⟨fun k x => c * f k x, fun k x => mul_le_mul_right (a k x) c, fun k => (m k).const_mul c, ?_⟩
  simpa [mul_pow, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ne)] using ENNReal.Tendsto.const_mul (a := c ^ 2) t (by simpa)

theorem sum {J : Type} {s : Finset J} {e : J → ℕ → X → ℝ≥0∞} (h : ∀ j ∈ s, TendstoZeroL2 μ (e j)) : TendstoZeroL2 μ fun k x => ∑ j ∈ s, e j k x :=
  (Finset.sum_induction e (TendstoZeroL2 μ) (fun _ _ => add) zero h).mono (by simp)

theorem smul {A : Type} [Group A] [MulAction A X] [MeasurableConstSMul A X] [SMulInvariantMeasure A X μ] (h : TendstoZeroL2 μ e) (g : A) :
    TendstoZeroL2 μ fun k x => e k (g • x) := by
  obtain ⟨f, a, m, t⟩ := h
  exact ⟨fun k x => f k (g • x), fun k _ => a k _, fun k => (m k).comp (measurable_const_smul g),
    t.congr fun k => ((measurePreserving_smul g μ).lintegral_comp ((m k).pow_const 2)).symm⟩

end TendstoZeroL2
end

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] (Λ : Subgroup A) [DiscreteTopology Λ] (μ : Measure A) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

local instance countable_discrete : Countable Λ := countable_of_Lindelof_of_discrete

def weight : A → ℝ≥0∞ := (exists_weight (Λ := Λ) Subgroup.isClosed_of_discreteTopology).choose

theorem isWeight : IsWeight Λ (weight Λ) := (exists_weight (Λ := Λ) Subgroup.isClosed_of_discreteTopology).choose_spec

def cover : Measure (A ⧸ Λ) := (μ.withDensity (weight Λ)).map (↑)

variable {Λ} {F F' : A ⧸ Λ → ℝ≥0∞}

theorem lintegral_weight (m : Measurable F) : ∫⁻ x, F x ∂cover Λ μ = ∫⁻ g, weight Λ g * F g ∂μ := by
  rw [cover, lintegral_map m QuotientGroup.measurable_coe]
  exact lintegral_withDensity_eq_lintegral_mul _ (isWeight Λ).1 (m.comp QuotientGroup.measurable_coe)

theorem lintegral_unfold {u : A → ℝ≥0∞} (m : Measurable u) (e : ∀ g : A, F g = ∑' γ : Λ, u (g * γ)) : Measurable F ∧ ∫⁻ x, F x ∂cover Λ μ = ∫⁻ g, u g ∂μ := by
  have : Measurable F := QuotientGroup.measurable_from_quotient.2 (by simp only [Function.comp_def, e]; fun_prop)
  exact ⟨this, by simpa only [lintegral_weight μ this, e] using (isWeight Λ).lintegral μ m⟩

instance instMeasurableConstSMulQuotientSubgroup : MeasurableConstSMul A (A ⧸ Λ) := ⟨fun a => QuotientGroup.measurable_from_quotient.2 (QuotientGroup.measurable_coe.comp (measurable_const_mul a))⟩

instance : SMulInvariantMeasure A _ (cover Λ μ) := ⟨fun a s m => by
  have w := isWeight Λ
  rw [← lintegral_indicator_one m, ← lintegral_indicator_one (measurable_const_smul a m), lintegral_weight μ (measurable_one.indicator m),
    ← lintegral_mul_left_eq_self (μ := μ) _ a]
  refine (lintegral_unfold μ ((w.1.mul ((measurable_one.indicator m).comp QuotientGroup.measurable_coe)).comp (measurable_const_mul a)) fun g => ?_).2
  simp [← mul_assoc, ENNReal.tsum_mul_right, w.2]; rfl⟩

theorem exists_orbit {R : Subgroup A} (normal : ∀ γ ∈ Λ, ∀ ρ ∈ R, γ * ρ * γ⁻¹ ∈ R) (ν : Measure R) [ν.IsMulRightInvariant] [SFinite ν] [ν.IsOpenPosMeasure]
    {w} (hw : IsWeight (Λ.subgroupOf R) w) (one : ∫⁻ ρ, w ρ ∂ν = 1) {V} (o : IsOpen V) (m : Measurable F) (m' : Measurable F')
    (supp : ∀ x, F' x ≠ 0 → ∃ g ∈ V, ∃ ρ : R, ↑(g * ρ.1) = x) (lt : ∫⁻ x, F x ∂cover Λ μ < ∫⁻ x, F' x ∂cover Λ μ) :
    ∃ g ∈ V, ∫⁻ ρ, w ρ * F ↑(g * ρ.1) ∂ν < ∫⁻ ρ, w ρ * F' ↑(g * ρ.1) ∂ν := by
  obtain ⟨β, mβ, pos, fin⟩ : ∃ β : A → ℝ≥0∞, Measurable β ∧ (∀ g, β g ≠ 0 ↔ g ∈ V) ∧ ∫⁻ g, β g ∂μ < ⊤ := by
    obtain ⟨β, pos, m, lt⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ ENNReal.top_ne_zero
    exact ⟨V.indicator (β ·), m.coe_nnreal_ennreal.indicator o.measurableSet, fun g => by simp [(pos g).ne'], (lintegral_mono (V.indicator_le_self _)).trans_lt lt⟩
  have mw := hw.1
  let W (g : A) := ∫⁻ ρ, w ρ * β (g * ρ.1⁻¹) ∂ν
  have mW : Measurable W := by fun_prop
  obtain ⟨D, hD⟩ : ∃ D : A ⧸ Λ → ℝ≥0∞, ∀ g : A, D g = ∑' γ : Λ, W (g * γ) := ⟨fun x => ∑' γ : Λ, W (x.out * γ), fun g => by
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Λ g
    simpa [e, mul_assoc] using (Equiv.mulLeft δ).tsum_eq fun γ : Λ => W (g * γ)⟩
  have : Countable (Λ.subgroupOf R) := Function.Injective.countable (f := fun δ : Λ.subgroupOf R => (⟨δ, δ.2⟩ : Λ)) fun _ _ e => by simpa using e
  have sum (g : A) : D g = ∑' q : Λ ⧸ R.subgroupOf Λ, ∫⁻ ρ, β (g * q.out * ρ.1⁻¹) ∂ν := by
    let e : (Λ ⧸ R.subgroupOf Λ) × Λ.subgroupOf R ≃ Λ := .ofBijective (fun p => p.1.out * ⟨p.2, p.2.2⟩⁻¹) <| by
      refine ⟨fun (q, δ) (q', δ') e => ?_, fun γ => ?_⟩
      · have k (q : Λ ⧸ R.subgroupOf Λ) (δ : Λ.subgroupOf R) : ↑(q.out * (⟨δ, δ.2⟩ : Λ)⁻¹) = q :=
          (QuotientGroup.mk_mul_of_mem _ (inv_mem (by exact δ.1.2))).trans q.out_eq'
        obtain rfl := (k q δ).symm.trans ((congrArg _ e).trans (k q' δ'))
        simpa using e
      obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (R.subgroupOf Λ) γ
      exact ⟨(γ, ⟨⟨δ, δ.2⟩, δ.1.2⟩), by simp [e]⟩
    rw [hD, ← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun q => ?_
    rw [← hw.lintegral ν (u := fun ρ => β (g * q.out * ρ.1⁻¹)) (by fun_prop), ← lintegral_tsum (by fun_prop)]
    simp [e, ENNReal.tsum_mul_left, mul_assoc]
  have inv (g : A) (ρ : R) : D ↑(g * ρ.1) = D g := by
    rw [sum, sum]
    refine tsum_congr fun q => ?_
    rw [← lintegral_mul_right_eq_self _ (⟨_, normal _ q.out⁻¹.2 _ ρ.2⟩ : R)]; simp [mul_assoc]
  have key {F : A ⧸ Λ → ℝ≥0∞} (m : Measurable F) : ∫⁻ x, D x * F x ∂cover Λ μ = ∫⁻ g, β g * ∫⁻ ρ, w ρ * F ↑(g * ρ.1) ∂ν ∂μ := by
    obtain ⟨f, mf, e⟩ : ∃ f, Measurable f ∧ ∀ g : A, F g = f g := ⟨_, m.comp QuotientGroup.measurable_coe, fun _ => rfl⟩
    rw [(lintegral_unfold μ (mW.fun_mul mf) fun g => by simp [← e, ENNReal.tsum_mul_right, hD]).2]
    simp only [e]
    calc _ = ∫⁻ g, ∫⁻ ρ, w ρ * β (g * ρ.1⁻¹) * f g ∂ν ∂μ := lintegral_congr fun g => (lintegral_mul_const _ (by fun_prop)).symm
      _ = ∫⁻ ρ, ∫⁻ g, β g * (w ρ * f (g * ρ)) ∂μ ∂ν := (lintegral_lintegral_swap (by fun_prop)).trans <|
        lintegral_congr fun ρ => by rw [← lintegral_mul_right_eq_self _ ρ.1]; simp [mul_assoc, mul_left_comm]
      _ = _ := (lintegral_lintegral_swap (by fun_prop)).trans (lintegral_congr fun g => lintegral_const_mul _ (by fun_prop))
  have mD := (lintegral_unfold μ mW hD).1
  contrapose! lt
  calc _ ≤ ∫⁻ x, D x * ((D x)⁻¹ * F' x) ∂cover Λ μ := lintegral_mono_ae ?_
    _ ≤ ∫⁻ x, D x * ((D x)⁻¹ * F x) ∂cover Λ μ := ?_
    _ ≤ _ := lintegral_mono fun x => by grw [← mul_assoc, ENNReal.mul_inv_le_one, one_mul]
  · filter_upwards [ae_lt_top mD (ne_of_eq_of_ne (by simpa [one] using key measurable_one) fin.ne)] with x lt
    obtain e | ne := eq_or_ne (F' x) 0
    · simp [e]
    obtain ⟨g, mem, ρ, rfl⟩ := supp x ne
    refine (ENNReal.mul_inv_cancel_left (fun e => ?_) lt.ne).ge
    rw [inv, sum, ENNReal.tsum_eq_zero] at e
    obtain ⟨δ, h⟩ := QuotientGroup.mk_out_eq_mul (R.subgroupOf Λ) 1
    exact (o.preimage (f := fun ρ : R => g * δ.1.1 * ρ.1⁻¹) (by fun_prop)).measure_ne_zero ν ⟨⟨δ, δ.2⟩, by simpa⟩
      (measure_mono_null (fun ρ k => by simpa [h] using (pos _).2 k) ((lintegral_eq_zero_iff (by fun_prop)).1 (e (1 : Λ))))
  rw [key (by fun_prop), key (by fun_prop)]
  refine lintegral_mono fun g => ?_
  obtain e | ne := eq_or_ne (β g) 0
  · simp [e]
  have := QuotientGroup.measurable_coe (S := Λ)
  simp only [inv, mul_left_comm (w _)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  grw [lt g ((pos g).1 ne)]

variable {Γ : Subgroup A} [DiscreteTopology Γ] [MeasurableSpace (A ⧸ Γ)] [BorelSpace (A ⧸ Γ)] (le : Λ ≤ Γ)

theorem measurable_down : Measurable (Subgroup.quotientMapOfLE le) := QuotientGroup.measurable_from_quotient.2 QuotientGroup.continuous_mk.measurable

theorem lintegral_down (μ : Measure (A ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure A _ μ] [(lift μ).IsMulRightInvariant] {D} (h : MeasurableSet D)
    (inj : D.InjOn (Subgroup.quotientMapOfLE le)) {f : A ⧸ Γ → ℝ≥0∞} (m : Measurable f) :
    Measurable ((Subgroup.quotientMapOfLE le '' D).indicator f) ∧
      ∫⁻ x in D, f (Subgroup.quotientMapOfLE le x) ∂cover Λ (lift μ) = ∫⁻ ω, (Subgroup.quotientMapOfLE le '' D).indicator f ω ∂μ := by
  have m := (m.fun_comp (measurable_down le)).indicator h
  have mu := (isWeight Λ).1.fun_mul (m.fun_comp QuotientGroup.measurable_coe)
  rw [← lintegral_indicator h, lintegral_weight _ m, lintegral_lift μ mu]
  let u (g : A) := weight Λ g * D.indicator (fun x => f (Subgroup.quotientMapOfLE le x)) g
  suffices e : ∀ ω, ∑' γ : Γ, u (ω.out * γ) = (Subgroup.quotientMapOfLE le '' D).indicator f ω by
    refine ⟨?_, lintegral_congr e⟩
    rw [← funext fun ω => (tsum_coset (Λ := Γ) u (x := sec Γ ω) (by simp)).trans (e ω)]
    exact .tsum fun γ => mu.comp (by fun_prop)
  intro ω
  have down (γ : Γ) : Subgroup.quotientMapOfLE le ↑(ω.out * γ.1) = ω := by simp
  by_cases mem : ω ∈ Subgroup.quotientMapOfLE le '' D
  swap
  · rw [Set.indicator_of_notMem mem]
    exact ENNReal.tsum_eq_zero.2 fun γ => mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun k => mem ⟨_, k, down γ⟩) _)
  rw [Set.indicator_of_mem mem]
  obtain ⟨g, k, e⟩ := QuotientGroup.exists_mk.1 mem
  rw [tsum_coset (fun g : A => weight Λ g * D.indicator _ ↑g) (y := g) (ω.out_eq'.trans e.symm), ← (Subgroup.inclusion_injective le).tsum_eq]
  · simp [k, ENNReal.tsum_mul_right, (isWeight Λ).2, ← e]
  exact fun γ ne => ⟨⟨γ, by simpa using QuotientGroup.eq.1 (inj k (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul ne)) (by simp))⟩, rfl⟩

end ArthurParameters.Change.Cusp
