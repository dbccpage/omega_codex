import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
open Filter
noncomputable section
namespace UnitaryWhittaker.SplitPlaceEntireness
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
variable {A B : Type}
def FiniteRankFunctions : Submodule ℂ (A → B → ℂ) := Submodule.span ℂ {c | ∃ (α : A → ℂ) (β : B → ℂ), c = fun a b => α a * β b}
theorem FiniteRankFunctions.pure (α : A → ℂ) (β : B → ℂ) : (fun a b => α a * β b) ∈ FiniteRankFunctions := Submodule.subset_span ⟨α, β, rfl⟩
theorem FiniteRankFunctions.mul {c d : A → B → ℂ} (hc : c ∈ FiniteRankFunctions) (hd : d ∈ FiniteRankFunctions) : c * d ∈ FiniteRankFunctions := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul r a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem c hc =>
    obtain ⟨α, β, rfl⟩ := hc
    induction hd using Submodule.span_induction with
    | zero => simp
    | add a b _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul r a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem d hd =>
      obtain ⟨α', β', rfl⟩ := hd
      convert FiniteRankFunctions.pure (α * α') (β * β') using 1
      funext a b; simp; ring
theorem FiniteRankFunctions.sum {ι : Type} [Fintype ι] {c : ι → A → B → ℂ} (h : ∀ i, c i ∈ FiniteRankFunctions) : (fun a b => ∑ i, c i a b) ∈ FiniteRankFunctions := by
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => h i using 1
  funext a b; simp
theorem FiniteRankFunctions.fd {c : A → B → ℂ} (hc : c ∈ FiniteRankFunctions) :
    ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧ ∀ b, (fun a => c a b) ∈ V := by
  induction hc using Submodule.span_induction with
  | zero => exact ⟨⊥, inferInstance, fun b => rfl⟩
  | add a b _ _ h h' =>
    obtain ⟨V, _, h⟩ := h
    obtain ⟨V', _, h'⟩ := h'
    exact ⟨V ⊔ V', inferInstance, fun y => Submodule.add_mem_sup (h y) (h' y)⟩
  | smul r a _ h => obtain ⟨V, _, h⟩ := h; exact ⟨V, inferInstance, fun y => V.smul_mem r (h y)⟩
  | mem c hc =>
    obtain ⟨α, β, rfl⟩ := hc
    refine ⟨Submodule.span ℂ {α}, inferInstance, fun b => Submodule.mem_span_singleton.2 ⟨β b, ?_⟩⟩
    funext a; simp [mul_comm]
theorem skeleton {c : A → B → ℂ} (hc : c ∈ FiniteRankFunctions) {U : Submodule ℂ (A → ℂ)} {U' : Submodule ℂ (B → ℂ)}
    (h : ∀ b, (fun a => c a b) ∈ U) (h' : ∀ a, c a ∈ U') : ∃ (m : ℕ) (α : Fin m → A → ℂ) (β : Fin m → B → ℂ),
      (∀ i, α i ∈ U ∧ β i ∈ U') ∧ ∀ a b, c a b = ∑ i, α i a * β i b := by
  obtain ⟨V0, _, hV⟩ := FiniteRankFunctions.fd hc
  let V := V0 ⊓ U
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_inf_left _ _
  let e := Module.finBasis ℂ V
  let col : B → V := fun b => ⟨_, hV b, h b⟩
  let ev : A → Module.Dual ℂ V := fun a => LinearMap.proj a ∘ₗ V.subtype
  have sp : Submodule.span ℂ (Set.range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun z hz => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 fun e : z.1 = 0 => hz (Subtype.ext e)
    exact ⟨_, ⟨a, rfl⟩, ha⟩
  have k : ∀ l ∈ Submodule.span ℂ (Set.range ev), (fun b => l (col b)) ∈ U' := fun l hl => by
    induction hl using Submodule.span_induction with
    | zero => exact U'.zero_mem
    | add a b _ _ h h' => exact add_mem h h'
    | smul r a _ h => exact U'.smul_mem r h
    | mem l hl => obtain ⟨a, rfl⟩ := hl; exact h' a
  refine ⟨_, fun i => (e i).1, fun i b => e.coord i (col b), fun i => ⟨(e i).2.2, k _ (sp ▸ trivial)⟩, fun a b => ?_⟩
  have := congrArg (ev a) (e.sum_repr (col b))
  rw [map_sum] at this
  refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [ev, mul_comm]
def EntireSeriesSequences (x : ℂ → A → ℂ) (P : ℂ → ℂ) : Submodule ℂ (A → ℂ) where
  carrier := {f | ∃ e, Differentiable ℂ e ∧ ∀ᶠ s in lR, ∃ z, HasSum (fun a => f a * x s a) z ∧ z * P s = e s}
  zero_mem' := ⟨0, differentiable_const _, .of_forall fun s => ⟨0, by simp, by simp⟩⟩
  add_mem' := fun ⟨e, d, h⟩ ⟨e', d', h'⟩ => ⟨e + e', d.add d', (h.and h').mono fun s ⟨⟨z, a, b⟩, ⟨z', a', b'⟩⟩ =>
    ⟨z + z', by simpa [add_mul] using a.add a', by simp [add_mul, b, b']⟩⟩
  smul_mem' := fun r f ⟨e, d, h⟩ => ⟨r • e, d.const_smul r, h.mono fun s ⟨z, a, b⟩ =>
    ⟨r * z, by simpa [mul_assoc] using a.mul_left r, by simp [mul_assoc, b]⟩⟩
theorem main {c : A → B → ℂ} (hc : c ∈ FiniteRankFunctions) {x : ℂ → A → ℂ} {y : ℂ → B → ℂ} {P P' : ℂ → ℂ}
    (h : ∀ b, (fun a => c a b) ∈ EntireSeriesSequences x P) (h' : ∀ a, c a ∈ EntireSeriesSequences y P') :
    (fun p : A × B => c p.1 p.2) ∈ EntireSeriesSequences (fun s p => x s p.1 * y s p.2) (P * P') := by
  obtain ⟨m, α, β, g, e⟩ := skeleton hc h h'
  have : (fun p : A × B => c p.1 p.2) = ∑ i, fun p : A × B => α i p.1 * β i p.2 := by
    funext p; simp [e]
  rw [this]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨⟨e, d, h⟩, e', d', h'⟩ := g i
  refine ⟨e * e', d.mul d', (h.and h').mono fun s ⟨⟨z, a, b⟩, ⟨z', a', b'⟩⟩ => ⟨z * z', ?_, ?_⟩⟩
  · have := HasSum.mul (f := fun a => α i a * x s a) (g := fun b => β i b * y s b) a a'
      (summable_mul_of_summable_norm (f := fun a => α i a * x s a) (g := fun b => β i b * y s b) a.summable.norm a'.summable.norm)
    refine (congrArg (HasSum · _) (funext fun p => ?_)).mp this
    ring
  · simp only [Pi.mul_apply, ← b, ← b']; ring
section
open MeasureTheory NumberField LocalHarmonicAnalysis
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG mN)
open SymplecticTransfer.E2 (nd)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
def EntireIntegralFunctions (c : ℂ) (P : ℂ → ℂ) : Submodule ℂ (GG n v → ℂ) where
  carrier := {f | Continuous f ∧ ∃ e, Differentiable ℂ e ∧ ∀ᶠ s in lR,
    Integrable (fun g => f g * nd (s - c) g) (mN n v) ∧ (∫ g, f g * nd (s - c) g ∂mN n v) * P s = e s}
  zero_mem' := ⟨continuous_const, 0, differentiable_const _, .of_forall fun s => by simp⟩
  add_mem' := fun ⟨c, e, d, h⟩ ⟨c', e', d', h'⟩ => ⟨c.add c', e + e', d.add d', (h.and h').mono
    fun s ⟨⟨a, b⟩, ⟨a', b'⟩⟩ => by
      simp only [Pi.add_apply, add_mul]
      exact ⟨a.add a', by rw [integral_add a a', add_mul, b, b']⟩⟩
  smul_mem' := fun r f ⟨c, e, d, h⟩ => ⟨c.const_smul r, r • e, d.const_smul r, h.mono fun s ⟨a, b⟩ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨a.const_mul r, by rw [integral_const_mul, mul_assoc, b]⟩⟩
theorem EntireIntegralFunctions.gs {c P} {f : GG n v → ℂ} (h : f ∈ EntireIntegralFunctions c P) (hK : ∀ g, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), f (g * k) = f g) :
    (fun ν => (((SymplecticTransfer.δnh v ν ^ 2)⁻¹ : ℝ) : ℂ) * f (SymplecticTransfer.tμ n v ν)) ∈ EntireSeriesSequences (fun s ν => nd (s - c) (SymplecticTransfer.tμ n v ν)) P := by
  obtain ⟨hc, e, d, h⟩ := h
  refine ⟨e, d, h.mono fun s ⟨a, b⟩ => ⟨_, ?_, b⟩⟩
  have := hasSum_integral_measure a
  refine (congrArg (HasSum · _) (funext fun ν => ?_)).mp this
  have : IsProbabilityMeasure (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Set.univ) := inferInstance
  have c2 : Continuous fun g => f g * nd (s - c) g := hc.mul (MirabolicRankinSelberg.continuous_normDetPow _)
  beta_reduce
  rw [integral_smul_nnreal_measure, integral_map (MirabolicRankinSelberg.mt ν).aemeasurable c2.aestronglyMeasurable,
    NNReal.smul_def, Real.coe_toNNReal _ (by positivity), Complex.real_smul, mul_assoc,
    integral_congr_ae (g := fun _ => f (SymplecticTransfer.tμ n v ν) * nd (s - c) (SymplecticTransfer.tμ n v ν)) (.of_forall fun k => by
      simp only [hK _ _ k.2, SymplecticTransfer.E2.normDetPow_mul, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ k.2, mul_one])]
  simp
end
end UnitaryWhittaker.SplitPlaceEntireness
