import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lastRow_one_apply {R : Type} [CommRing R] (i : Fin m) : lastRow₄ (1 : GL (Fin m) R) i = if i.val + 1 = m then 1 else 0 := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro b _ hb
    split_ifs <;> simp [hb]
  · simp

theorem integralAdele_add_closed (hb : AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x + y) := fun v => by
  rw [map_add]; exact (((hb.nrm v _).2.2 _).2).trans (max_le (hx v) (hy v))
theorem zero_integralAdele : IsIntegralAdele₂ (0 : Ad k) := fun v => by simp
theorem integralAdele_one : IsIntegralAdele₂ (1 : Ad k) := fun v => by simp

def e' : Fin m → Ad k := fun i => lastRow₄ (1 : G k m) i - infiniteInclusion (pinf (lastRow₄ (1 : G k m) i))

theorem e'_inf (hb : AdeleComponentProperties k) (i : Fin m) : pinf (e' (k := k) i) = 0 := by
  simp [e', (hb.infiniteEmbeddingComponents _).1]

theorem cut_iff (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) (x : Fin m → Ad k) : cut M x ↔ ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e' i)) := by
  refine forall_congr' fun i => forall_congr' fun v => ?_
  simp [e', (hb.infiniteEmbeddingComponents _).2 v]

theorem integral_adele_apply_of_cut (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (x : Fin m → Ad k) (h : cut M x) (i : Fin m) : IsIntegralAdele₂ (x i) := by
  have : x i = M.val * ((M⁻¹).val * (x i - lastRow₄ 1 i)) + lastRow₄ 1 i := by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  rw [this]
  refine integralAdele_add_closed hb (isIntegralAdele_mul hM (h i)) ?_
  rw [lastRow_one_apply]; split_ifs
  · exact integralAdele_one
  · exact zero_integralAdele

def CutoffArchimedeanFunction (M : (Ad k)ˣ) (f : (Fin m → EE k) → ℂ) (x : Fin m → Ad k) : ℂ := if cut M x then f (pinf ∘ x) else 0

theorem continuous_infinitePart_comp (hb : AdeleComponentProperties k) : Continuous fun x : Fin m → Ad k => pinf ∘ x :=
  continuous_pi fun i => hb.cont.1.comp (continuous_apply i)

theorem cut_clopen (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) : IsClopen {x : Fin m → Ad k | cut M x} := by
  have : {x : Fin m → Ad k | cut M x} = ⋂ i, (fun x : Fin m → Ad k => (M⁻¹).val * (x i - lastRow₄ 1 i)) ⁻¹' {x | IsIntegralAdele₂ x} := by
    ext x; simp [cut]
  rw [this]
  exact isClopen_iInter_of_finite fun i => hb.opn.preimage (continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem continuous_cutoffTensor (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) (f : (Fin m → EE k) → ℂ) (hf : Continuous f) : Continuous (CutoffArchimedeanFunction M f) := by
  unfold CutoffArchimedeanFunction
  refine Continuous.if ?_ (hf.comp (continuous_infinitePart_comp hb)) continuous_const
  intro a ha
  rw [(cut_clopen hb M).frontier_eq] at ha
  exact ha.elim

theorem hasCompactSupport_Fx (hb : AdeleComponentProperties k) (hbox : St_box) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (f : (Fin m → EE k) → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (CutoffArchimedeanFunction M f) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin m => hbox k R) fun x hx => ?_
  unfold CutoffArchimedeanFunction
  split_ifs with hc
  · by_contra hne
    refine hx fun i _ => ⟨?_, integral_adele_apply_of_cut hb M hM x hc i⟩
    have := hR (subset_tsupport _ (Function.mem_support.2 hne))
    rw [mem_closedBall_zero_iff] at this
    exact (norm_le_pi_norm (pinf ∘ x) i).trans this
  · rfl

theorem ft_Fx_eq_ite_integral [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) {c : ℝ}
    (hc : ∀ (D M : (Ad k)ˣ) (e y : Fin m → Ad k) (f : (Fin m → EE k) → ℂ), IsDif D →
      pinf M.val = 1 → (∀ i, pinf (e i) = 0) → Continuous f → HasCompactSupport f →
      ft (fun x => if ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i)) then f (pinf ∘ x) else 0) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
      c * Real.exp (m * ln M) * conj (psi (e ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0)
    (D M : (Ad k)ˣ) (hD : IsDif D) (hM : pinf M.val = 1) (f : (Fin m → EE k) → ℂ) (hf : Continuous f) (hf' : HasCompactSupport f)
    (y : Fin m → Ad k) : ft (CutoffArchimedeanFunction M f) y = if ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i) then
      c * Real.exp (m * ln M) * conj (psi (e' ⬝ᵥ y)) * ∫ x, conj (ee (x ⬝ᵥ (pinf ∘ y))) * f x else 0 := by
  rw [← hc D M e' y f hD hM (e'_inf hb) hf hf']
  congr 1
  funext x
  simp only [CutoffArchimedeanFunction, cut_iff hb]

theorem archAddChar_continuous : Continuous (ee (k := k)) := by
  unfold ee
  have : Continuous fun x : EE k => Algebra.trace ℝ (EE k) x := (Algebra.trace ℝ (EE k)).continuous_of_finiteDimensional
  fun_prop

theorem archAddChar_zero_eq_one : ee (0 : EE k) = 1 := by simp [ee]

theorem dot_cont (u : Fin m → EE k) : Continuous fun x : Fin m → EE k => x ⬝ᵥ u := by
  unfold dotProduct; fun_prop

instance fmc : IsFiniteMeasureOnCompacts (volume : Measure (Fin m → EE k)) := Measure.pi.isFiniteMeasureOnCompacts _

section V
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def vh (v : (Fin m → EE k) → V) (u : Fin m → EE k) : V := ∫ x, conj (ee (x ⬝ᵥ u)) • v x

theorem integrable_conj_ee_smul (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (u : Fin m → EE k) :
    Integrable fun x => conj (ee (x ⬝ᵥ u)) • v x :=
  ((continuous_conj.comp (archAddChar_continuous.comp (dot_cont u))).smul hv).integrable_of_hasCompactSupport hs.smul_left

theorem integral_conj_ee_mul_eq_apply_vh (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (Λ : V →L[ℂ] ℂ) (u : Fin m → EE k) :
    ∫ x, conj (ee (x ⬝ᵥ u)) * Λ (v x) = Λ (vh v u) := by
  rw [vh, ← Λ.integral_comp_comm (integrable_conj_ee_smul v hv hs u)]
  simp

theorem vectorFourier_zero_eq_integral (v : (Fin m → EE k) → V) : vh v 0 = ∫ x, v x := by
  simp [vh, archAddChar_zero_eq_one]
end V

end GeneralLinearForms.Proofs₂.ContinuationEqualRank
