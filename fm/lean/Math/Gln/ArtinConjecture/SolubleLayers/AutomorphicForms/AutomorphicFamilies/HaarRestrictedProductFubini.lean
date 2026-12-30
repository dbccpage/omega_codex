import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.X.Fr.AdeleConjugation
open MeasureTheory Topology
variable {G W : Type} [AddCommGroup G] [TopologicalSpace G]

variable (G) in
structure Fac where
  Y : Type
  [grp : NormedAddCommGroup Y]
  [proper : ProperSpace Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  ν : Measure Y
  [haar : ν.IsAddHaarMeasure]
  π : G →+ Y
  s : Y → G
  O : Set Y
  cπ : Continuous π
  cs : Continuous s
  inv : ∀ y, π (s y) = y
  cpt : IsCompact O
  nhd : O ∈ 𝓝 0
attribute [instance] Fac.grp Fac.proper Fac.meas Fac.borel Fac.haar

abbrev Fac.pi (L : Fac G) (ι : Type) [Fintype ι] : Fac (ι → G) :=
  .mk (ι → L.Y) (.pi fun _ => L.ν) (L.π.compLeft ι) (fun y a => L.s (y a)) (.pi .univ fun _ => L.O) (continuous_pi fun a => L.cπ.comp (continuous_apply a))
    (continuous_pi fun a => L.cs.comp (continuous_apply a)) (fun _ => funext fun _ => L.inv _) (isCompact_univ_pi fun _ => L.cpt) (set_pi_mem_nhds Set.finite_univ fun _ _ => L.nhd)

def Fac.vol (L : Fac G) : ℂ := L.ν.real L.O
theorem Fac.vol_ne (L : Fac G) : L.vol ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨(L.ν.measure_pos_of_mem_nhds L.nhd).ne', L.cpt.measure_ne_top⟩)

variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SFinite μ]

theorem Fac.integral (L : Fac G) (h : ∀ y, MeasurePreserving (L.s y + ·) μ μ) (ne : μ.real (L.π ⁻¹' L.O) ≠ 0) (F : L.Y → ℂ) :
    ∫ b, F (L.π b) ∂μ = μ.real (L.π ⁻¹' L.O) * (L.vol⁻¹ * ∫ y, F y ∂L.ν) := by
  have m := L.cπ.measurable
  have : NeZero μ := ⟨fun e => by simp [e] at ne⟩
  by_cases a : AEStronglyMeasurable F L.ν
  swap
  · rw [integral_non_aestronglyMeasurable a, mul_zero, mul_zero]
    refine integral_non_aestronglyMeasurable fun k => a ?_
    have q : Measure.QuasiMeasurePreserving (fun z : L.Y × G => L.s z.1 + z.2) (L.ν.prod μ) μ :=
      QuasiMeasurePreserving.prod_of_right (L.cs.fst'.add continuous_snd).measurable (.of_forall fun y => (h y).quasiMeasurePreserving)
    obtain ⟨b, k⟩ := (k.comp_quasiMeasurePreserving q).prodMk_right.exists
    simpa [Function.comp_def, L.inv] using k.comp_measurePreserving (measurePreserving_sub_right L.ν (L.π b))
  rw [← map_measureReal_apply m L.cpt.measurableSet] at ne ⊢
  have : (μ.map L.π).IsAddLeftInvariant := ⟨fun y => ((m.measurePreserving μ).of_semiconj (h y) (fun b => by simp [L.inv]) (measurable_const_add y)).map_eq⟩
  have : IsFiniteMeasureOnCompacts (μ.map L.π) := ⟨fun _ c =>
    measure_lt_top_of_isCompact_of_isAddLeftInvariant' ⟨0, mem_interior_iff_mem_nhds.2 L.nhd⟩ (ENNReal.toReal_ne_zero.1 ne).2 c⟩
  obtain ⟨c, e⟩ : ∃ c : NNReal, μ.map L.π = c • L.ν := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  rw [← integral_map m.aemeasurable (e ▸ a.smul_measure c), e, integral_smul_nnreal_measure, measureReal_nnreal_smul_apply, Complex.ofReal_mul, mul_assoc, ← Fac.vol,
    mul_inv_cancel_left₀ L.vol_ne]; rfl

theorem fubini [μ.IsAddLeftInvariant] (L : W → Fac G) (orth : ∀ v w, w ≠ v → ∀ y, (L v).π ((L w).s y) = 0) (ne : μ.real {b | ∀ w, (L w).π b ∈ (L w).O} ≠ 0)
    (T : Finset W) (F : ∀ w, (L w).Y → ℂ) : ∫ b, {b | ∀ w ∉ T, (L w).π b ∈ (L w).O}.indicator (fun b => ∏ w ∈ T, F w ((L w).π b)) b ∂μ =
      μ.real {b | ∀ w, (L w).π b ∈ (L w).O} * ∏ w ∈ T, (L w).vol⁻¹ * ∫ y, F w y ∂(L w).ν := by
  have m : MeasurableSet {b | ∀ w ∉ T, (L w).π b ∈ (L w).O} := by
    simp only [Set.setOf_forall]; exact (isClosed_iInter fun w => isClosed_iInter fun _ => (L w).cpt.isClosed.preimage (L w).cπ).measurableSet
  let P : Fac G := .mk (∀ w : T, (L w).Y) (.pi fun w => (L w).ν) (Pi.addMonoidHom fun w => (L w).π) (fun y => ∑ w : T, (L w).s (y w)) (.pi .univ fun w => (L w).O)
    (continuous_pi fun w => (L w).cπ) (continuous_finset_sum _ fun w _ => (L w).cs.comp (continuous_apply w))
    (fun y => funext fun v => (map_sum (L v).π _ _).trans ((Fintype.sum_eq_single v fun w n => orth v w (Subtype.val_injective.ne n) _).trans ((L v).inv _)))
    (isCompact_univ_pi fun w => (L w).cpt) (set_pi_mem_nhds Set.finite_univ fun w _ => (L w).nhd)
  have e : (μ.restrict {b | ∀ w ∉ T, (L w).π b ∈ (L w).O}).real (P.π ⁻¹' P.O) = μ.real {b | ∀ w, (L w).π b ∈ (L w).O} :=
    (measureReal_restrict_apply' m).trans (congrArg _ (Set.ext fun b => ⟨fun h w => by_cases (fun t => h.1 ⟨w, t⟩ trivial) (h.2 w), fun h => ⟨fun w _ => h w, fun w _ => h w⟩⟩))
  simp only [integral_indicator m, ← T.prod_coe_sort]
  refine (P.integral _ (fun y => ?_) (e.trans_ne ne) fun y => ∏ w : T, F w (y w)).trans ?_
  · convert (measurePreserving_add_left μ (P.s y)).restrict_preimage m using 2
    refine Set.ext fun b => forall₂_congr fun v n => ?_
    rw [map_add, show (L v).π (P.s y) = 0 from (map_sum (L v).π _ _).trans (Fintype.sum_eq_zero _ fun w => orth v w (ne_of_mem_of_not_mem w.2 n) _), zero_add]
  have v : P.vol = ∏ w : T, (L w).vol := by simp only [Fac.vol, Measure.real, ← Complex.ofReal_prod, ← ENNReal.toReal_prod]; exact congrArg _ (congrArg _ (Measure.pi_pi _ _))
  rw [e, v, Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← integral_fintype_prod_eq_prod]

theorem integral_curry {A B J : Type} [Fintype A] [Fintype B] [Fintype J] (e : A × B ≃ J) (F : (A → B → ℝ) → ℂ) : ∫ x, F x = ∫ x : J → ℝ, F fun a b => x (e (a, b)) := by
  let E : (A → B → ℝ) ≃ᵐ (J → ℝ) := ⟨⟨fun x j => x (e.symm j).1 (e.symm j).2, fun x a b => x (e (a, b)), fun x => by simp, fun x => by simp⟩,
    by simp only [Equiv.coe_fn_mk]; fun_prop, CompatibilityTheory.measurable_pi_lambda _ fun a => CompatibilityTheory.measurable_pi_lambda _ fun b => measurable_pi_apply _⟩
  have : MeasurePreserving E := ⟨E.measurable, (Measure.pi_eq fun s _ => by
    rw [E.map_apply, show E ⁻¹' .pi .univ s = .pi .univ fun a => .pi .univ fun b => s (e (a, b)) by ext; simp [E, e.surjective.forall], ← e.prod_comp]
    simp only [volume_pi_pi, Fintype.prod_prod_type]).symm⟩
  exact (this.symm.integral_comp' F).symm

end ArtinSoluble.X.Fr.AdeleConjugation
