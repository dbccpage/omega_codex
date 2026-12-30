import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.LeviDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CuspidalBasic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SumsOfProducts
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothKFinite
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.FiniteDimensionalSections
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ContinuousSections
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.AbstractStatements
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ArchimedeanDerivatives
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.BlockTriangular
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConstantTermMeasure
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Goursat
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ActionOnConvolutions
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.InvariantBump
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConvolutionOperator
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ApproximateIdentity
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ReproducingKernel
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.KTypes
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.HeckePreservesTypes
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.HeightTwist
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.FlatSections
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.EntireIntegrals
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothSections
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.RestrictedDeterminant
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ConstituentsAutomorphic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.InducedModule
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.FiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.FiniteOrbitAverages
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.HeckeOnInduced
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.IrreducibleConstituents
section
namespace IsobaricSumTheory
theorem sections_finiteDimensional : KTypeSectionsFinite := kType_sections_finiteDimensional_of_basics bas_main lev_main big_main prods_main
theorem induced_module_sections_holds : WInd := induced_module_continuous_sections bas_main lev_main big_main smoothKFinite_statement_holds
theorem inducedModule_admissible : AutomorphicRepComparison.InducedModuleAdmissible := fun K _ _ r m π hm T hT =>
  let ⟨U, h1, h2⟩ := (sections_finiteDimensional K r m π hm T hT).1
  ⟨U, h1, fun f hf ht => h2 f (induced_module_sections_holds K r m π hm f hf) ht⟩
end IsobaricSumTheory
end
section
open NumberField MeasureTheory Complex Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.CuspidalIntegralClosure
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem logAbsDet_eq_zero_of_mem_G1 {g : G K n} (h : g ∈ G1 K (Fin n)) : IsobaricSumTheory.LogAbsDet g = 0 := by
  rw [IsobaricSumTheory.LogAbsDet, mem_normOneSubgroup.1 h, Real.log_one]
def WeakG1 (S : Set (G K n → ℂ)) (φ : G K n → ℂ) : Prop := ∀ (X : Type) [MeasurableSpace X] (l : Measure X)
  [IsFiniteMeasure l] (p : X → G K n) (η : X → ℂ), Measurable p → (∀ x, p x ∈ G1 K (Fin n)) → Integrable η l →
  (∀ ψ ∈ S, ∫ x, ψ (p x) * η x ∂l = 0) → ∫ x, φ (p x) * η x ∂l = 0
variable {S : Set (G K n → ℂ)} {φ : G K n → ℂ}
theorem WeakG1.eqPt (h : WeakG1 S φ) {a b : G K n} {c : ℂ} (ha : a ∈ G1 K (Fin n)) (hb : b ∈ G1 K (Fin n))
    (e : ∀ ψ ∈ S, ψ a = c * ψ b) : φ a = c * φ b := by
  have := h Bool Measure.count (fun x => if x then a else b) (fun x => if x then 1 else -c) (measurable_of_finite _)
    (fun x => by cases x <;> simp [ha, hb]) (Integrable.of_finite) fun ψ hψ => by simp [integral_count, e ψ hψ, mul_comm]
  simp [integral_count] at this
  linear_combination this
theorem WeakG1.quot (h : WeakG1 S φ) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ U : Subgroup H} {ν E}
    (q : SymplecticTransfer.IsQ Γ U ν E) {p : U → G K n} (hp : Measurable p) (hp1 : ∀ u, p u ∈ G1 K (Fin n))
    (e : ∀ ψ ∈ S, ∫ u in E, ψ (p u) ∂ν = 0) : ∫ u in E, φ (p u) ∂ν = 0 := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simp [q.2.2.1]⟩
  simpa using h _ (ν.restrict E) p 1 hp hp1 (integrable_const _) fun ψ a => by simpa using e ψ a
theorem WeakG1.memPi {B : ℝ} (h : WeakG1 S φ) (hc : Continuous φ) (hb : ∀ g ∈ G1 K (Fin n), ‖φ g‖ ≤ B)
    (π : Cusp K (Fin n)) (e : ∀ ψ ∈ S, ψ ∈ π.1) (s : ℂ) (hs : ∀ ψ ∈ π.1, IsobaricSumTheory.HasSplitCentralExponent s ψ) (hφ : IsobaricSumTheory.HasSplitCentralExponent s φ) :
    φ ∈ π.1 := by
  obtain ⟨-, μ, D, hμ, hD, H⟩ := π.2
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D hμ hD).1⟩
  have c : Continuous (res1 φ) := hc.comp continuous_subtype_val
  have l : MemLp (res1 φ) 2 (μ.restrict D) := MemLp.of_bound c.aestronglyMeasurable B (.of_forall fun g => hb _ g.2)
  obtain ⟨ψ, a, b⟩ := H.1.2.2 (res1 φ) ⟨c, by
      rintro γ ⟨γ', r⟩ g
      exact (h.eqPt (a := (γ * g).1) (b := g.1) (c := 1) (γ * g).2 g.2 fun ψ a => by
        rw [one_mul, Subgroup.coe_mul, ← π.rat (e ψ a) γ' g.1]
        exact congrArg (fun z => ψ (z * g.1)) r.symm).trans (one_mul _), l,
      fun U hU ν E q x => h.quot q (p := fun u => (u.1 * x).1) (by fun_prop : Continuous _).measurable
        (fun u => (u.1 * x).2) fun ψ a => (H.1.1 ⟨ψ, e ψ a, rfl⟩).2.2.2 U hU ν E q x⟩
    (RankinSelbergTheory.A1.perp (fun ψ a => (H.1.1 a).2.2.1) l fun η a b => h _ _ _ η continuous_subtype_val.measurable
      (fun g => g.2) (a.integrable one_le_two) fun ψ d => b _ ⟨ψ, e ψ d, rfl⟩)
  have key : ∀ f : G K n → ℂ, IsobaricSumTheory.HasSplitCentralExponent s f → ∀ g, f g = exp (s * (dK K * n * AutomorphicRepresentationsGL.tG g)) * f (pj g).1 :=
    fun f hf g => by
      conv_lhs => rw [← adelicScalar_mul_normOneProj g]
      exact hf (AutomorphicRepresentationsGL.tG g) _
  rwa [show φ = ψ from funext fun g => by
    rw [key φ hφ g, key ψ (hs ψ a) g, show ψ (pj g).1 = φ (pj g).1 from congrFun b _]]
theorem weakSpan_integral {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {Ψ : Z → G K n → ℂ} {b : Z → ℝ}
    (hm : Measurable (Function.uncurry Ψ)) (b1 : Integrable b ν) (b2 : ∀ z, ∀ g ∈ G1 K (Fin n), ‖Ψ z g‖ ≤ b z) :
    WeakG1 (range Ψ) fun g => ∫ z, Ψ z g ∂ν := fun X _ l _ p η hp hp1 hη h => by
  have : ∫ x, (∫ z, Ψ z (p x) ∂ν) * η x ∂l = ∫ z, ∫ x, Ψ z (p x) * η x ∂l ∂ν := by
    simp only [← integral_mul_const]
    refine (integral_integral_swap (f := fun z x => Ψ z (p x) * η x)
      ((b1.mul_prod hη.norm).mono' ?_ (.of_forall fun w => ?_))).symm
    · exact (hm.comp (measurable_id.prodMap hp)).aestronglyMeasurable.mul hη.1.comp_snd
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b2 _ _ (hp1 _)) (norm_nonneg _))
  rw [this]; simp [h _ (mem_range_self _)]
theorem main (π : Cusp K (Fin n)) (x : ℝ) (hx : IsobaricSumTheory.HasSplitExponentRealPart π x) {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [SFinite ν] (a : Z → ℂ) (Φ : Z → G K n → ℂ) (C : ℝ) (ma : Measurable a) (ia : Integrable a ν)
    (mΦ : Measurable (Function.uncurry Φ))
    (hΦ : ∀ z, a z ≠ 0 → Φ z ∈ π.1 ∧ ∀ g, ‖Φ z g‖ ≤ C * Real.exp (x * IsobaricSumTheory.LogAbsDet g))
    (hc : Continuous fun g => ∫ z, a z * Φ z g ∂ν) : (fun g => ∫ z, a z * Φ z g ∂ν) ∈ π.1 := by
  obtain ⟨-, s, -, hs⟩ := hx
  let Ψ : Z → G K n → ℂ := fun z g => a z * Φ z g
  have b2 : ∀ z, ∀ g ∈ G1 K (Fin n), ‖Ψ z g‖ ≤ ‖a z‖ * C := fun z g hg => by
    by_cases h0 : a z = 0
    · simp [Ψ, h0]
    · have := (hΦ z h0).2 g
      rw [logAbsDet_eq_zero_of_mem_G1 hg, mul_zero, Real.exp_zero, mul_one] at this
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have mem : ∀ z, Ψ z ∈ π.1 := fun z => by
    by_cases h0 : a z = 0
    · have : Ψ z = 0 := funext fun g => by simp [Ψ, h0]
      rw [this]; exact π.1.zero_mem
    · exact π.1.smul_mem (a z) (hΦ z h0).1
  have mΨ : Measurable (Function.uncurry Ψ) := (ma.comp measurable_fst).mul mΦ
  refine WeakG1.memPi (S := range Ψ) (B := (∫ z, ‖a z‖ ∂ν) * C) (weakSpan_integral mΨ (ia.norm.mul_const C) b2) hc
    (fun g hg => ?_) π (forall_mem_range.2 mem) s hs ?_
  · rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (ia.norm.mul_const C) (.of_forall fun z => b2 z g hg)
  · intro τ g
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h0 : a z = 0
    · simp [Ψ, h0]
    · show a z * Φ z (IsobaricSumTheory.aSc τ * g) = _ * (a z * Φ z g)
      rw [hs _ (hΦ z h0).1 τ g]; ring
end IsobaricSumTheory.CuspidalIntegralClosure
namespace IsobaricSumTheory
theorem cuspidalIntegralClosure_holds : CuspidalIntegralClosure := fun _ K _ _ n _ π x hx Z _ ν _ a Φ C ma ia mΦ hΦ hc =>
  CuspidalIntegralClosure.main π x hx ν a Φ C ma ia mΦ hΦ hc
end IsobaricSumTheory
end
end
section
noncomputable section
namespace IsobaricSumTheory
namespace InducedModuleAdmissibility

section Fin
variable {B M X : Type} [Ring B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M] [Module B M]
  [IsScalarTower ℂ B M] [AddCommGroup X] [Module B X]

theorem onto_on_sub [FiniteDimensional ℂ M] (c : B)
    (hinj : Function.Injective (Algebra.lsmul ℂ ℂ M c)) (W : Submodule B M) (m : M) (hm : m ∈ W) :
    ∃ w ∈ W, c • w = m := by
  let W' : Submodule ℂ M := W.restrictScalars ℂ
  let f : M →ₗ[ℂ] M := Algebra.lsmul ℂ ℂ M c
  have hst : ∀ w ∈ W', f w ∈ W' := fun w hw => W.smul_mem c hw
  let g : W' →ₗ[ℂ] W' := f.restrict hst
  have hg : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val huv
  have hs : Function.Surjective g := LinearMap.injective_iff_surjective.mp hg
  obtain ⟨w, hw⟩ := hs ⟨m, hm⟩
  exact ⟨w.1, w.2, congrArg Subtype.val hw⟩

theorem not_inj_of_fixed [FiniteDimensional ℂ M] (b : B) (Y : Submodule B M) (p : Y →ₗ[B] X)
    (hp : Function.Surjective p) (x : X) (hx : x ≠ 0) (hb : b • x = x) :
    ¬ Function.Injective (Algebra.lsmul ℂ ℂ M (1 - b)) := by
  intro hinj
  obtain ⟨y, rfl⟩ := hp x
  let W : Submodule B M := (LinearMap.ker p).map Y.subtype
  have hmem : (1 - b) • (y : M) ∈ W := by
    refine ⟨(1 - b) • y, ?_, rfl⟩
    change p ((1 - b) • y) = 0
    rw [map_smul, sub_smul, one_smul, hb, sub_self]
  obtain ⟨w, hw, hwe⟩ := onto_on_sub (1 - b) hinj W _ hmem
  have hwy : w = (y : M) := hinj hwe
  obtain ⟨k, hk, hke⟩ := hw
  have hky : k = y := Subtype.ext (hke.trans hwy)
  apply hx
  rw [← hky]
  exact hk

end Fin

section Ann
variable {B M M' X : Type} [Ring B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M] [Module B M]
  [IsScalarTower ℂ B M] [AddCommGroup M'] [Module ℂ M'] [Module B M'] [IsScalarTower ℂ B M']
  [AddCommGroup X] [Module B X]

def annihilatorLeftIdeal (B M' : Type) [Ring B] [AddCommGroup M'] [Module B M'] : Submodule B B where
  carrier := {b | ∀ m : M', b • m = 0}
  add_mem' := fun {a c} ha hc m => by rw [add_smul, ha m, hc m, add_zero]
  zero_mem' := fun m => zero_smul B m
  smul_mem' := fun c a ha m => by rw [smul_eq_mul, mul_smul, ha m, smul_zero]

theorem onto_of_ne [IsSimpleModule B X] (J : Submodule B B) (x : X) (b : B) (hb : b ∈ J)
    (hbx : b • x ≠ 0) (z : X) : ∃ c ∈ J, c • x = z := by
  have htop : J.map (LinearMap.toSpanSingleton B X x) = ⊤ := by
    rcases eq_bot_or_eq_top (J.map (LinearMap.toSpanSingleton B X x)) with h | h
    · exfalso
      apply hbx
      have : b • x ∈ J.map (LinearMap.toSpanSingleton B X x) := ⟨b, hb, rfl⟩
      rw [h] at this
      simpa using this
    · exact h
  have hz : z ∈ J.map (LinearMap.toSpanSingleton B X x) := by rw [htop]; trivial
  obtain ⟨c, hc, hce⟩ := hz
  exact ⟨c, hc, hce⟩

theorem ann_kills [FiniteDimensional ℂ M] [FiniteDimensional ℂ M'] [IsSimpleModule B X]
    (hdet : ∀ b : B, LinearMap.det (Algebra.lsmul ℂ ℂ M b) = LinearMap.det (Algebra.lsmul ℂ ℂ M' b))
    (Y : Submodule B M) (p : Y →ₗ[B] X) (hp : Function.Surjective p)
    (b₀ : B) (hb₀ : ∀ m : M', b₀ • m = 0) (x : X) : b₀ • x = 0 := by
  by_contra hne
  have hx : x ≠ 0 := by
    rintro rfl
    exact hne (smul_zero b₀)
  obtain ⟨b, hbJ, hbx⟩ := onto_of_ne (annihilatorLeftIdeal B M') x b₀ hb₀ hne x
  have hone : Algebra.lsmul ℂ ℂ M' (1 - b) = (1 : Module.End ℂ M') := by
    ext m
    change (1 - b) • m = m
    rw [sub_smul, one_smul, hbJ m, sub_zero]
  have hd : LinearMap.det (Algebra.lsmul ℂ ℂ M (1 - b)) = 1 := by
    rw [hdet, hone, map_one]
  apply not_inj_of_fixed b Y p hp x hx hbx
  have hu : IsUnit (Algebra.lsmul ℂ ℂ M (1 - b) : Module.End ℂ M) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  exact ((Module.End.isUnit_iff _).mp hu).1

theorem sub_of_ideal [IsSimpleModule B X] (J : Submodule B B) (e : M') (x : X) (b : B) (hb : b ∈ J)
    (hbx : b • x ≠ 0) (hk : ∀ c ∈ J, c • e = 0 → c • x = 0) :
    ∃ (Y : Submodule B M') (p : Y →ₗ[B] X), Function.Surjective p := by
  let f : J →ₗ[B] M' := (LinearMap.toSpanSingleton B M' e) ∘ₗ J.subtype
  let g : J →ₗ[B] X := (LinearMap.toSpanSingleton B X x) ∘ₗ J.subtype
  have hfg : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro c hc
    rw [LinearMap.ker_rangeRestrict] at hc
    exact hk c.1 c.2 hc
  let q := (LinearMap.ker f.rangeRestrict).liftQ g hfg
  let E := f.rangeRestrict.quotKerEquivOfSurjective f.surjective_rangeRestrict
  refine ⟨LinearMap.range f, q ∘ₗ E.symm.toLinearMap, ?_⟩
  intro z
  obtain ⟨c, hc, hce⟩ := onto_of_ne J x b hb hbx z
  refine ⟨E (Submodule.Quotient.mk ⟨c, hc⟩), ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hce

theorem sub_of_list [IsSimpleModule B X] (x : X) (l : List M') :
    ∀ (J : Submodule B B) (b : B), b ∈ J → b • x ≠ 0 →
      (∀ c ∈ J, (∀ e ∈ l, c • e = 0) → c • x = 0) →
      ∃ (Y : Submodule B M') (p : Y →ₗ[B] X), Function.Surjective p := by
  induction l with
  | nil =>
    intro J b hb hbx h
    exact absurd (h b hb (by simp)) hbx
  | cons e l ih =>
    intro J b hb hbx h
    by_cases hex : ∃ c ∈ J, c • e = 0 ∧ c • x ≠ 0
    · obtain ⟨c, hc, hce, hcx⟩ := hex
      refine ih (J ⊓ LinearMap.ker (LinearMap.toSpanSingleton B M' e)) c ⟨hc, hce⟩ hcx ?_
      intro a ha hal
      refine h a ha.1 ?_
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha.2
      · exact hal u hu
    · refine sub_of_ideal J e x b hb hbx ?_
      intro c hc hce
      by_contra hcx
      exact hex ⟨c, hc, hce, hcx⟩

end Ann
end InducedModuleAdmissibility

theorem brauerNesbitt_holds : BrauerNesbitt₂ := by
  intro B M M' X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdet hsub
  obtain ⟨Y, p, hp⟩ := hsub
  have hnt : Nontrivial X := IsSimpleModule.nontrivial B X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℂ M').FG)
  refine InducedModuleAdmissibility.sub_of_list x S.toList ⊤ 1 trivial (by rwa [one_smul]) ?_
  intro c _ hc
  refine InducedModuleAdmissibility.ann_kills hdet Y p hp c ?_ x
  intro m
  have hker : (⊤ : Submodule ℂ M') ≤ LinearMap.ker (Algebra.lsmul ℂ ℂ M' c) := by
    rw [← hS, Submodule.span_le]
    intro e he
    exact hc e (Finset.mem_toList.mpr he)
  exact hker (Submodule.mem_top (x := m))

end IsobaricSumTheory
end
end
section
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.CapC0
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa Fin')
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj capelli elementaryLieDerivative)
open SymplecticTransfer (rt)
open IsobaricSumTheory.CapC1 IsobaricSumTheory.CapC2
variable {n : ℕ}
theorem fold_val {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (S : Submodule ℂ (H → ℂ))
    (E : Fin n → Fin n → Module.End ℂ S) (hE : ∀ a b f, (E a b f).1 = elementaryLieDerivative j a b f.1)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (l : List (Fin n)) (f : S) :
    ((l.map fun b => E (σ b) b + if σ b = b then algebraMap ℂ (Module.End ℂ S) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod f).1 =
      l.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) f.1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih]
    have aux (h : S) : ((E (σ b) b + if σ b = b then algebraMap ℂ (Module.End ℂ S) (u + ((n : ℂ) - 1) / 2 - b.val) else 0) h).1 =
        fun x => elementaryLieDerivative j (σ b) b h.1 x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * h.1 x else 0 := by
      funext x
      split_ifs
      · show (E (σ b) b h).1 x + (u + ((n : ℂ) - 1) / 2 - b.val) * h.1 x = _
        rw [hE]
      · show (E (σ b) b h).1 x + 0 = _
        rw [hE]
    exact aux _
theorem val_columnDet_eq_capelli {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (S : Submodule ℂ (H → ℂ))
    (E : Fin n → Fin n → Module.End ℂ S) (hE : ∀ a b f, (E a b f).1 = elementaryLieDerivative j a b f.1) (u : ℂ) (f : S) :
    (RamanujanSelberg.capelliColumnDet E u f).1 = capelli j u f.1 := by
  have key (z : ℤ) (P : Module.End ℂ S) (g) : ((z • P) f).1 g = (z : ℂ) * (P f).1 g := by
    rw [← Int.cast_smul_eq_zsmul ℂ z P]; rfl
  funext g
  simp only [RamanujanSelberg.capelliColumnDet, capelli]
  rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key, fold_val j S E hE]
theorem columnDet_mem_subalgebra {A : Type} [Ring A] [Algebra ℂ A] (B : Subalgebra ℂ A) (E : Fin n → Fin n → A) (hE : ∀ a b, E a b ∈ B)
    (u : ℂ) : RamanujanSelberg.capelliColumnDet E u ∈ B := by
  refine B.sum_mem fun σ _ => zsmul_mem (B.list_prod_mem fun x hx => ?_) _
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  refine B.add_mem (hE _ _) ?_
  split_ifs
  · exact B.algebraMap_mem _
  · exact B.zero_mem
theorem comb_mem {A : Type} [Ring A] [Algebra ℂ A] (B : Subalgebra ℂ A) {x y : A} (hx : x ∈ B) (hy : y ∈ B) (c d : ℂ) :
    c • (x - d • y) ∈ B := B.smul_mem (sub_mem hx (B.smul_mem hy d)) c
variable {K : Type} [Field K] [NumberField K]
theorem core {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (hS : ∀ φ : SmoothKFiniteSpan K n, RankinSelbergTheory.Sm φ.1)
    (hA : ∀ D ∈ Acts K n, ∃ d : Module.End ℂ (SmoothKFiniteSpan K n), ∀ φ, (d φ).1 = D φ.1)
    (h1 : ∀ X, lieDerivativeAlong j X ∈ Acts K n) (h2 : ∀ φ : Fa K n, RankinSelbergTheory.Sm φ → ∀ g, SmoothG fun x => φ (g * j x))
    (h3 : ∀ x : GK K n, ∃ h x', x = j h * x' ∧ ∀ y, j y * x' = x' * j y)
    (h4 : ∀ D ∈ Acts K n, (∃ x, D = rt x) ∨ (∃ X, D = lieDerivativeAlong j X) ∨
      ∀ X φ, RankinSelbergTheory.Sm φ → D (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (D φ)) (u : ℂ) :
    ∃ z ∈ SmoothKFiniteActionAlgebra K n, (∀ φ, (z φ).1 = capelli j u φ.1) ∧ ∀ b ∈ SmoothKFiniteActionAlgebra K n, z * b = b * z := by
  choose L hL using fun X => hA _ (h1 X)
  have mL : ∀ X, L X ∈ SmoothKFiniteActionAlgebra K n := fun X => Algebra.subset_adjoin ⟨_, h1 X, hL X⟩
  let E : Fin n → Fin n → Module.End ℂ (SmoothKFiniteSpan K n) := fun a b =>
    (Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (L (single a b 1) - I • L (single a b RCLike.I))
  have hE : ∀ a b f, (E a b f).1 = elementaryLieDerivative j a b f.1 := fun a b f => by
    funext g
    show (Module.finrank ℝ 𝕜 : ℂ)⁻¹ * ((L (single a b 1) f).1 g - I * (L (single a b RCLike.I) f).1 g) = _
    rw [hL, hL, elementaryLieDerivative, div_eq_inv_mul]
    rfl
  have hz := val_columnDet_eq_capelli j _ E hE u
  refine ⟨RamanujanSelberg.capelliColumnDet E u, columnDet_mem_subalgebra _ E (fun a b => comb_mem (A := Module.End ℂ (SmoothKFiniteSpan K n)) _ (mL _) (mL _) _ _) u,
    hz, fun b hb => ?_⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb ?_).eq
  rintro d ⟨D, hD, hd⟩
  refine LinearMap.ext fun φ => ?_
  simp only [Module.End.mul_apply]
  rcases h4 D hD with ⟨x, rfl⟩ | ⟨X, rfl⟩ | h
  · obtain ⟨h, x', rfl, c⟩ := h3 x
    refine Subtype.ext ?_
    rw [hz, hd, hd, hz, SymplecticTransfer.rightTranslate_mul₂, SymplecticTransfer.rightTranslate_mul₂, cap_near j h u _ (h2 _ (RankinSelbergTheory.A1.smoothFunction_rightTranslate (hS φ) _)), cap_far j x' c]
  · refine Subtype.ext ?_
    rw [hz, hd, hd, hz, capelli_lieDeriv_comm j X u _ (h2 _ (hS φ))]
  · have c : ∀ X f, d (L X f) = L X (d f) := fun X f => Subtype.ext (by rw [hd, hL, hL, hd, h X _ (hS f)])
    refine (columnDet_intertwine d E E (fun a b v => ?_) u φ).symm
    simp only [E, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, c]
end IsobaricSumTheory.CapC0
open IsobaricSumTheory.CapC0 IsobaricSumTheory.CapC2 AutomorphicRepresentationsGL in
theorem IsobaricSumTheory.capelliInActionAlgebra_holds : IsobaricSumTheory.CapelliInActionAlgebra := by
  intro hS K _ _ n
  obtain ⟨a, -, b, -⟩ := hS K n
  have s : ∀ φ : IsobaricSumTheory.SmoothKFiniteSpan K n, RankinSelbergTheory.Sm φ.1 := fun φ => ((a φ.1).1 φ.2).sm
  refine ⟨fun w => ?_, fun w => ⟨?_, ?_⟩⟩
  · refine core (jR w) s b (fun X => .inr (.inr (.inl ⟨w, X, rfl⟩))) (fun φ h => smoothG_real_place h w) (exists_realPlace_mul_commuting w) ?_
    rintro D (⟨k, -, rfl⟩ | ⟨h, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · by_cases e : v = w
      · exact .inr (.inl ⟨X, e ▸ rfl⟩)
      · exact .inr (.inr fun Y φ h => lieD_comm_real_real e X Y h)
    · exact .inr (.inr fun Y φ h => (commRC w v Y X h).symm)
    · exact .inr (.inr fun Y φ h => by rw [lieDeriv_comp_complexConj]; exact (commRC w v Y _ h).symm)
  · refine core (jC w) s b (fun X => .inr (.inr (.inr (.inl ⟨w, X, rfl⟩)))) (fun φ h => smoothG_complex_place h w) (exists_complexPlace_mul_commuting w) ?_
    rintro D (⟨k, -, rfl⟩ | ⟨h, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inr fun Y φ h => commRC v w X Y h)
    · by_cases e : v = w
      · exact .inr (.inl ⟨X, e ▸ rfl⟩)
      · exact .inr (.inr fun Y φ h => commCC e X Y h)
    · rw [lieDeriv_comp_complexConj]
      by_cases e : v = w
      · subst e; exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr fun Y φ h => commCC e _ Y h)
  · refine core ((jC w).comp (RamanujanSelberg.cj n)) s b (fun X => .inr (.inr (.inr (.inr ⟨w, X, rfl⟩)))) (fun φ h => smoothG_complex_place_conj h w) (exists_conjComplexPlace_mul_commuting w) ?_
    rintro D (⟨k, -, rfl⟩ | ⟨h, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩ | ⟨v, X, rfl⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inr fun Y φ h => by rw [lieDeriv_comp_complexConj]; exact commRC v w X _ h)
    · by_cases e : v = w
      · subst e; exact .inr (.inl ⟨_, lie_cj' v X⟩)
      · exact .inr (.inr fun Y φ h => by rw [lieDeriv_comp_complexConj]; exact commCC e X _ h)
    · by_cases e : v = w
      · exact .inr (.inl ⟨X, e ▸ rfl⟩)
      · exact .inr (.inr fun Y φ h => by rw [lieDeriv_comp_complexConj, lieDeriv_comp_complexConj]; exact commCC e _ _ h)
end
end
section
open NumberField MeasureTheory Matrix Filter Topology Set
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF ArchimedeanMatrixAlgebra₂ rI uI lc Sm RightDerivativesBounded₂ Fix)
open RankinSelbergTheory.A1
open RankinSelbergTheory.S1 (eX dX smooth_lieDerivative fix_dX lc_mul lc_fix)
namespace CompactConvolutionLie
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {η φ ψ : Fa K n}
theorem lc_tend (g : G K n) : Tendsto (fun M : ArchimedeanMatrixAlgebra₂ K n => g * (uI M, 1)) (𝓝 1) (𝓝 g) := by
  have o : IsOpenEmbedding (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := ⟨isEmbedding_rI, isOpen_range_rI⟩
  rw [← map_one rI, ← o.map_nhds_eq, tendsto_map'_iff]
  have c : Continuous fun h : ArchimedeanGL₃ K n => g * (h, 1) := by fun_prop
  have := c.tendsto 1
  rw [Prod.mk_one_one, mul_one] at this
  exact this.congr fun h => by simp only [Function.comp, unit_of_matrixRealisation]
theorem lc_congr {g : G K n} (h : φ =ᶠ[𝓝 g] ψ) : lc φ g =ᶠ[𝓝 1] lc ψ g := (lc_tend g).eventually h
theorem lc_zero {g : G K n} (h : g ∉ tsupport η) : lc η g =ᶠ[𝓝 1] fun _ => 0 :=
  lc_congr (ψ := 0) (notMem_tsupport_iff_eventuallyEq.1 h)
theorem iteratedFDeriv_localChart_locally_bounded (hs : Sm η) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U η) (i : ℕ) (g0 : G K n) :
    ∃ B, ∀ᶠ g in 𝓝 g0, ‖iteratedFDeriv ℝ i (lc η g) 1‖ ≤ B := by
  let Ψ : ArchimedeanGL₃ K n → ℝ := fun h => ‖iteratedFDeriv ℝ i (lc η g0) (rI h)‖ * ‖rI h‖ ^ i
  have cΨ : Continuous Ψ := (continuous_iff_continuousAt.2 fun h =>
    (contDiffAt_iteratedFDeriv_smooth (Sm.at hs g0 h) i).continuousAt.comp isEmbedding_rI.continuous.continuousAt).norm.mul (isEmbedding_rI.continuous.norm.pow i)
  have cp : Continuous fun g : G K n => (g0⁻¹ * g) := continuous_const.mul continuous_id
  have o : IsOpen {g : G K n | (g0⁻¹ * g).2 ∈ U} := hU.preimage (continuous_snd.comp cp)
  have c2 : ContinuousAt (fun g : G K n => Ψ (g0⁻¹ * g).1) g0 := (cΨ.comp (continuous_fst.comp cp)).continuousAt
  refine ⟨Ψ (g0⁻¹ * g0).1 + 1, ?_⟩
  filter_upwards [o.mem_nhds (show (g0⁻¹ * g0).2 ∈ U by simp [U.one_mem]), c2.eventually_lt_const (lt_add_one _)]
    with g hg hl
  refine le_trans ?_ hl.le
  have e : g = g0 * ((g0⁻¹ * g).1, 1) * (1, (g0⁻¹ * g).2) := by ext <;> simp
  generalize (g0⁻¹ * g).1 = h at e
  have e1 : lc η g =ᶠ[𝓝 1] fun N => lc η g0 (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) N + 0) := by
    rw [e, lc_fix hf hg]
    exact mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun N hN => by simpa using lc_mul η g0 h hN
  have e2 : ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) 1 + 0 = rI h := by simp
  rw [(e1.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (by rw [e2]; exact ⟨h, rfl⟩) i).trans ?_
  rw [e2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_apply_le ..) i)
    (norm_nonneg _)
theorem iteratedFDeriv_localChart_bounded (h : Kern η) (i : ℕ) : ∃ B, ∀ g, ‖iteratedFDeriv ℝ i (lc η g) 1‖ ≤ B := by
  obtain ⟨U, hU, hf⟩ := h.lev
  have : ∃ B, ∀ g ∈ tsupport η, ‖iteratedFDeriv ℝ i (lc η g) 1‖ ≤ B :=
    IsCompact.induction_on (p := fun s => ∃ B, ∀ g ∈ s, ‖iteratedFDeriv ℝ i (lc η g) 1‖ ≤ B) h.cs ⟨0, by simp⟩
      (fun s t st ⟨B, hB⟩ => ⟨B, fun g hg => hB g (st hg)⟩)
      (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun g hg => hg.elim (fun a => (hB g a).trans (le_max_left ..))
        fun a => (hB' g a).trans (le_max_right ..)⟩)
      fun g _ => let ⟨B, hB⟩ := iteratedFDeriv_localChart_locally_bounded h.sm hU hf i g; ⟨_, mem_nhdsWithin_of_mem_nhds hB, B, fun _ a => a⟩
  obtain ⟨B, hB⟩ := this
  refine ⟨max B 0, fun g => ?_⟩
  by_cases hg : g ∈ tsupport η
  · exact (hB g hg).trans (le_max_left ..)
  · rw [((lc_zero hg).iteratedFDeriv ℝ i).eq_of_nhds]; simp
theorem exists_seminorm_bound_of_kernel (h : Kern η) (k : ℕ) : ∃ B, RightDerivativesBounded₂ k B η := by
  choose B hB using iteratedFDeriv_localChart_bounded h
  exact ⟨∑ i ∈ Finset.range (k + 1), B i, fun i hi g => (hB i g).trans
    (Finset.single_le_sum (fun j _ => (norm_nonneg _).trans (hB j g)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))⟩
theorem lieDeriv_eq_zero_of_notMem_tsupport (Y : ArchimedeanMatrixAlgebra₂ K n) {g : G K n} (h : g ∉ tsupport η) : dX Y η g = 0 := by
  rw [dX, (lc_zero h).fderiv_eq]; simp
theorem kernel_lieDeriv (h : Kern η) (Y : ArchimedeanMatrixAlgebra₂ K n) : Kern (dX Y η) :=
  ⟨smooth_lieDerivative h.sm Y, let ⟨U, a, b⟩ := h.lev; ⟨U, a, fix_dX b Y⟩, HasCompactSupport.intro' h.cs (isClosed_tsupport η) fun g hg => lieDeriv_eq_zero_of_notMem_tsupport Y hg⟩
theorem muHaar : (muG K n).IsHaarMeasure := by unfold muG; infer_instance
theorem meas_k (hc : Continuous η) (g : G K n) : AEStronglyMeasurable (fun y : G K n => η (y⁻¹ * g)) (muG K n) :=
  (hc.comp (by fun_prop)).aestronglyMeasurable
theorem int_case (h : Kern η) (hc : Continuous η) (hψ : Integrable ψ (muG K n)) :
    Sm (cvK η ψ) ∧ ∀ Y g, dX Y (cvK η ψ) g = cvK (dX Y η) ψ g := by
  have H := iteratedFDeriv_integral_family (ν := muG K n) (Φ := fun y g => η (y⁻¹ * g) * ψ y) (fun g => (meas_k hc g).mul hψ.1)
    (fun y => smoothFunction_leftTranslate_mul h.sm _ _) fun k => let ⟨B, hB⟩ := exists_seminorm_bound_of_kernel h k
      ⟨fun y => ‖ψ y‖ * B, hψ.norm.mul_const B, fun y => sem_mul_left_mul_const h.sm hB _ _⟩
  refine ⟨H.1, fun Y g => ?_⟩
  obtain ⟨a, b⟩ := H.2 1 g
  have c := congrArg (fun L => L fun _ => Y) b
  simp only [iteratedFDeriv_one_apply] at c
  refine c.trans ?_
  rw [ContinuousMultilinearMap.integral_apply a]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [iteratedFDeriv_one_apply, lc_lt]
  rw [fderiv_const_smul ((at_of isOpen_range_rI (h.sm _) one_mem_range_matrixRealisation).differentiableAt (by simp))]
  exact mul_comm _ _
theorem int_ind (hφ : IsBorelLocallyBounded φ) {C : Set (G K n)} (hC : IsCompact C) : Integrable (C.indicator φ) (muG K n) := by
  obtain ⟨b, hb⟩ := hφ.2 C hC
  have := muHaar (K := K) (n := n)
  rw [integrable_indicator_iff hC.measurableSet]
  exact Measure.integrableOn_of_bounded hC.measure_lt_top.ne hφ.1.aestronglyMeasurable
    ((ae_restrict_mem hC.measurableSet).mono hb)
theorem ind_eq {T N : Set (G K n)} (hT : ∀ g ∉ T, η g = 0) {g : G K n} (hg : g ∈ N) (y : G K n) :
    η (y⁻¹ * g) * φ y = η (y⁻¹ * g) * (N * T⁻¹).indicator φ y := by
  by_cases e : y⁻¹ * g ∈ T
  · rw [indicator_of_mem]
    exact ⟨g, hg, (y⁻¹ * g)⁻¹, by simpa only [Set.mem_inv, inv_inv] using e, by simp⟩
  · rw [hT _ e, zero_mul, zero_mul]
theorem convolution_eq_convolution_indicator {T N : Set (G K n)} (hT : ∀ g ∉ T, η g = 0) {g : G K n} (hg : g ∈ N) :
    cvK η φ g = cvK η ((N * T⁻¹).indicator φ) g := integral_congr_ae (.of_forall fun y => ind_eq hT hg y)
theorem ts0 (η : Fa K n) : ∀ g ∉ tsupport η, η g = 0 := fun g hg => image_eq_zero_of_notMem_tsupport hg
theorem int_k (h : Kern η) (hc : Continuous η) (hφ : IsBorelLocallyBounded φ) (g : G K n) :
    Integrable (fun y => η (y⁻¹ * g) * φ y) (muG K n) := by
  obtain ⟨B, hB⟩ := exists_seminorm_bound_of_kernel h 0
  exact ((int_ind hφ ((isCompact_singleton (x := g)).mul h.cs.isCompact.inv)).bdd_mul (meas_k hc g)
    (.of_forall fun y => RightDerivativesBounded.norm hB _)).congr (.of_forall fun y => (ind_eq (ts0 η) (mem_singleton g) y).symm)
theorem loc_case (h : Kern η) (hc : Continuous η) (hφ : IsBorelLocallyBounded φ) :
    Sm (cvK η φ) ∧ ∀ Y g, dX Y (cvK η φ) g = cvK (dX Y η) φ g := by
  have key : ∀ g : G K n, ∃ ψ, Integrable ψ (muG K n) ∧ lc (cvK η φ) g =ᶠ[𝓝 1] lc (cvK η ψ) g ∧
      ∀ Y, cvK (dX Y η) φ g = cvK (dX Y η) ψ g := fun g => by
    obtain ⟨N, hN, gN⟩ := exists_compact_mem_nhds g
    exact ⟨_, int_ind hφ (hN.mul h.cs.isCompact.inv), lc_congr (mem_of_superset gN fun x hx => convolution_eq_convolution_indicator (ts0 η) hx),
      fun Y => convolution_eq_convolution_indicator (fun x hx => lieDeriv_eq_zero_of_notMem_tsupport Y hx) (mem_of_mem_nhds gN)⟩
  refine ⟨smoothFunction_of_contDiffAt_one fun g => ?_, fun Y g => ?_⟩
  · obtain ⟨ψ, a, b, c⟩ := key g
    exact (at_of isOpen_range_rI ((int_case h hc a).1 g) one_mem_range_matrixRealisation).congr_of_eventuallyEq b
  · obtain ⟨ψ, a, b, c⟩ := key g
    rw [c, ← (int_case h hc a).2, dX, dX, b.fderiv_eq]
theorem fixed_convolution {U : Subgroup (GF K n)} (hf : Fix U η) : Fix U (cvK η φ) := fun u hu g => by
  simp only [cvK, ← mul_assoc, hf u hu]
theorem rightTranslate_convolution (x : G K n) : rt x (cvK η φ) = cvK (rt x η) φ := funext fun g => by
  simp only [cvK, SymplecticTransfer.rt, mul_assoc]
theorem kernel_rightTranslate (h : Kern η) (x : G K n) : Kern (rt x η) := by
  obtain ⟨U, hU, hf⟩ := h.lev
  refine ⟨smoothFunction_rightTranslate h.sm x, ⟨U.comap (MulAut.conj x.2⁻¹).toMonoidHom, hU.preimage (show Continuous fun u : GF K n => x.2⁻¹ * u * x.2⁻¹⁻¹ by fun_prop),
    fun u hu g => ?_⟩, h.cs.comp_homeomorph (Homeomorph.mulRight x)⟩
  have := hf _ hu (g * x)
  simp only [SymplecticTransfer.rt]
  rw [← this]; congr 1; ext <;> simp [mul_assoc]
theorem kern_add {η' : Fa K n} (h : Kern η) (h' : Kern η') : Kern (η + η') := by
  obtain ⟨U, hU, hf⟩ := h.lev
  obtain ⟨U', hU', hf'⟩ := h'.lev
  exact ⟨fun g => (h.sm g).add (h'.sm g), ⟨U ⊓ U', hU.inter hU', fun u hu g => by
    simp only [Pi.add_apply, hf u hu.1, hf' u hu.2]⟩, h.cs.add h'.cs⟩
theorem kern_smul (c : ℂ) (h : Kern η) : Kern (c • η) := by
  obtain ⟨U, hU, hf⟩ := h.lev
  exact ⟨smoothFunction_const_mul h.sm c, ⟨U, hU, fun u hu g => by simp only [Pi.smul_apply, hf u hu]⟩,
    HasCompactSupport.intro' h.cs (isClosed_tsupport η) fun g hg => by rw [Pi.smul_apply, ts0 η g hg, smul_zero]⟩
theorem lie_case {𝕜 : Type} [RCLike 𝕜] {j : RamanujanSelberg.GLFin n 𝕜 →* G K n} {X : RamanujanSelberg.SquareMatrix₇ n 𝕜}
    (e : ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : G K n)) (h : Kern η) (hc : Continuous η) :
    Kern (lieDerivativeAlong j X η) ∧ ∀ φ, IsBorelLocallyBounded φ → lieDerivativeAlong j X (cvK η φ) = cvK (lieDerivativeAlong j X η) φ := by
  obtain ⟨Y, hY⟩ := e
  rw [show lieDerivativeAlong j X η = dX Y η from funext (AutomorphicRepComparison.DeterminantTwist₂.lie_of hY h.sm)]
  exact ⟨kernel_lieDeriv h Y, fun φ hφ => funext fun g =>
    (AutomorphicRepComparison.DeterminantTwist₂.lie_of hY (loc_case h hc hφ).1 g).trans ((loc_case h hc hφ).2 Y g)⟩
end CompactConvolutionLie
open CompactConvolutionLie in
theorem compact_convolution_properties : CvK := by
  intro _ hS K _ _ n
  have ct : ∀ η : Fa K n, Kern η → Continuous η := fun η h => ((hS K n).2.1 η h.sm h.lev).1
  refine ⟨fun η η' c h h' => ⟨kern_add h h', kern_smul c h, fun φ hφ => ⟨funext fun g => ?_, funext fun g => ?_⟩⟩,
    fun η h => ⟨fun D hD => ?_, fun φ hφ => ⟨(loc_case h (ct η h) hφ).1, let ⟨U, a, b⟩ := h.lev; ⟨U, a, fixed_convolution b⟩⟩⟩⟩
  · simp only [cvK, Pi.add_apply, add_mul]
    exact integral_add (int_k h (ct η h) hφ g) (int_k h' (ct η' h') hφ g)
  · simp only [cvK, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _
  · have fl := AutomorphicRepComparison.DeterminantTwist₂.flow (K := K) (n := n)
    rcases hD with ⟨k, -, rfl⟩ | ⟨k, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩
    · exact ⟨kernel_rightTranslate h _, fun φ _ => rightTranslate_convolution _⟩
    · exact ⟨kernel_rightTranslate h _, fun φ _ => rightTranslate_convolution _⟩
    · exact lie_case (fl.1 w X) h (ct η h)
    · exact lie_case ((fl.2 w).1 X) h (ct η h)
    · exact lie_case ((fl.2 w).2 X) h (ct η h)
end IsobaricSumTheory
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Ext
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open IsobaricSumTheory.Hex
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem val_eq (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i)
    (B : (∀ i, G K (m i)) → StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)
    (hE : ∀ (κ : StandardMaximalCompactAdelic K (∑ i, m i)) l y k, HasAdelicLeviComponent κ.1 l → B (y * l) k = B y (κ * k))
    (p p' : G K (∑ i, m i)) (y y' : ∀ i, G K (m i)) (k k' : StandardMaximalCompactAdelic K (∑ i, m i))
    (h : HasAdelicLeviComponent p y) (h' : HasAdelicLeviComponent p' y') (e : p * k.1 = p' * k'.1) : B y k = B y' k' := by
  obtain ⟨-, -, -, -, l5, l6, -⟩ := hL hB K r m hm
  have hq : HasAdelicLeviComponent (p'⁻¹ * p) (y'⁻¹ * y) := l5 _ _ _ _ (l6 _ _ h').1 h
  have hk : p'⁻¹ * p = k'.1 * k.1⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
  have hmem : p'⁻¹ * p ∈ StandardMaximalCompactAdelic K (∑ i, m i) := by
    rw [hk]
    exact mul_mem k'.2 (inv_mem k.2)
  have h1 := hE ⟨_, hmem⟩ (y'⁻¹ * y) y' k hq
  have h2 : (⟨_, hmem⟩ : StandardMaximalCompactAdelic K (∑ i, m i)) * k = k' := by
    apply Subtype.ext
    show p'⁻¹ * p * k.1 = k'.1
    rw [hk, inv_mul_cancel_right]
  rw [h2, mul_inv_cancel_left] at h1
  exact h1
end IsobaricSumTheory.Ext
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open IsobaricSumTheory.Hex IsobaricSumTheory.Ext
theorem ext_main : IsobaricSumTheory.Ext := by
  intro hB hL K _ _ r m hm B hBc hE
  obtain ⟨-, -, -, -, -, -, -, -, l9, -⟩ := hL hB K r m hm
  choose p y k hk hl e using l9
  have hKc : IsCompact (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, bc, -⟩ := hB K (∑ i, m i)
    exact bc
  refine ⟨fun g => B (y g) ⟨k g, hk g⟩, ?_, ?_⟩
  · let μ : BlockTriangularAdelic K m × (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) → G K (∑ i, m i) := fun x => x.1.1 * x.2.1
    have hμc : Continuous μ := by fun_prop
    have hμs : Function.Surjective μ := fun g =>
      ⟨(⟨p g, mem_blockTriangularAdelic hB hL hm _ _ (hl g)⟩, ⟨k g, hk g⟩), (e g).symm⟩
    have hq := (closed_mul closed_blockTriangularAdelic hKc).isQuotientMap hμc hμs
    refine hq.continuous_iff.2 ?_
    have h1 : ((fun g => B (y g) ⟨k g, hk g⟩) ∘ μ) = fun x : BlockTriangularAdelic K m × (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) =>
        Function.uncurry B (yOf x.1, ⟨x.2.1, x.2.2⟩) :=
      funext fun x => val_eq hB hL hm B hE _ _ _ _ _ _ (hl _) (yOf_spec x.1) (e _).symm
    rw [h1]
    refine hBc.comp (Continuous.prodMk (continuous_pi fun i => (yOf_cont hB hL hm i).comp continuous_fst) ?_)
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _
  · intro q z c hz
    exact val_eq hB hL hm B hE _ _ _ _ _ _ (hl _) hz (e _).symm
end IsobaricSumTheory
end
end
section
namespace IsobaricSumTheory
theorem height_twist_sections_holds : InducedSectionStability := height_twist_preserves_sections bas_main operator_algebra_properties lev_main cuspidalIntegralClosure_holds
theorem flatSectionsExistence_holds : FlatSectionsExistence := induced_family_sections bas_main lev_main big_main sections_finiteDimensional height_twist_sections_holds
theorem flatSectionsContinuity_holds : FlatSectionsContinuity := flatSectionsContinuity_holds₂ bas_main operator_algebra_properties lev_main big_main sections_finiteDimensional height_twist_sections_holds
theorem flatSectionsOperators_holds : FlatSectionsOperators := smooth_sections_holds bas_main operator_algebra_properties smoothKFinite_statement_holds flatSectionsContinuity_holds bump_main convolution_isOperator appr_main heckePreservesKTypes_holds exists_kType_space
theorem pack_all : Pack := pack_main bas_main operator_algebra_properties lev_main blockTriangular_main_statement core_all smoothKFinite_statement_holds compact_convolution_properties
  (words_main operator_algebra_properties smoothKFinite_statement_holds compact_convolution_properties) convolution_isOperator proj_main exists_kType_space flatSectionsExistence_holds flatSectionsContinuity_holds flatSectionsOperators_holds
theorem inducedConstituentsAutomorphic_holds : InducedConstituentsAutomorphic := inducedConstituentsOfInputs_holds bas_main smoothKFinite_statement_holds exists_kType_space capelliInActionAlgebra_holds (conditionalGoursat_holds brauerNesbitt_holds) induced_module_sections_holds pack_all
theorem inducedModule_holds : IndS := inducedModuleOfInputs_holds bas_main operator_algebra_properties lev_main blockTriangular_main_statement big_main smoothKFinite_statement_holds compact_convolution_properties convolution_isOperator exists_kType_space
  sections_finiteDimensional induced_module_sections_holds height_twist_sections_holds flatSectionsExistence_holds flatSectionsOperators_holds
theorem sect_all : Sect := sect_main bas_main lev_main big_main ext_main exists_kType_space
theorem inducedHeckeEigenvalues_all : InducedHeckeEigenvalues := induced_hecke_eigenvalues_of_basics bas_main lev_main big_main hecke_local_holds
theorem both : AutomorphicRepComparison.A2I ∧ AutomorphicRepComparison.InducedModuleAdmissible := fin2_main inducedConstituentsAutomorphic_holds inducedModule_holds sect_all inducedHeckeEigenvalues_all sections_finiteDimensional induced_module_sections_holds
theorem a2I : AutomorphicRepComparison.A2I := both.1
end IsobaricSumTheory
end
