import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LatticeSpectralExpansion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.CharacterConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.TestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace CyclicBaseChange.E.S.TwoVariableKernelExpansion
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel DedekindConjecture.LatticeSpectralExpansion
theorem proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ι T : Type}
    (e : HilbertBasis ι ℂ E) (w : E) {Z : Submodule ℂ E} (hZ : IsClosed (Z : Set E)) {j : T → ι} (hj : Function.Injective j)
    (h1 : ∀ t, e (j t) ∈ Z) (h2 : ∀ i ∉ Set.range j, ⟪e i, w⟫_ℂ = 0 ∨ ∀ z ∈ Z, ⟪e i, z⟫_ℂ = 0) :
    ∃ v ∈ Z, HasSum (fun t => ⟪e (j t), w⟫_ℂ • e (j t)) v ∧ ∀ z ∈ Z, ⟪v, z⟫_ℂ = ⟪w, z⟫_ℂ := by
  have s := e.hasSum_repr w
  simp only [e.repr_apply_apply] at s
  have s' := (s.summable.comp_injective hj).hasSum
  refine ⟨_, hZ.mem_of_tendsto s' (.of_forall fun F => Z.sum_mem fun t _ => Z.smul_mem _ (h1 t)), s', fun z hz => ?_⟩
  rw [← inner_conj_symm, ← inner_conj_symm w]
  congr 1
  refine ((innerSL ℂ z).hasSum s').unique ((hj.hasSum_iff (f := fun i => innerSL ℂ z (⟪e i, w⟫_ℂ • e i)) fun i hi => ?_).2
    ((innerSL ℂ z).hasSum s))
  rcases h2 i hi with h | h
  · simp [h]
  · simp [inner_eq_zero_symm.1 (h z hz)]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {a b u u' : H → ℂ}
theorem cc_adj (h : IsContinuousCompactSupport₇ a) : IsContinuousCompactSupport₇ (adj a) := ⟨Complex.continuous_conj.comp (h.1.comp continuous_inv),
  (h.2.comp_homeomorph (Homeomorph.inv H)).comp_left (g := starRingEnd ℂ) (map_zero _)⟩
variable (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
include hΓ
theorem integral_mul_conj_kernel_eq_kernel_convolution (ha : IsContinuousCompactSupport₇ a) (hb : IsContinuousCompactSupport₇ b) (x y) :
    ∫ g, a g * conj (AutomorphicKernel Γ b y (x * g)) ∂μ = AutomorphicKernel Γ (cv μ a (adj b)) x y := by
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ hb.2 (isCompact_singleton (x := y⁻¹)) ((isCompact_singleton (x := x)).mul ha.2)
  have z : ∀ δ ∉ F, ∀ g, a g * conj (b (y⁻¹ * δ * (x * g))) = 0 := fun δ hδ g => by
    by_cases e : a g = 0
    · rw [e, zero_mul]
    · rw [hF _ rfl _ ⟨_, rfl, _, subset_tsupport _ e, rfl⟩ δ hδ, map_zero, mul_zero]
  have e : ∀ δ : Γ, cv μ a (adj b) (x⁻¹ * (δ⁻¹ : Γ) * y) = ∫ g, a g * conj (b (y⁻¹ * δ * (x * g))) ∂μ := fun δ => by
    simp [cv, adj, mul_assoc]
  rw [AutomorphicKernel, ← (Equiv.inv Γ).tsum_eq]
  simp only [Equiv.inv_apply, e]
  rw [tsum_eq_sum (s := F) fun δ hδ => by simp only [z δ hδ, integral_zero],
    ← integral_finsetSum (f := fun (δ : Γ) g => a g * conj (b (y⁻¹ * δ * (x * g)))) _ fun δ _ =>
    Continuous.integrable_of_hasCompactSupport (by have := ha.1; have := hb.1; fun_prop) ha.2.mul_right]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [AutomorphicKernel, Complex.conj_tsum, ← tsum_mul_left]
  exact tsum_eq_sum fun δ hδ => z δ hδ g
theorem parseval {ι : Type} (e : HilbertBasis ι ℂ (LC 𝒩 hD).E) (ha : IsContinuousCompactSupport₇ a) (hb : IsContinuousCompactSupport₇ b) (x) {y}
    (m : (fun z => conj (AutomorphicKernel Γ b y z)) ∈ C2S Γ μ D 𝒩) :
    HasSum (fun i => fn hD ha (e i) x * conj (fn hD hb (e i) y)) (AutomorphicKernel Γ (cv μ a (adj b)) x y) := by
  rw [← integral_mul_conj_kernel_eq_kernel_convolution hΓ ha hb, ← fn_j hD hΓ ha ⟨_, m⟩]
  have := (ev (cuspidalL2Space_closed_invariant hD) ha.1 ha.2 x).hasSum (e.hasSum_repr (jH (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩))
  refine (congrArg (HasSum · _) (funext fun i => ?_)).mp this
  rw [fn_ker hD hΓ hb m, inner_conj_symm, e.repr_apply_apply, map_smul, smul_eq_mul, mul_comm]; rfl
theorem exists_lattice_kernel_expansion {ι T : Type} (e : HilbertBasis ι ℂ (LC 𝒩 hD).E) (ha : IsContinuousCompactSupport₇ a) (hb : IsContinuousCompactSupport₇ b) {σ} (hσ : ClosedInv Γ 𝒩 μ D σ)
    {j : T → ι} (hj : Function.Injective j) (h1 : ∀ t, e (j t) ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) (x : H)
    (h2 : ∀ i ∉ Set.range j, fn hD ha (e i) x = 0 ∨ ∀ z ∈ fwd (cuspidalL2Space_closed_invariant hD) σ, ⟪e i, z⟫_ℂ = 0) :
    star (fun y => ∑' t, fn hD ha (e (j t)) x * conj (fn hD hb (e (j t)) y)) ∈ σ ∧ ∀ f ∈ σ,
      ∫ y in D, (∑' t, fn hD ha (e (j t)) x * conj (fn hD hb (e (j t)) y)) * f y ∂μ =
        ∫ g, cv μ a (adj b) g * f (x * g) ∂μ := by
  obtain ⟨w, hw⟩ : ∃ w : (LC 𝒩 hD).E, ∀ v, ⟪w, v⟫_ℂ = fn hD ha v x :=
    ⟨(InnerProductSpace.toDual ℂ _).symm (ev (cuspidalL2Space_closed_invariant hD) ha.1 ha.2 x), fun v => InnerProductSpace.toDual_symm_apply⟩
  have ci := fwd_ci (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hσ.2.1
  obtain ⟨v, hv, s, iv⟩ := proj e w ci.1 hj h1 fun i hi => (h2 i hi).imp_left fun h => inner_eq_zero_symm.1 ((hw _).trans h)
  have k : ∀ y, (∑' t, fn hD ha (e (j t)) x * conj (fn hD hb (e (j t)) y)) = conj (fn hD hb v y) := fun y => by
    have := ((ev (cuspidalL2Space_closed_invariant hD) hb.1 hb.2 y).hasSum s).tsum_eq
    rw [fn, ← this, Complex.conj_tsum]
    refine tsum_congr fun t => ?_
    rw [map_smul, smul_eq_mul, map_mul, inner_conj_symm, hw]; rfl
  simp only [k]
  refine ⟨?_, fun f hf => ?_⟩
  · have : star (fun y => conj (fn hD hb v y)) = fn hD hb v := funext fun y => Complex.conj_conj _
    rw [this]; exact fn_in hD hΓ hσ hb hv
  obtain ⟨m, em⟩ := fn_mem hD hΓ hb v
  let f' : C2S Γ μ D 𝒩 := ⟨f, hσ.1 hf⟩
  have mf : jH (cuspidalL2Space_closed_invariant hD) f' ∈ fwd (cuspidalL2Space_closed_invariant hD) σ := Submodule.le_topologicalClosure _ ⟨f', hf, rfl⟩
  have e1 : ⟪jH (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩, jH (cuspidalL2Space_closed_invariant hD) f'⟫_ℂ = ∫ y in D, conj (fn hD hb v y) * f y ∂μ := by
    refine ((inner_hilbertEmbedding _ _ _).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩).mono fun y hy => ?_)))
    simp only [hy, mul_comm]; rfl
  obtain ⟨m2, e2⟩ := fn_mem hD hΓ (cc_adj hb) (jH (cuspidalL2Space_closed_invariant hD) f')
  rw [← e1, em, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← Op_adj _ hb.int,
    iv _ (op_mem hD hΓ ci (cc_adj hb).int mf), hw, ← e2, fn_j hD hΓ, integral_mul_smoothed_eq_conv hD hΓ ha (cc_adj hb), fn_j hD hΓ]
theorem main (hf : μ D < ⊤) (hc : ∀ U ∈ 𝒩, IsClosed (U : Set H)) {P : Type} (σ : P → Submodule ℂ (H → ℂ))
    (hσ : ∀ p, ClosedInv Γ 𝒩 μ D (σ p)) (h0 : ∀ Z, (LC 𝒩 hD).IrrSub Z ↔ ∃ p, Z = fwd (cuspidalL2Space_closed_invariant hD) (σ p))
    (hi : ∀ p q, fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) (σ p) = fwd (cuspidalL2Space_closed_invariant hD) (σ q) → p = q)
    (h1 : ∀ Z, (LC 𝒩 hD).IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, (LC 𝒩 hD).IrrSub Z')
    (h2 : ∀ Z Z', (LC 𝒩 hD).IrrSub Z → (LC 𝒩 hD).IrrSub Z' → Z ≠ Z' → Z ⟂ Z')
    (hu : IsContinuousCompactSupport₇ u) (hu' : IsContinuousCompactSupport₇ u') (ha : IsContinuousCompactSupport₇ a) (hb : IsContinuousCompactSupport₇ b) (cb : CuspFn 𝒩 b) {C C' : ℝ}
    (hC : ∀ f ∈ C2 Γ 𝒩 μ D, ∀ g, ‖∫ x, a x * f (g * x) ∂μ‖ ≤ C * (eLpNorm f 2 (μ.restrict D)).toReal)
    (hC' : ∀ f ∈ C2 Γ 𝒩 μ D, ∀ g, ‖∫ x, b x * f (g * x) ∂μ‖ ≤ C' * (eLpNorm f 2 (μ.restrict D)).toReal) :
    ∃ (ι : Type) (_ : Countable ι) (p : ι → P) (φ ψ : ι → H → ℂ),
      (∀ i, φ i ∈ σ (p i) ∧ ψ i ∈ σ (p i) ∧ ∃ f ∈ σ (p i), (fun g => ∫ x, a x * f (g * x) ∂μ) ≠ 0) ∧
      (Summable fun i => (eLpNorm (φ i) 2 (μ.restrict D)).toReal ^ 2) ∧
      (Summable fun i => (eLpNorm (ψ i) 2 (μ.restrict D)).toReal ^ 2) ∧
      (∀ g y, HasSum (fun i => (∫ x, u x * φ i (g * x) ∂μ) * conj (∫ x, u' x * ψ i (y * x) ∂μ))
        (AutomorphicKernel Γ (cv μ (cv μ u a) (adj (cv μ u' b))) g y)) ∧
      ∀ q (T : Type) (j : T → ι), Function.Injective j → (∀ i, i ∈ Set.range j ↔ p i = q) → ∀ g,
        star (fun y => ∑' t, (∫ x, u x * φ (j t) (g * x) ∂μ) * conj (∫ x, u' x * ψ (j t) (y * x) ∂μ)) ∈ σ q ∧
        ∀ f ∈ σ q, ∫ y in D, (∑' t, (∫ x, u x * φ (j t) (g * x) ∂μ) * conj (∫ x, u' x * ψ (j t) (y * x) ∂μ)) * f y ∂μ =
          ∫ x, cv μ (cv μ u a) (adj (cv μ u' b)) x * f (g * x) ∂μ := by
  have := sep (𝒩 := 𝒩) hD hf
  obtain ⟨ι, e, he⟩ := basis _ h1 h2
  have := cnt e.orthonormal
  choose Z hZ mZ using he
  choose p hp using fun i => (h0 _).1 (hZ i)
  have mp : ∀ i, e i ∈ fwd (cuspidalL2Space_closed_invariant hD) (σ (p i)) := fun i => hp i ▸ mZ i
  have on := e.orthonormal.comp (fun i : {i // fn hD ha (e i) ≠ 0} => i.1) Subtype.val_injective
  refine ⟨{i // fn hD ha (e i) ≠ 0}, inferInstance, fun i => p i.1, fun i => fn hD ha (e i.1),
    fun i => fn hD hb (e i.1), fun i => ⟨fn_in hD hΓ (hσ _) ha (mp _), fn_in hD hΓ (hσ _) hb (mp _),
      fn_ne hD hΓ ha (mp _) i.2⟩, hs hD hΓ hf on ha hC, hs hD hΓ hf on hb hC', fun g y => ?_, fun q T j hj hr g => ?_⟩
  · have m := ((adm H Γ μ D 𝒩 hD hf hΓ).1 _ (hu'.cv (μ := μ) hb).1 (hu'.cv hb).2).2 hc (cuspFn_conv hc hu' hb cb) y
    have := parseval hD hΓ e (hu.cv (μ := μ) ha) (hu'.cv (μ := μ) hb) g m
    simp only [← integral_mul_smoothed_eq_conv hD hΓ hu ha, ← integral_mul_smoothed_eq_conv hD hΓ hu' hb] at this
    refine (hasSum_subtype_iff_of_support_subset (s := {i | fn hD ha (e i) ≠ 0}) fun i hi z => hi ?_).2 this
    simp [z]
  · simp only [integral_mul_smoothed_eq_conv hD hΓ hu ha, integral_mul_smoothed_eq_conv hD hΓ hu' hb]
    refine exists_lattice_kernel_expansion hD hΓ e _ _ (hσ q) (j := fun t => (j t).1) (Subtype.val_injective.comp hj)
      (fun t => (hr _).1 ⟨t, rfl⟩ ▸ mp _) g fun i hi' => ?_
    by_cases z : fn hD ha (e i) = 0
    · left; rw [← integral_mul_smoothed_eq_conv hD hΓ hu ha]; simp [z]
    · refine .inr fun w hw => (h2 _ _ ((h0 _).2 ⟨_, rfl⟩) ((h0 _).2 ⟨_, rfl⟩) fun h => hi' ?_).inner_eq (mp i) hw
      obtain ⟨t, ht⟩ := (hr ⟨i, z⟩).2 (hi _ _ h)
      exact ⟨t, congrArg Subtype.val ht⟩
end CyclicBaseChange.E.S.TwoVariableKernelExpansion
end
end
section
open scoped Topology ComplexConjugate Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace CyclicBaseChange.E.S.TwoVariableKernelExpansion
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel DedekindConjecture.LatticeSpectralExpansion
theorem per {f : ℝ → ℂ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) {F : Set ℤ} (hF : F.Finite)
    (z : ∀ k ∉ F, ∀ r ∈ Set.Icc 0 c, f (r + k * c) = 0) :
    HasSum (fun k : ℤ => ∫ r in (0 : ℝ)..c, f (r + k * c)) (∫ r, f r) := by
  have cs : HasCompactSupport f := HasCompactSupport.intro
    (hF.isCompact_biUnion (f := fun k : ℤ => Set.Icc (k * c) (k * c + c)) fun _ _ => isCompact_Icc) fun x hx => by
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hc x 0
    simp only [zsmul_eq_mul, Set.mem_Ico, zero_add] at hk
    have := z k (fun h => hx (Set.mem_biUnion h ⟨by linarith, by linarith⟩)) (x - k * c) ⟨hk.1, hk.2.le⟩
    rwa [sub_add_cancel] at this
  have := hasSum_integral_iUnion (μ := volume) (f := f) (fun k : ℤ => measurableSet_Ioc (a := k • c) (b := (k + 1) • c))
    (Set.pairwise_disjoint_Ioc_zsmul c) (hf.integrable_of_hasCompactSupport cs).integrableOn
  rw [iUnion_Ioc_zsmul hc, setIntegral_univ] at this
  refine (congrArg (HasSum · _) (funext fun k => ?_)).mp this
  rw [intervalIntegral.integral_comp_add_right f, intervalIntegral.integral_of_le (by linarith)]
  simp [add_mul, add_comm]
theorem avg {ι : Type} [Countable ι] {s x : ι → ℂ} {c : ℝ} (hc : 0 < c) (hs : ∀ i, (s i).re = 0)
    (h1 : ∀ i, Complex.exp (s i * c) = 1) {k : ℝ → ℂ} (hk : ∀ r : ℝ, HasSum (fun i => Complex.exp (s i * (-r : ℝ)) * x i) (k r)) :
    HasSum (fun i => if s i = 0 then x i else 0) ((c : ℂ)⁻¹ * ∫ r in (0 : ℝ)..c, k r) := by
  have sx : Summable fun i => ‖x i‖ := by simpa using (hk 0).summable.norm
  have := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := c) (μ := volume) (f := k)
    (F := fun i (r : ℝ) => Complex.exp (s i * (-r : ℝ)) * x i) (fun i _ => ‖x i‖)
    (fun i => Continuous.aestronglyMeasurable (by fun_prop)) (fun i => .of_forall fun r _ => by simp [Complex.norm_exp, hs i])
    (.of_forall fun _ _ => sx) intervalIntegrable_const (.of_forall fun r _ => hk r)
  refine (congrArg (HasSum · _) (funext fun i => ?_)).mp (this.mul_left (c : ℂ)⁻¹)
  have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  split_ifs with h
  · simp [h, c0]
  · have e : ∀ r : ℝ, s i * (-r : ℝ) = -s i * r := fun r => by push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex (neg_ne_zero.2 h), neg_mul, Complex.exp_neg, h1]
    simp
section cv
open DedekindConjecture.convolutionStatement_holds
variable {H : Type} [Group H] [MeasurableSpace H] {A B : H → ℂ} {U : Subgroup H}
theorem convolution_eq_measure_mul (μ : Measure H) [MeasurableMul H] [μ.IsMulLeftInvariant] (hm : MeasurableSet (U : Set H)) (h : Ac U B B)
    (hr : ∀ u ∈ U, ∀ g, A (g * u) = B u * A g) (g : H) : cv μ A B g = μ.real U * A g := by
  have e : (fun y => A (g * y) * B ((g * y)⁻¹ * g)) = (U : Set H).indicator fun _ => A g := by
    funext y
    have e' : (g * y)⁻¹ * g = y⁻¹ := by group
    rw [e']
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem (by exact hy), hr _ hy, mul_right_comm, h.h1 _ hy, one_mul]
    · rw [Set.indicator_of_notMem (by exact hy), h.h0 _ (fun c => hy (by simpa using inv_mem c)), mul_zero]
  show ∫ y, A y * B (y⁻¹ * g) ∂μ = _
  rw [← integral_mul_left_eq_self (fun y => A y * B (y⁻¹ * g)) g, e, integral_indicator_const _ hm, Complex.real_smul]
variable {H₁ : Type} [Group H₁] [MeasurableSpace H₁]
  [m : MeasurableSpace (H₁ × H)] {μ : Measure (H₁ × H)} {ν : Measure H₁} {ρ : Measure H} {c : ℝ}
theorem convolution_tensor (hc : ∀ (a : H₁ → ℂ) (P : H → ℂ), ∫ x, a x.1 * P x.2 ∂μ = c * ((∫ x, a x ∂ν) * ∫ x, P x ∂ρ))
    (s t : ℂ) (a b : H₁ → ℂ) (P Q : H → ℂ) (g : H₁ × H) :
    cv μ (fun x => s * pureTensor₂ a P x) (fun x => t * pureTensor₂ b Q x) g = s * t * c * (cv ν a b g.1 * cv ρ P Q g.2) := by
  have e : (fun y : H₁ × H => s * pureTensor₂ a P y * (t * pureTensor₂ b Q (y⁻¹ * g))) =
      fun y => s * t * ((fun y₁ => a y₁ * b (y₁⁻¹ * g.1)) y.1 * (fun y₂ => P y₂ * Q (y₂⁻¹ * g.2)) y.2) := by
    funext y; simp only [pureTensor₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]; ring
  show ∫ y, s * pureTensor₂ a P y * (t * pureTensor₂ b Q (y⁻¹ * g)) ∂μ = _
  rw [e, integral_const_mul, hc (fun y₁ => a y₁ * b (y₁⁻¹ * g.1)) (fun y₂ => P y₂ * Q (y₂⁻¹ * g.2)), ← mul_assoc]; rfl
theorem cv4 [MeasurableMul H] [ρ.IsMulLeftInvariant]
    (hc : ∀ (a : H₁ → ℂ) (P : H → ℂ), ∫ x, a x.1 * P x.2 ∂μ = c * ((∫ x, a x ∂ν) * ∫ x, P x ∂ρ))
    (hm : MeasurableSet (U : Set H)) (hB : Ac U B B) (hr : ∀ u ∈ U, ∀ g, A (g * u) = B u * A g)
    (ha : adj B = B) (α β υ : H₁ → ℂ) :
    cv μ (cv μ (pureTensor₂ υ A) (pureTensor₂ α B)) (adj (cv μ (pureTensor₂ υ B) (pureTensor₂ β B))) =
      fun x => ((c * ρ.real U : ℝ) : ℂ) ^ 3 * pureTensor₂ (cv ν (cv ν υ α) (adj (cv ν υ β))) A x := by
  have I : ∀ (A : H → ℂ) (α : H₁ → ℂ), (∀ u ∈ U, ∀ g, A (g * u) = B u * A g) →
      cv μ (pureTensor₂ υ A) (pureTensor₂ α B) = fun x => ((c * ρ.real U : ℝ) : ℂ) * pureTensor₂ (cv ν υ α) A x := fun A α hr => by
    funext x
    have := convolution_tensor hc 1 1 υ α A B x
    simp only [one_mul] at this
    rw [this, convolution_eq_measure_mul ρ hm hB hr]; simp only [pureTensor₂]; push_cast; ring
  have I2 : adj (cv μ (pureTensor₂ υ B) (pureTensor₂ β B)) = fun x => ((c * ρ.real U : ℝ) : ℂ) * pureTensor₂ (adj (cv ν υ β)) B x := by
    rw [I B β hB.hr]; funext x
    have := congrFun (adj_ten_eq_ten_adj (cv ν υ β) B) x
    rw [ha] at this
    rw [← this]; simp [adj]
  funext x
  rw [I A α hr, I2, convolution_tensor hc, convolution_eq_measure_mul ρ hm hB hr]
  simp only [pureTensor₂]; push_cast; ring
end cv
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
theorem integral_lattice_kernel_unfolding (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {h : H → ℂ} (hh : IsContinuousCompactSupport₇ h) {a : ℝ → H} (ca : Continuous a)
    (ad : ∀ r s, a (r + s) = a r * a s) (a0 : a 0 = 1) (cm : ∀ r g, a r * g = g * a r) {c : ℝ} (hc : 0 < c) {Λ : Type} (ρ : Λ → H)
    (E : Λ × ℤ ≃ Γ) (hE : ∀ p, (E p : H) = ρ p.1 * a (p.2 * c)) (x y : H) :
    ∫ r in (0 : ℝ)..c, AutomorphicKernel Γ h (a (-r) * x) y = ∑' γ, ∫ r, h (a r * (x⁻¹ * ρ γ * y)) := by
  have ai : ∀ r, (a (-r))⁻¹ = a r := fun r => inv_eq_of_mul_eq_one_right (by rw [← ad, neg_add_cancel, a0])
  obtain ⟨F, hF⟩ := exists_finset_vanishing_of_isCompact hΓ hh.2 ((isCompact_Icc (a := (0 : ℝ)) (b := c)).image (f := fun r => (a (-r) * x)⁻¹) (by fun_prop))
    (isCompact_singleton (x := y))
  have z : ∀ r ∈ Set.Icc 0 c, ∀ δ ∉ F, h ((a (-r) * x)⁻¹ * δ * y) = 0 := fun r hr δ hδ => hF _ ⟨r, hr, rfl⟩ _ rfl δ hδ
  have e : ∀ r γ (k : ℤ), (a (-r) * x)⁻¹ * E (γ, k) * y = a (r + k * c) * (x⁻¹ * ρ γ * y) := fun r γ k => by
    rw [hE, mul_inv_rev, ai, ← cm r, ← cm (k * c), ad]
    simp only [mul_assoc]
    rw [← mul_assoc x⁻¹, ← cm, mul_assoc]
  have c1 := hh.1
  have s : HasSum (fun δ : Γ => ∫ r in (0 : ℝ)..c, h ((a (-r) * x)⁻¹ * δ * y)) (∫ r in (0 : ℝ)..c, AutomorphicKernel Γ h (a (-r) * x) y) := by
    rw [intervalIntegral.integral_congr (f := fun r => AutomorphicKernel Γ h (a (-r) * x) y) (g := fun r => ∑ δ ∈ F, h ((a (-r) * x)⁻¹ * δ * y)) fun r hr =>
      tsum_eq_sum (z r (by rwa [Set.uIcc_of_le hc.le] at hr)),
      intervalIntegral.integral_finsetSum fun δ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine hasSum_sum_of_ne_finset_zero fun δ hδ => ?_
    rw [intervalIntegral.integral_congr (g := fun r => 0) fun r hr => z r (by rwa [Set.uIcc_of_le hc.le] at hr) δ hδ]
    simp
  refine ((E.hasSum_iff.2 s).prod_fiberwise fun γ => ?_).tsum_eq.symm
  simp only [Function.comp_apply, e]
  refine per (f := fun r => h (a r * (x⁻¹ * ρ γ * y))) (by fun_prop) hc (F := (fun k => E (γ, k)) ⁻¹' F)
    (F.finite_toSet.preimage fun k _ k' _ hk => (Prod.ext_iff.1 (E.injective hk)).2) fun k hk r hr => ?_
  show h _ = 0
  rw [← e]; exact z r hr _ hk
end CyclicBaseChange.E.S.TwoVariableKernelExpansion
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate Pointwise
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI AdelicUnipotentRadicals CuspFn cv adj)
open RankinSelbergTheory (G GF ArchimedeanGL₃)
open DedekindConjecture (tf)
open DedekindConjecture.convolutionStatement_holds
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.TwoVariableKernelExpansion
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem ex_r (v : Pl F) : ∃ r : GF F n →* GF F n, Continuous r ∧ (∀ g, g = r g * (finitePlaceEmbeddingGL v (cp v g)).2) ∧
    ∀ x, r (finitePlaceEmbeddingGL v x).2 = 1 := by
  have sf := SimpleTraceFormula.soft F n
  have := sf.lgF
  have k : ∀ (g : GF F n) w, cp w (g * (finitePlaceEmbeddingGL v (cp v g)).2⁻¹) = if w = v then 1 else cp w g := fun g w => by
    rw [map_mul, map_inv]
    split_ifs with h
    · subst h; rw [SimpleTraceFormula.Glob.cp_jF_self₂, mul_inv_cancel]
    · rw [SimpleTraceFormula.Glob.cp_jF_of_ne h, inv_one, mul_one]
  refine ⟨MonoidHom.mk' (fun g => g * (finitePlaceEmbeddingGL v (cp v g)).2⁻¹) fun a b => sf.ext _ _ fun w => ?_,
    continuous_id.mul (continuous_snd.comp ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp (sf.continuousLocalComponent v))).inv,
    fun g => (inv_mul_cancel_right _ _).symm, fun x => ?_⟩
  · rw [k, map_mul (cp w) (a * _), k, k]; split_ifs <;> simp
  · show (finitePlaceEmbeddingGL v x).2 * (finitePlaceEmbeddingGL v (cp v (finitePlaceEmbeddingGL v x).2)).2⁻¹ = 1
    rw [SimpleTraceFormula.Glob.cp_jF_self₂, mul_inv_cancel]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ex_B (t : SimpleSupercuspidalType v n) {A : GF F n → ℂ} (lA : IsLocallyConstantCompactSupport₂ A) (hA : ∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) :
    ∃ (U : Subgroup (GF F n)) (B : GF F n → ℂ), IsOpen (U : Set (GF F n)) ∧ IsCompact (U : Set (GF F n)) ∧ Ac U B B ∧
      (∀ u ∈ U, ∀ g, A (g * u) = B u * A g) ∧ adj B = B ∧ IsLocallyConstantCompactSupport₂ B ∧
      (∀ j ∈ t.J, ∀ g, B (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * B g) ∧ ∀ α, SmI α → CuspFn (AdelicUnipotentRadicals F n) (tf α B) := by
  have sf := SimpleTraceFormula.soft F n
  letI : MeasurableSpace (GF F n) := borel _
  have := sf.lgF
  obtain ⟨μF, uF⟩ : ∃ m : Measure (GF F n), SimpleTraceFormula.IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  obtain ⟨V, oV, cV, biV⟩ := (SimpleTraceFormula.operatorDatum _ μF sf.tdF).1 A lA
  obtain ⟨r, cr, r1, r2⟩ := ex_r (n := n) v
  let U : Subgroup (GF F n) := V.comap r ⊓ t.J.comap (cp v)
  let P : GF F n → ℂ := fun g => (V : Set (GF F n)).indicator (fun _ => 1) (r g)
  let B : GF F n → ℂ := fun g => P g * t.f 0 (cp v g)
  have oU : IsOpen (U : Set (GF F n)) := (oV.preimage cr).inter (t.op.preimage (sf.continuousLocalComponent v))
  have cU : IsCompact (U : Set (GF F n)) :=
    (cV.mul (t.cpt.image (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)))).of_isClosed_subset (U.isClosed_of_isOpen oU)
      fun g hg => ⟨_, hg.1, _, ⟨_, hg.2, rfl⟩, (r1 g).symm⟩
  have b1 : ∀ u ∈ U, B u = conj (t.χ (cp v u)) := fun u hu => by
    simp only [B, P]; rw [Set.indicator_of_mem (by exact hu.1), f_mem t hu.2, one_mul]
  have b0 : ∀ u ∉ U, B u = 0 := fun u hu => by
    simp only [B, P]
    by_cases h : r u ∈ V
    · rw [f_notMem t fun h' => hu ⟨h, h'⟩, mul_zero]
    · rw [Set.indicator_of_notMem (by exact h), zero_mul]
  have bm : ∀ a ∈ U, ∀ b ∈ U, B (a * b) = B a * B b := fun a ha b hb => by
    rw [b1 _ ha, b1 _ hb, b1 _ (mul_mem ha hb), map_mul, t.mul _ ha.2 _ hb.2, map_mul]
  have br : ∀ u ∈ U, ∀ g, B (g * u) = B u * B g := fun u hu g => by
    by_cases h : g ∈ U
    · rw [bm _ h _ hu, mul_comm]
    · rw [b0 _ h, b0 _ fun c => h ((U.mul_mem_cancel_right hu).1 c), mul_zero]
  have lP : IsLocallyConstant P := (ind_lc ⟨V.isClosed_of_isOpen oV, oV⟩ 1).comp_continuous cr
  have lB : IsLocallyConstantCompactSupport₂ B := ⟨lP.mul ((f_lc t).1.comp_continuous (sf.continuousLocalComponent v)), HasCompactSupport.intro cU b0⟩
  refine ⟨U, B, oU, cU, ⟨b0, fun u hu => ?_, fun u hu g => ?_, br⟩, fun u hu g => ?_, funext fun x => ?_, lB, fun j hj g => ?_,
    fun α hα => ?_⟩
  · rw [b1 _ hu, b1 _ (inv_mem hu), map_inv, ← map_mul, mul_comm,
      show t.χ (cp v u)⁻¹ * t.χ (cp v u) = 1 from t.ty.chi_inv hu.2, map_one]
  · by_cases h : g ∈ U
    · exact bm _ hu _ h
    · rw [b0 _ h, b0 _ fun c => h ((U.mul_mem_cancel_left hu).1 c), mul_zero]
  · rw [b1 _ hu]
    conv_lhs => rw [r1 u, ← mul_assoc]
    rw [hA _ hu.2, (biV _ hu.1 g).2]
  · show conj (B x⁻¹) = _
    by_cases hx : x ∈ U
    · rw [b1 _ hx, b1 _ (inv_mem hx), map_inv, show conj (t.χ (cp v x)⁻¹) = t.χ (cp v x) from t.ty.conj_inv hx.2]
    · rw [b0 _ hx, b0 _ (fun c => hx (by simpa using inv_mem c)), map_zero]
  · have m : (finitePlaceEmbeddingGL v j).2 ∈ U := ⟨by show r _ ∈ V; rw [r2]; exact one_mem _, by show cp v _ ∈ t.J; rwa [SimpleTraceFormula.Glob.cp_jF_self₂]⟩
    rw [br _ m, b1 _ m, SimpleTraceFormula.Glob.cp_jF_self₂]
  · have e : (fun g : G F n => (α g.1 * P g.2) * t.f 0 (cp v g.2)) = tf α B := by
      funext g; simp only [tf, B]; ring
    have := sf.cuspFn v (fun g => α g.1 * P g.2) (t.f 0) (fun g x => by
      show α (g * finitePlaceEmbeddingGL v x).1 * P (g * finitePlaceEmbeddingGL v x).2 = α g.1 * P g.2
      simp only [P]
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, r2, show (finitePlaceEmbeddingGL v x).1 = 1 from rfl, mul_one, mul_one]) (t.cuspLoc 0)
      (e ▸ ((sf.smoothInverse α hα).1.comp continuous_fst).mul (lB.1.continuous.comp continuous_snd)) (e ▸ hasCompactSupport_tensorFunction hα.1 lB.2)
    rwa [e] at this
end CyclicBaseChange.E.S.TwoVariableKernelExpansion
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf gl_ext cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf_compact continuous_localComponent₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsAdelicUnipotentInvariant IsRationalFundamentalDomain IsSec)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA dA wt iwasawaTorusElement_add cp_tA_eq_torus_element wt_pos wt_single_add)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open SymplecticTransfer (IntegralGLSubgroup tμ normalizedHaar)
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.LocalIntegrationFirst
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
structure Sp (v : Pl K) (r : GF K n →* GF K n) : Prop where
  c : Continuous r
  e : ∀ g, g = r g * (finitePlaceEmbeddingGL v (cp v g)).2
  k : ∀ x, r (finitePlaceEmbeddingGL v x).2 = 1
theorem Sp.cp_eq_one_of_sp {r : GF K n →* GF K n} (h : Sp v r) (g : GF K n) : cp v (r g) = 1 := by
  have := congrArg (cp v) (h.e g)
  rw [map_mul, cp_jF_snd] at this
  exact mul_eq_right.1 this.symm
theorem Sp.comm {r : GF K n →* GF K n} (h : Sp v r) (g : GF K n) (w : GLv (Fin n) v) :
    (finitePlaceEmbeddingGL v w).2 * r g = r g * (finitePlaceEmbeddingGL v w).2 := gl_ext fun u => by
  by_cases e : u = v
  · subst e; rw [map_mul, map_mul, cp_jF_snd, h.cp_eq_one_of_sp]; simp
  · rw [map_mul, map_mul, localComponent_finiteEmbedding_of_ne₂ e]; simp
theorem jF_snd_mem_Kf (u : IntegralGLSubgroup v (Fin n)) : (finitePlaceEmbeddingGL v u.1).2 ∈ Kf K (Fin n) := mem_Kf.2 fun w => by
  by_cases e : w = v
  · subst e; rw [cp_jF_snd]; exact u.2
  · rw [localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _
def ι (v : Pl K) (u : IntegralGLSubgroup v (Fin n)) : Kf K (Fin n) := ⟨(finitePlaceEmbeddingGL v u.1).2, jF_snd_mem_Kf u⟩
theorem ι_cont : Continuous (ι (n := n) v) :=
  Continuous.subtype_mk (continuous_snd.comp ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp continuous_subtype_val)) _
theorem jc : Continuous fun p : GLv (Fin n) v => (finitePlaceEmbeddingGL v p).2 := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
theorem cKf : CompactSpace (Kf K (Fin n)) := isCompact_iff_compactSpace.1 Kf_compact
theorem cKv : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
theorem normalizedHaar_finiteCompact_properties : IsProbabilityMeasure (normalizedHaar (Kf K (Fin n)) univ) ∧ (normalizedHaar (Kf K (Fin n)) univ).IsHaarMeasure ∧
    (normalizedHaar (Kf K (Fin n)) univ).IsMulRightInvariant := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgF
  have := cKf (K := K) (n := n)
  exact ⟨SymplecticTransfer.haarN_univ_prob, SymplecticTransfer.haarN_univ_haar, SymplecticTransfer.haar_right_compact _⟩
theorem pHv : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) ∧ (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ).IsHaarMeasure := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.hasCompactOpenSubgroupBasis_local v
  have := cKv (v := v) (n := n)
  exact ⟨SymplecticTransfer.haarN_univ_prob, SymplecticTransfer.haarN_univ_haar⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lintegral_eq_lintegral_average_local {r : GF K n →* GF K n} (h : Sp v r) {f : GF K n → ℝ≥0∞} (hf : Measurable f) (b : GF K n) (w : GLv (Fin n) v)
    (H : Measure (Kf K (Fin n))) (Hv : Measure (IntegralGLSubgroup v (Fin n))) [IsProbabilityMeasure H] [H.IsMulRightInvariant]
    [IsProbabilityMeasure Hv] [Hv.IsMulLeftInvariant] :
    ∫⁻ k : Kf K (Fin n), f (b * (finitePlaceEmbeddingGL v w).2 * k.1) ∂H =
      ∫⁻ k : Kf K (Fin n), ∫⁻ u : IntegralGLSubgroup v (Fin n), f (b * r k.1 * (finitePlaceEmbeddingGL v (w * u.1)).2) ∂Hv ∂H := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgF
  have := sf.hasCompactOpenSubgroupBasis_local v
  have : MeasurableMul (Kf K (Fin n)) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have : MeasurableMul (IntegralGLSubgroup v (Fin n)) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  let ψ : Kf K (Fin n) → ℝ≥0∞ := fun k => f (b * (finitePlaceEmbeddingGL v w).2 * k.1)
  have hψ : Measurable ψ := hf.comp (continuous_const.mul continuous_subtype_val).measurable
  have s1 : ∀ u, ∫⁻ k, ψ (k * ι v u) ∂H = ∫⁻ k, ψ k ∂H := fun u => lintegral_mul_right_eq_self ψ _
  have s2 : ∫⁻ k, ψ k ∂H = ∫⁻ u, ∫⁻ k, ψ (k * ι v u) ∂H ∂Hv := by simp [s1]
  have m3 : Measurable (Function.uncurry fun (u : IntegralGLSubgroup v (Fin n)) (k : Kf K (Fin n)) => ψ (k * ι v u)) :=
    hψ.comp (Continuous.measurable (by
      have := ι_cont (v := v) (n := n)
      exact continuous_snd.mul (this.comp continuous_fst)))
  rw [s2, lintegral_lintegral_swap m3.aemeasurable]
  refine lintegral_congr fun k => ?_
  have hc : cp v k.1 ∈ IntegralGLSubgroup v (Fin n) := mem_Kf.1 k.2 v
  let g : IntegralGLSubgroup v (Fin n) → ℝ≥0∞ := fun u => f (b * r k.1 * (finitePlaceEmbeddingGL v (w * u.1)).2)
  rw [← lintegral_mul_left_eq_self g ⟨_, hc⟩]
  refine lintegral_congr fun u => ?_
  show f _ = f _
  congr 1
  show b * (finitePlaceEmbeddingGL v w).2 * (k.1 * (finitePlaceEmbeddingGL v u.1).2) = b * r k.1 * (finitePlaceEmbeddingGL v (w * (cp v k.1 * u.1))).2
  conv_lhs => rw [h.e k.1]
  rw [map_mul, map_mul, Prod.snd_mul, Prod.snd_mul, mul_assoc b, ← mul_assoc (finitePlaceEmbeddingGL v w).2, ← mul_assoc (finitePlaceEmbeddingGL v w).2, h.comm]
  simp only [mul_assoc]
set_option backward.isDefEq.respectTransparency false in
theorem avg {r : GF K n →* GF K n} (h : Sp v r) {f : GF K n → ℝ≥0∞} (hf : Measurable f) (b : GF K n) (w : GLv (Fin n) v) :
    ∫⁻ k : Kf K (Fin n), f (b * (finitePlaceEmbeddingGL v w).2 * k.1) ∂normalizedHaar _ univ =
      ∫⁻ k : Kf K (Fin n), ∫⁻ u : IntegralGLSubgroup v (Fin n), f (b * r k.1 * (finitePlaceEmbeddingGL v (w * u.1)).2) ∂normalizedHaar _ univ ∂normalizedHaar _ univ := by
  obtain ⟨a1, a2, a3⟩ := normalizedHaar_finiteCompact_properties (K := K) (n := n)
  obtain ⟨b1, b2⟩ := pHv (v := v) (n := n)
  exact lintegral_eq_lintegral_average_local h hf b w _ _
end CyclicBaseChange.E.S.LocalIntegrationFirst
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf gl_ext cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf_compact continuous_localComponent₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsAdelicUnipotentInvariant IsRationalFundamentalDomain IsSec)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA dA wt iwasawaTorusElement_add cp_tA_eq_torus_element wt_pos wt_single_add)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open SymplecticTransfer (IntegralGLSubgroup tμ normalizedHaar δnh)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E.S.LocalIntegrationFirst
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
abbrev I0 (v : Pl K) (n : ℕ) := {a : IwasawaCellIndex K n // a v = 0}
def eI (v : Pl K) : I0 v n × (Fin n → ℤ) ≃ IwasawaCellIndex K n where
  toFun p := Finsupp.single v p.2 + p.1.1
  invFun a := (⟨a.erase v, by simp⟩, a v)
  left_inv p := by
    obtain ⟨⟨a, ha⟩, m⟩ := p
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext1 w
      by_cases e : w = v
      · subst e; simp [ha]
      · simp [Finsupp.erase_ne e]
    · simp [ha]
  right_inv a := Finsupp.single_add_erase v a
theorem indexEquiv_apply (a : I0 v n) (m : Fin n → ℤ) : eI v (a, m) = Finsupp.single v m + a.1 := rfl
theorem wt_e (a : I0 v n) (m : Fin n → ℤ) : wt (eI v (a, m)) = δnh v m ^ 2 * wt a.1 := by
  rw [indexEquiv_apply]
  by_cases h : m = 0
  · subst h; simp [δnh]
  · exact wt_single_add (by simpa [Finsupp.mem_support_iff] using a.2) h
theorem dA_eI_eq_mul (a : I0 v n) (m : Fin n → ℤ) : dA (eI v (a, m)) = dA a.1 * ENNReal.ofReal (δnh v m ^ 2)⁻¹ := by
  have p := wt_pos a.1
  have q := pow_pos (LocalHarmonicAnalysis.Sph.δnh_pos (v := v) m) 2
  rw [dA, dA, wt_e, mul_inv, ENNReal.ofReal_mul (inv_pos.2 q).le, mul_comm]
theorem tA_eI_eq_mul (a : I0 v n) (m : Fin n → ℤ) : tA (eI v (a, m)) = tA a.1 * (finitePlaceEmbeddingGL v (tμ n v m)).2 := gl_ext fun w => by
  rw [indexEquiv_apply, map_mul, cp_tA_eq_torus_element, cp_tA_eq_torus_element, Finsupp.add_apply]
  by_cases e : w = v
  · subst e
    rw [cp_jF_snd, a.2, Finsupp.single_eq_same, add_zero, SymplecticTransfer.tμ_zero, one_mul]
  · rw [localComponent_finiteEmbedding_of_ne₂ e, Finsupp.single_eq_of_ne e, zero_add, mul_one]
theorem mB {r : GF K n →* GF K n} (h : Sp v r) {f : GF K n → ℝ≥0∞} (hf : Measurable f) (b : GF K n) (w : GLv (Fin n) v) :
    Measurable fun q : Kf K (Fin n) × IntegralGLSubgroup v (Fin n) => f (b * r q.1.1 * (finitePlaceEmbeddingGL v (w * q.2.1)).2) := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgF
  have := sf.hasCompactOpenSubgroupBasis_local v
  refine hf.comp (Continuous.measurable ?_)
  have c := h.c
  exact (continuous_const.mul (c.comp (continuous_subtype_val.comp continuous_fst))).mul
    (jc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
theorem cell {r : GF K n →* GF K n} (h : Sp v r) {f : GF K n → ℝ≥0∞} (hf : Measurable f) :
    ∑' a : IwasawaCellIndex K n, dA a * ∫⁻ k : Kf K (Fin n), f (tA a * k.1) ∂normalizedHaar _ univ =
      ∑' a : I0 v n, dA a.1 * ∫⁻ k : Kf K (Fin n), ∫⁻ p, f (tA a.1 * r k.1 * (finitePlaceEmbeddingGL v p).2) ∂mN n v ∂normalizedHaar _ univ := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgF
  have := sf.hasCompactOpenSubgroupBasis_local v
  obtain ⟨a1, a2, a3⟩ := normalizedHaar_finiteCompact_properties (K := K) (n := n)
  obtain ⟨b1, b2⟩ := pHv (v := v) (n := n)
  rw [← (eI v).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  have m1 : ∀ k : Kf K (Fin n), Measurable fun p : GLv (Fin n) v => f (tA a.1 * r k.1 * (finitePlaceEmbeddingGL v p).2) := fun k =>
    hf.comp (Continuous.measurable (continuous_const.mul jc))
  have step : ∀ m, dA (eI v (a, m)) * ∫⁻ k : Kf K (Fin n), f (tA (eI v (a, m)) * k.1) ∂normalizedHaar _ univ =
      dA a.1 * (ENNReal.ofReal (δnh v m ^ 2)⁻¹ * ∫⁻ k : Kf K (Fin n), ∫⁻ u : IntegralGLSubgroup v (Fin n),
        f (tA a.1 * r k.1 * (finitePlaceEmbeddingGL v (tμ n v m * u.1)).2) ∂normalizedHaar _ univ ∂normalizedHaar _ univ) := fun m => by
    rw [dA_eI_eq_mul, tA_eI_eq_mul, avg h hf, mul_assoc]
  simp only [step, LocalHarmonicAnalysis.MirabolicRankinSelberg.lm _ (m1 _)]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [lintegral_tsum]
  · refine tsum_congr fun m => ?_
    rw [lintegral_const_mul]
    exact (mB h hf (tA a.1) _).lintegral_prod_right'
  · intro m
    exact ((mB h hf (tA a.1) _).lintegral_prod_right'.const_mul _).aemeasurable
end CyclicBaseChange.E.S.LocalIntegrationFirst
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf gl_ext cp_jF_snd localComponent_finiteEmbedding_of_ne₂ Kf_compact continuous_localComponent₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsAdelicUnipotentInvariant IsRationalFundamentalDomain IsSec)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA dA wt iwasawaTorusElement_add cp_tA_eq_torus_element wt_pos wt_single_add)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open SymplecticTransfer (IntegralGLSubgroup tμ normalizedHaar δnh)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E.S.LocalIntegrationFirst
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem sN : SFinite (mN n v) := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.hasCompactOpenSubgroupBasis_local v
  obtain ⟨b1, b2⟩ := pHv (v := v) (n := n)
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mN]; infer_instance
theorem mPhi {f : G K n → ℝ≥0∞} (hf : Measurable f) : Measurable fun z : G K n => ∫⁻ p, f (z * finitePlaceEmbeddingGL v p) ∂mN n v := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.hasCompactOpenSubgroupBasis_local v
  have := sN (v := v) (n := n)
  refine Measurable.lintegral_prod_right' (f := fun q : G K n × GLv (Fin n) v => f (q.1 * finitePlaceEmbeddingGL v q.2)) (hf.comp (Continuous.measurable ?_))
  exact continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp continuous_snd)
theorem dec {μ : Measure (G K n)} {D : Set (G K n)} (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (v : Pl K) :
    ∃ Λ : Measure (G K n), SFinite Λ ∧ (∀ᵐ z ∂Λ, cp v z.2 = 1) ∧ ∀ f : G K n → ℝ≥0∞, Measurable f → IsAdelicUnipotentInvariant f →
      ∫⁻ g in D, f g ∂μ = ∫⁻ z, ∫⁻ p, f (z * finitePlaceEmbeddingGL v p) ∂mN n v ∂Λ := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.lgF
  have := sf.lgI
  have := sf.hasCompactOpenSubgroupBasis_local v
  obtain ⟨a1, a2, a3⟩ := normalizedHaar_finiteCompact_properties (K := K) (n := n)
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K n).1
  obtain ⟨c, c0, c1, hc⟩ := RankinSelbergTheory.Eu.mid K n μ D ν hμ hD hν
  obtain ⟨r, cr, r1, r2⟩ := CyclicBaseChange.E.S.TwoVariableKernelExpansion.ex_r (n := n) v
  have h : Sp v r := ⟨cr, r1, r2⟩
  have := hν.1
  let T : I0 v n → ArchimedeanGL₃ K n × Kf K (Fin n) → G K n := fun a q => (q.1, tA a.1 * r q.2.1)
  have mT : ∀ a, Measurable (T a) := fun a => Continuous.measurable
    (continuous_fst.prodMk (continuous_const.mul (cr.comp (continuous_subtype_val.comp continuous_snd))))
  have cd : ∀ a : I0 v n, c * dA a.1 ≠ ⊤ := fun a => ENNReal.mul_ne_top c1 ENNReal.ofReal_ne_top
  refine ⟨Measure.sum fun a : I0 v n => (c * dA a.1).toNNReal • (ν.prod (normalizedHaar (Kf K (Fin n)) univ)).map (T a),
    inferInstance, ?_, fun f hf hN => ?_⟩
  · have mS : MeasurableSet {z : G K n | cp v z.2 = 1} :=
      (isClosed_eq ((continuous_localComponent₂ v).comp continuous_snd) continuous_const).measurableSet
    refine Measure.ae_sum_iff.2 fun a => Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (mT a).aemeasurable mS).2 (ae_of_all _ fun q => ?_)
    show cp v (tA a.1 * r q.2.1) = 1
    rw [map_mul, cp_tA_eq_torus_element, h.cp_eq_one_of_sp, a.2, SymplecticTransfer.tμ_zero, one_mul]
  · have mΦ := mPhi (v := v) hf
    have t : ∀ a : I0 v n, ∫⁻ z, (∫⁻ p, f (z * finitePlaceEmbeddingGL v p) ∂mN n v) ∂((c * dA a.1).toNNReal •
        (ν.prod (normalizedHaar (Kf K (Fin n)) univ)).map (T a)) =
        c * (dA a.1 * ∫⁻ x, ∫⁻ k, ∫⁻ p, f (T a (x, k) * finitePlaceEmbeddingGL v p) ∂mN n v ∂normalizedHaar _ univ ∂ν) := fun a => by
      have pq : Measurable fun q : ArchimedeanGL₃ K n × Kf K (Fin n) => ∫⁻ p, f (T a q * finitePlaceEmbeddingGL v p) ∂mN n v := mΦ.comp (mT a)
      rw [lintegral_smul_measure, lintegral_map mΦ (mT a), lintegral_prod _ pq.aemeasurable,
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (cd a), mul_assoc]
    have t2 : ∀ x, ∑' a : IwasawaCellIndex K n, dA a * ∫⁻ k : Kf K (Fin n), f (x, tA a * k.1) ∂normalizedHaar _ univ =
        ∑' a : I0 v n, dA a.1 * ∫⁻ k, ∫⁻ p, f (T a (x, k) * finitePlaceEmbeddingGL v p) ∂mN n v ∂normalizedHaar _ univ := fun x => by
      have mx : Measurable fun g : GF K n => f (x, g) := hf.comp (Continuous.measurable (continuous_const.prodMk continuous_id))
      rw [cell h mx]
      refine tsum_congr fun a => ?_
      congr 1
      refine lintegral_congr fun k => lintegral_congr fun p => ?_
      congr 1
      exact Prod.ext (mul_one x).symm rfl
    have mk : ∀ a : I0 v n, Measurable fun q : ArchimedeanGL₃ K n × Kf K (Fin n) => ∫⁻ p, f (T a q * finitePlaceEmbeddingGL v p) ∂mN n v := fun a =>
      mΦ.comp (mT a)
    rw [hc f hf hN, lintegral_sum_measure]
    simp only [t, t2]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [lintegral_tsum]
    · refine tsum_congr fun a => ?_
      rw [lintegral_const_mul]
      exact (mk a).lintegral_prod_right'
    · intro a
      exact ((mk a).lintegral_prod_right'.const_mul _).aemeasurable
end CyclicBaseChange.E.S.LocalIntegrationFirst
end
end
