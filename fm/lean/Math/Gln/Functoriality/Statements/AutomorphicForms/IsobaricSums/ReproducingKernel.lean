import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
section
open MeasureTheory Complex ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.Proj1
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
def haarL2Pairing (f g : H → ℂ) : ℂ := ∫ k, conj (f k) * g k ∂μ
theorem integ {E : Type} [NormedAddCommGroup E] {f : H → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem haarL2Pairing_self {f : H → ℂ} (hf : Continuous f) : haarL2Pairing μ f f = ((∫ k, ‖f k‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [haarL2Pairing, Complex.conj_mul', ← Complex.ofReal_pow]
  exact integral_ofReal
theorem haarL2Pairing_def {f : H → ℂ} (hf : Continuous f) (h : haarL2Pairing μ f f = 0) : f = 0 := by
  rw [haarL2Pairing_self μ hf] at h
  have h1 : ∫ k, ‖f k‖ ^ 2 ∂μ = 0 := by exact_mod_cast h
  have h2 := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖f k‖) (integ μ (hf.norm.pow 2))).1 h1
  have h3 : (fun k => ‖f k‖ ^ 2) = fun _ => (0 : ℝ) := (Continuous.ae_eq_iff_eq μ (hf.norm.pow 2) continuous_const).1 h2
  funext k
  have := congrFun h3 k
  simpa using this
theorem haarL2Pairing_add {f f' g : H → ℂ} (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) :
    haarL2Pairing μ (f + f') g = haarL2Pairing μ f g + haarL2Pairing μ f' g := by
  simp only [haarL2Pairing, Pi.add_apply, map_add, add_mul]
  exact integral_add (integ μ ((Complex.continuous_conj.comp hf).mul hg))
    (integ μ ((Complex.continuous_conj.comp hf').mul hg))
theorem haarL2Pairing_smul (c : ℂ) (f g : H → ℂ) : haarL2Pairing μ (c • f) g = conj c * haarL2Pairing μ f g := by
  simp only [haarL2Pairing, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  exact integral_const_mul _ _
theorem haarL2Pairing_conj (f g : H → ℂ) : conj (haarL2Pairing μ g f) = haarL2Pairing μ f g := by
  rw [haarL2Pairing, haarL2Pairing, ← integral_conj]
  congr 1
  funext k
  simp [mul_comm]
theorem exists_orthonormal_expansion (T : Submodule ℂ (H → ℂ)) (fd : FiniteDimensional ℂ T) (hc : ∀ F ∈ T, Continuous F) :
    ∃ (m : ℕ) (τ : Fin m → H → ℂ), (∀ j, τ j ∈ T) ∧ ∀ F ∈ T, ∀ x, F x = ∑ j, haarL2Pairing μ (τ j) F * τ j x := by
  let cd : InnerProductSpace.Core ℂ T :=
    { inner := fun x y => haarL2Pairing μ x y
      conj_inner_symm := fun x y => haarL2Pairing_conj μ _ _
      re_inner_nonneg := fun x => by
        rw [haarL2Pairing_self μ (hc _ x.2), RCLike.re_to_complex, Complex.ofReal_re]
        exact integral_nonneg fun k => by positivity
      add_left := fun x y z => haarL2Pairing_add μ (hc _ x.2) (hc _ y.2) (hc _ z.2)
      smul_left := fun x y r => haarL2Pairing_smul μ r _ _
      definite := fun x h => Subtype.ext (haarL2Pairing_def μ (hc _ x.2) h) }
  letI : NormedAddCommGroup T := @InnerProductSpace.Core.toNormedAddCommGroup ℂ T _ _ _ cd
  letI : InnerProductSpace ℂ T := InnerProductSpace.ofCore cd.toCore
  let b := stdOrthonormalBasis ℂ T
  refine ⟨Module.finrank ℂ T, fun j => (b j : H → ℂ), fun j => (b j).2, fun F hF x => ?_⟩
  have h := congrArg (fun v : T => (v : H → ℂ) x) (b.sum_repr' ⟨F, hF⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

theorem haarL2Pairing_sum {m : ℕ} (c : Fin m → ℂ) (f : Fin m → H → ℂ) (g : H → ℂ) (hf : ∀ j, Continuous (f j))
    (hg : Continuous g) : haarL2Pairing μ (∑ j, c j • f j) g = ∑ j, conj (c j) * haarL2Pairing μ (f j) g := by
  simp only [haarL2Pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [integral_finset_sum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext k
    ring
  · exact integ μ ((continuous_const.mul (Complex.continuous_conj.comp (hf j))).mul hg)
theorem haarL2Pairing_sub {f f' g : H → ℂ} (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) :
    haarL2Pairing μ (f - f') g = haarL2Pairing μ f g - haarL2Pairing μ f' g := by
  simp only [haarL2Pairing, Pi.sub_apply, map_sub, sub_mul]
  exact integral_sub (integ μ ((Complex.continuous_conj.comp hf).mul hg))
    (integ μ ((Complex.continuous_conj.comp hf').mul hg))
variable [μ.IsMulLeftInvariant]
theorem haarL2Pairing_left (κ : H) (f g : H → ℂ) : haarL2Pairing μ (fun x => f (κ⁻¹ * x)) g = haarL2Pairing μ f (fun x => g (κ * x)) := by
  rw [haarL2Pairing, haarL2Pairing, ← integral_mul_left_eq_self _ κ]
  simp only [inv_mul_cancel_left]
theorem kern (T : Submodule ℂ (H → ℂ)) (hc : ∀ F ∈ T, Continuous F)
    (hl : ∀ F ∈ T, ∀ k, (fun x => F (k * x)) ∈ T) {m : ℕ} (τ : Fin m → H → ℂ) (hτ : ∀ j, τ j ∈ T)
    (hr : ∀ F ∈ T, ∀ x, F x = ∑ j, haarL2Pairing μ (τ j) F * τ j x) (κ k : H) :
    ∑ j, τ j 1 * conj (τ j (κ⁻¹ * k)) = ∑ j, τ j κ * conj (τ j k) := by
  have ct : ∀ j, Continuous (τ j) := fun j => hc _ (hτ j)
  have ctl : ∀ j, Continuous fun x => τ j (κ⁻¹ * x) := fun j => (ct j).comp (continuous_const.mul continuous_id)
  set D : H → ℂ := ∑ j, conj (τ j 1) • (fun x => τ j (κ⁻¹ * x)) - ∑ j, conj (τ j κ) • τ j with hDd
  have h1 : (∑ j, conj (τ j 1) • fun x => τ j (κ⁻¹ * x)) ∈ T := T.sum_mem fun j _ => T.smul_mem _ (hl _ (hτ j) _)
  have h2 : (∑ j, conj (τ j κ) • τ j) ∈ T := T.sum_mem fun j _ => T.smul_mem _ (hτ j)
  have hD : D ∈ T := T.sub_mem h1 h2
  have hz : ∀ F ∈ T, haarL2Pairing μ D F = 0 := fun F hF => by
    have cF := hc F hF
    rw [hDd, haarL2Pairing_sub μ (hc _ h1) (hc _ h2) cF,
      haarL2Pairing_sum μ _ _ _ ctl cF, haarL2Pairing_sum μ _ _ _ ct cF]
    simp only [Complex.conj_conj, haarL2Pairing_left]
    have e1 := hr _ (hl F hF κ) 1
    have e2 := hr F hF κ
    simp only [mul_one] at e1
    rw [sub_eq_zero]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
      (e1.symm.trans (e2.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)))
  have h0 := congrFun (haarL2Pairing_def μ (hc _ hD) (hz _ hD)) k
  rw [hDd] at h0
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h0
  have h1 := congrArg conj h0
  simpa only [map_sum, map_mul, Complex.conj_conj] using h1
end IsobaricSumTheory.Proj1
end
end
section
open MeasureTheory Complex ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.Proj2
open IsobaricSumTheory.Proj1
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
def reproducingKernelOfBasis {m : ℕ} (τ : Fin m → H → ℂ) (k : H) : ℂ := ∑ j, τ j 1 * conj (τ j k)
theorem eps_cont {m : ℕ} (τ : Fin m → H → ℂ) (hτc : ∀ j, Continuous (τ j)) : Continuous (reproducingKernelOfBasis τ) :=
  continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_conj.comp (hτc j))
theorem integral_reproducingKernel_mul {m : ℕ} (τ : Fin m → H → ℂ) (hτc : ∀ j, Continuous (τ j)) (F : H → ℂ) (hF : Continuous F)
    (hr : ∀ x, F x = ∑ j, haarL2Pairing μ (τ j) F * τ j x) : ∫ k, reproducingKernelOfBasis τ k * F k ∂μ = F 1 := by
  simp only [reproducingKernelOfBasis, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ?_, hr 1]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, haarL2Pairing, mul_comm]
  · exact integ μ ((continuous_const.mul (Complex.continuous_conj.comp (hτc j))).mul hF)
theorem left_mem [μ.IsMulLeftInvariant] (T : Submodule ℂ (H → ℂ)) (hc : ∀ F ∈ T, Continuous F)
    (hl : ∀ F ∈ T, ∀ k, (fun x => F (k * x)) ∈ T) {m : ℕ} (τ : Fin m → H → ℂ) (hτ : ∀ j, τ j ∈ T)
    (hr : ∀ F ∈ T, ∀ x, F x = ∑ j, haarL2Pairing μ (τ j) F * τ j x) (f : H → ℂ) (hf : AEStronglyMeasurable f μ)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) : (fun κ => ∫ k, reproducingKernelOfBasis τ k * f (κ * k) ∂μ) ∈ T := by
  have hτc : ∀ j, Continuous (τ j) := fun j => hc _ (hτ j)
  have e : (fun κ => ∫ k, reproducingKernelOfBasis τ k * f (κ * k) ∂μ) = ∑ j, (∫ k, conj (τ j k) * f k ∂μ) • τ j := by
    funext κ
    have h1 := integral_mul_left_eq_self (μ := μ) (fun k => reproducingKernelOfBasis τ (κ⁻¹ * k) * f k) κ
    simp only [inv_mul_cancel_left] at h1
    rw [h1]
    simp only [reproducingKernelOfBasis, kern μ T hc hl τ hτ hr κ, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_assoc]
      rw [integral_const_mul, mul_comm]
    · exact (integ μ (continuous_const.mul
        (Complex.continuous_conj.comp (hτc j)))).mul_bdd hf (ae_of_all _ hB)
  rw [e]
  exact T.sum_mem fun j _ => T.smul_mem _ (hτ j)
theorem fin_comb {X : Type} (Φ : H → X → ℂ) [FiniteDimensional ℂ (Submodule.span ℂ (Set.range Φ))]
    (hΦ : ∀ x, Continuous fun k => Φ k x) (ε : H → ℂ) (hε : Continuous ε) :
    ∃ c : H →₀ ℂ, ∀ x, ∫ k, ε k * Φ k x ∂μ = c.sum fun h z => z * Φ h x := by
  obtain ⟨m', t, c, hc⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion Φ
  let L : Fin m' → H → ℂ := fun j k => (c j).sum fun x a => a * Φ k x
  have hL : ∀ j, Continuous (L j) := fun j => by
    simp only [L, Finsupp.sum]
    exact continuous_finset_sum _ fun x _ => continuous_const.mul (hΦ x)
  have hk : ∀ k x, Φ k x = ∑ j, L j k * Φ (t j) x := fun k x => by
    have := congrFun (hc (Φ k) (Submodule.subset_span ⟨k, rfl⟩)) x
    rw [this, Finset.sum_apply]
    rfl
  have hv : (fun x => ∫ k, ε k * Φ k x ∂μ) ∈ Submodule.span ℂ (Set.range Φ) := by
    have e : (fun x => ∫ k, ε k * Φ k x ∂μ) = ∑ j, (∫ k, ε k * L j k ∂μ) • Φ (t j) := by
      funext x
      have e1 : (fun k => ε k * Φ k x) = fun k => ∑ j, ε k * L j k * Φ (t j) x := funext fun k => by
        rw [hk k x, Finset.mul_sum]
        simp only [mul_assoc]
      rw [e1, integral_finsetSum _ fun j _ => ?_]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
      · exact integ μ ((hε.mul (hL j)).mul continuous_const)
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t j, rfl⟩)
  obtain ⟨c', hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨c', fun x => ?_⟩
  have h1 := congrFun hc' x
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  exact h1.symm
end IsobaricSumTheory.Proj2
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology ComplexConjugate
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
namespace Proj
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def coordinateFunctionEmbedding {k : ℕ} (i : Fin k) : (G K n → ℂ) →ₗ[ℂ] (Fin k × G K n → ℂ) where
  toFun f p := if p.1 = i then f p.2 else 0
  map_add' f f' := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
theorem fd_span {k : ℕ} (φ : Fin k → Fa K n) (hφ : ∀ i, IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) (φ i)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (y : StandardMaximalCompactAdelic K n) (p : Fin k × G K n) => φ p.1 (p.2 * y.1))) := by
  let V : Fin k → Submodule ℂ (G K n → ℂ) := fun i => Submodule.span ℂ ((fun y => rt y (φ i)) '' (StandardMaximalCompactAdelic K n : Set (G K n)))
  haveI : ∀ i, FiniteDimensional ℂ (V i) := hφ
  haveI : ∀ i, FiniteDimensional ℂ ((V i).map (coordinateFunctionEmbedding i)) := fun i => inferInstance
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ i, (V i).map (coordinateFunctionEmbedding i)) (Submodule.span_le.2 ?_)
  rintro _ ⟨y, rfl⟩
  have e : (fun (p : Fin k × G K n) => φ p.1 (p.2 * y.1)) = ∑ i, coordinateFunctionEmbedding i (rt y.1 (φ i)) := by
    funext p
    simp only [Finset.sum_apply, coordinateFunctionEmbedding, LinearMap.coe_mk, AddHom.coe_mk, rt]
    rw [Finset.sum_ite_eq]
    simp
  change (fun (p : Fin k × G K n) => φ p.1 (p.2 * y.1)) ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨y.1, y.2, rfl⟩))
end Proj

set_option synthInstance.maxHeartbeats 200000 in
open Proj1 Proj2 in
theorem proj_main : Proj := by
  intro hB hO K _ _ n T hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcpt, -⟩ := hB K n
  haveI : CompactSpace (StandardMaximalCompactAdelic K n) := isCompact_iff_compactSpace.1 hcpt
  haveI : T2Space (StandardMaximalCompactAdelic K n) := inferInstance
  haveI : R1Space (StandardMaximalCompactAdelic K n) := T2Space.r1Space
  haveI : LocallyCompactSpace (StandardMaximalCompactAdelic K n) := WeaklyLocallyCompactSpace.locallyCompactSpace
  let μ : Measure (StandardMaximalCompactAdelic K n) := Measure.haar
  haveI : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  obtain ⟨m, τ, hτ, hr⟩ := exists_orthonormal_expansion μ T hT.fd hT.cont
  have hτc : ∀ j, Continuous (τ j) := fun j => hT.cont _ (hτ j)
  have hec := eps_cont τ hτc
  let e : Oper (G K n) :=
    { Z := StandardMaximalCompactAdelic K n
      ν := μ
      sf := inferInstance
      a := reproducingKernelOfBasis τ
      ma := hec.measurable
      int := integ μ hec
      j := Subtype.val
      mj := measurable_subtype_coe
      C := StandardMaximalCompactAdelic K n
      cpt := hcpt
      supp := fun z _ => z.2 }
  have hact : ∀ φ g, e.act φ g = ∫ z, reproducingKernelOfBasis τ z * φ (g * z.1) ∂μ := fun φ g => rfl
  refine ⟨e, fun φ hφ a => ?_, fun φ hφc hφT => ?_, fun k φ hφ => ?_⟩
  · obtain ⟨b, hb⟩ := hφ.2 _ ((isCompact_univ (X := StandardMaximalCompactAdelic K n)).image (continuous_const.mul continuous_subtype_val))
    have hm : Measurable fun k : StandardMaximalCompactAdelic K n => φ (a * k.1) :=
      hφ.1.comp (continuous_const.mul continuous_subtype_val).measurable
    have := left_mem μ T hT.cont hT.left τ hτ hr (fun k : StandardMaximalCompactAdelic K n => φ (a * k.1)) hm.aestronglyMeasurable b
      (fun k => hb _ ⟨k, trivial, rfl⟩)
    convert this using 2 with κ
    rw [hact]
    simp only [Subgroup.coe_mul, mul_assoc]
  · funext g
    rw [hact]
    have := integral_reproducingKernel_mul μ τ hτc (fun z : StandardMaximalCompactAdelic K n => φ (g * z.1)) (hφc.comp (continuous_const.mul continuous_subtype_val))
      (hr _ (hφT g))
    rw [this]
    simp
  · haveI := Proj.fd_span φ fun i => (hφ i).2
    obtain ⟨c, hc⟩ := fin_comb μ (fun (y : StandardMaximalCompactAdelic K n) (p : Fin k × G K n) => φ p.1 (p.2 * y.1))
      (fun p => (hφ p.1).1.comp (continuous_const.mul continuous_subtype_val)) (reproducingKernelOfBasis τ) hec
    refine ⟨c, fun i => funext fun g => ?_⟩
    rw [hact, hc (i, g)]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt]
end IsobaricSumTheory
end
end
