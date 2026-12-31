import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.UnitGroupHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.Euclidean

open Filter MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.TwistedTrace.BumpAutocorrelation
open GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
open GeneralLinearForms.ArchimedeanModels (LpF)

def ProductKernelSpan (K K' : Set A) : Submodule ℂ (A → A → ℂ) := Submodule.span ℂ {Ψ | ∃ b L, Good K b ∧ Good K' L ∧ Ψ = fun t y => b y * L (y * t)}

variable {K K' : Set A}

theorem ProductKernelSpan.sm {Ψ : A → A → ℂ} (h : Ψ ∈ ProductKernelSpan K K') (t : A) : ContDiff ℝ ∞ (Ψ t) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨b, L, hb, hL, rfl⟩ := h; exact hb.1.mul (hL.1.comp (contDiff_id.mul contDiff_const))
  | zero => exact contDiff_const
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.const_smul c

theorem ProductKernelSpan.der (hU : K ⊆ {y | IsUnit y}) {Ψ : A → A → ℂ} (h : Ψ ∈ ProductKernelSpan K K') (v : A) : (fun t => D v (Ψ t)) ∈ ProductKernelSpan K K' := by
  induction h using Submodule.span_induction with
  | zero => convert (ProductKernelSpan K K').zero_mem; funext y; simp [D]
  | add Ψ Ψ' h1 h2 h h' =>
    convert (ProductKernelSpan K K').add_mem h h'; funext y
    simp [D, fderiv_add ((ProductKernelSpan.sm h1 _).differentiable (by simp) y) ((ProductKernelSpan.sm h2 _).differentiable (by simp) y)]
  | smul c Ψ h1 h =>
    convert (ProductKernelSpan K K').smul_mem c h; funext y
    simp [D, fderiv_const_smul ((ProductKernelSpan.sm h1 _).differentiable (by simp) y)]
  | mem _ h =>
    obtain ⟨b, L, hb, hL, rfl⟩ := h
    have e := Module.finBasis ℝ A
    have hc : ∀ i, ContDiffOn ℝ ∞ (fun y : A => ((e.coord i (v * Ring.inverse y) : ℝ) : ℂ)) {y | IsUnit y} := fun i => by
      rintro _ ⟨g, rfl⟩
      exact ((Complex.ofRealCLM.contDiff.comp (LinearMap.toContinuousLinearMap (e.coord i)).contDiff).contDiffAt.comp _
        (contDiffAt_const.mul (contDiffAt_ringInverse ℝ g))).contDiffWithinAt
    have hL' : ∀ i, Good K' fun z => fderiv ℝ L z (e i * z) := fun i => ⟨(hL.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.mul contDiff_id),
      by
        refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ (f := L)).trans hL.2)
        intro x hx h0
        exact hx (by simp only [h0]; rfl)⟩
    have hm := (ProductKernelSpan K K').add_mem (Submodule.subset_span ⟨_, _, hb.D v, hL, rfl⟩)
      ((ProductKernelSpan K K').sum_mem (t := Finset.univ) fun i _ => Submodule.subset_span ⟨_, _, Good.mul Units.isOpen hU le_rfl hb (hc i), hL' i, rfl⟩)
    convert hm using 1
    funext t y
    have hs : ContDiff ℝ ∞ fun y => L (y * t) := hL.1.comp (contDiff_id.mul contDiff_const)
    rw [D_mul isOpen_univ hb.1.contDiffOn hs.contDiffOn v (Set.mem_univ y)]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    by_cases hy : IsUnit y
    · have h1 : D v (fun y => L (y * t)) y = fderiv ℝ L (y * t) (v * t) := by
        have := ((hL.1.differentiable (by simp) (y * t)).hasFDerivAt.comp y ((hasFDerivAt_id y).mul_const' t)).fderiv
        unfold D
        erw [this]; simp
      have h2 : v * t = ∑ i, e.coord i (v * Ring.inverse y) • (e i * (y * t)) := by
        simp only [← smul_mul_assoc, ← Finset.sum_mul, Module.Basis.coord_apply, e.sum_repr]
        rw [mul_assoc, Ring.inverse_mul_cancel_left _ _ hy]
      rw [h1, h2, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul, mul_assoc]
    · have : b y = 0 := (hb.ev hU hy).eq_of_nhds
      simp [this]

theorem ProductKernelSpan.iter (hU : K ⊆ {y | IsUnit y}) {Ψ : A → A → ℂ} (h : Ψ ∈ ProductKernelSpan K K') {d : ℕ} (e : Fin d → A) (m : ℕ) : (fun t => (LpF e)^[m] (Ψ t)) ∈ ProductKernelSpan K K' := by
  induction m with
  | zero => exact h
  | succ m ih =>
    convert (ProductKernelSpan K K').sub_mem ih ((ProductKernelSpan K K').sum_mem (t := Finset.univ) fun i _ => ProductKernelSpan.der hU (ProductKernelSpan.der hU ih (e i)) (e i)) using 1
    funext t y
    simp only [Function.iterate_succ_apply', Pi.sub_apply, Finset.sum_apply]
    rfl

def IsSmoothCompactSupportOnUnits (N : WithTop ℕ∞) (f : Aˣ → ℂ) : Prop := HasCompactSupport f ∧ ∃ F : A → ℂ, ContDiff ℝ N F ∧ ∀ g, f g = F g.val

theorem dm [MeasurableSpace Aˣ] [BorelSpace Aˣ] (ν : Measure Aˣ) [ν.IsHaarMeasure] : ∃ L, IsCompact L ∧ ∀ (N : ℕ) F, IsSmoothCompactSupportOnUnits ∞ F → ∃ (n : ℕ) (h l : Fin n → Aˣ → ℂ),
    (∀ i, IsSmoothCompactSupportOnUnits N (h i) ∧ Function.support (h i) ⊆ L ∧ IsSmoothCompactSupportOnUnits ∞ (l i)) ∧ ∀ t, F t = ∑ i, ∫ g, h i g * conj (l i (g * t)) ∂ν := by
  borelize A
  have := FiniteDimensional.proper_real A
  obtain ⟨χ, hU, hK, hχ, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Units.isOpen.mem_nhds (isUnit_one (M := A)))
  have hc0 : Good (tsupport χ) fun y => (χ y : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hχ, tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero χ⟩
  replace hK : IsCompact (tsupport χ) := hK
  generalize tsupport χ = K at hU hK hc0
  refine ⟨_, cpt_pre hK hU, fun N F ⟨hF, F₀, hF₀, e₀⟩ => ?_⟩
  obtain ⟨K', F', hK', hU', hF', eF⟩ := exists_extension_by_zero_of_testFunction hF hF₀ e₀
  obtain ⟨δ, hδ, hν⟩ := haar (Measure.addHaar : Measure A) ν
  obtain ⟨d, m, e, G, hG, hf⟩ := GeneralLinearForms.Proofs₂.DixmierMalliavinEuclidean.main A Measure.addHaar inferInstance 1 N
  have h0 : (fun t y => (χ y : ℂ) * F' (y * t)) ∈ ProductKernelSpan K K' := Submodule.subset_span ⟨_, _, hc0, hF', rfl⟩
  obtain ⟨n, c, Ψ, hΨ⟩ := Submodule.mem_span_set'.1 (ProductKernelSpan.iter hU h0 e m)
  choose b L hb hL eΨ using fun i => (Ψ i).2
  have hg := fun i => Good.mul Units.isOpen hU le_rfl (hb i) hδ
  have hs : ∀ i, tsupport (fun y => c i * G y * (b i y * δ y)) ⊆ K := fun i => (tsupport_mul_subset_right (f := fun y => c i * G y)).trans (hg i).2
  refine ⟨n, fun i g => c i * G g.val * (b i g.val * δ g.val), fun i g => conj (L i g.val), fun i => ⟨⟨cs_of hK hU (hs i), _,
    (contDiff_const.mul hG).mul ((hg i).1.of_le (by exact_mod_cast le_top)), fun _ => rfl⟩, fun g hg => hs i (subset_tsupport _ hg),
    (cs_of hK' hU' (hL i).2).comp_left (map_zero (starRingEnd ℂ)), _, Complex.conjCLE.contDiff.comp (hL i).1, fun _ => rfl⟩, fun t => ?_⟩
  have h3 := hf _ (ProductKernelSpan.sm h0 t.val) (hK.of_isClosed_subset (isClosed_tsupport _) ((tsupport_mul_subset_left (g := fun y => F' (y * t.val))).trans hc0.2))
  have h4 := congrFun hΨ t.val
  beta_reduce at h3 h4
  rw [← h4, h1, one_mul, Complex.ofReal_one, one_mul, ← eF] at h3
  simp only [eΨ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h3
  have h5 : ∀ i y, G y * (c i * (b i y * L i (y * t.val))) ≠ 0 → y ∈ K := fun i y h => (hb i).2 (subset_tsupport _ fun h' => h (by simp [h']))
  rw [h3, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hν _ fun y h => hU (h5 i y h)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [Complex.conj_conj, Units.val_mul]; ring
  · intro i _
    have := hG.continuous; have := (hb i).1.continuous; have := (hL i).1.continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro hK fun y hy => by_contra fun h => hy (h5 i y h))

end GeneralLinearForms.TwistedTrace.BumpAutocorrelation
