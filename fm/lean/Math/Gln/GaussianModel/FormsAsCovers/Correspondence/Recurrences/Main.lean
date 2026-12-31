import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.IdentityNeighbourhood
import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.LipschitzFunctionals
noncomputable section
namespace FormsAsCovers.Close.Recurrence
open GaussianFoundations Filter Topology MeasureTheory FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} (R : Recurrence F) {Fr : DegOne F → Z} (c : IsChebotarev Fr)
include c

theorem finiteDimensional (lie : Z.Lie) : FiniteDimensional ℝ (Submodule.span ℝ {f | R.Holds Fr f}) := by
  have := Span.finiteDimensional R c lie
  have : Module.Finite ℝ (space R Fr) := .trans ℂ _
  rw [span_eq]
  let l : R.solutions Fr →ₗ[ℝ] space R Fr := ⟨⟨fun f => ⟨_, holds_iff.1 f.2⟩, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  exact .of_injective l fun f g e => by ext z; simpa [l] using congr(($e).1 z)

theorem finiteDimensional_solutions (lie : Z.Lie) : FiniteDimensional ℝ (R.solutions Fr) := span_eq (R := R) ▸ R.finiteDimensional c lie

open Polynomial in
theorem exists_weights : ∃ w : Weights, ∀ f, R.Holds Fr f → w.Recovers f := by
  choose μ h using fun L => exists_roots R c (Z.real (-L))
  let P (L) : ℂ[X] := ∏ i, (X - C ((Fin.cons 1 (μ L) : Fin _ → Circle) i : ℂ))
  have monic (L) : (P L).Monic := monic_prod_X_sub_C ..
  have deg (L) : (P L).natDegree = R.degree + 1 := by simp [P]
  have split (L) (a : ℕ → ℝ) (z : ((P L).sum fun j c => c * a j) = 0) :
      ∑ j : Fin (R.degree + 1), -((P L).coeff j.rev).re * a j.rev = a (R.degree + 1) := by
    rw [sum_over_range _ (by simp), Finset.sum_range_succ, (monic L).coeff_natDegree, deg, Finset.sum_range, ← Equiv.sum_comp Fin.revPerm] at z
    simpa [neg_eq_iff_add_eq_zero] using congr(($z).re)
  have bound (L) := coeff_bdd_of_roots_le (B := 1) (.id ℂ) (monic L) (IsAlgClosed.splits _) (deg L).le fun z m => by
    rw [Polynomial.map_id] at m
    obtain ⟨i, -, e⟩ := (isRoot_prod ..).1 (isRoot_of_mem_roots m)
    simp [← root_X_sub_C.1 e]
  simp only [Polynomial.map_id] at bound
  refine ⟨⟨R.degree + 1, fun L j => -((P L).coeff j.rev).re,
    ⟨_, fun L j => (abs_neg _).trans_le ((Complex.abs_re_le_norm _).trans (bound L _))⟩, fun L => ?_⟩, fun f k L σ => ?_⟩
  · simpa using split L 1 (by simpa [eval_eq_sum] using (by simp [P, Fin.prod_univ_succ] : (P L).eval 1 = 0))
  have z : aeval (act (Z.real (-L))) (P L) (fun z => f z) = 0 := by
    simp only [P, Fin.prod_univ_succ, Fin.cons_succ, map_mul, Module.End.mul_apply, h L _ (holds_iff.1 k), map_zero]
  have := split L (fun j => f (Z.real (-L) ^ j * (Z.real ((R.degree + 1) * L) * σ))) ((aeval_act _ _ (fun z => f z) _).symm.trans (congrFun z _))
  simp only [← mul_assoc (_ ^ _), ← Z.real_nat_mul, ← mul_assoc (Z.real _), ← Z.real_add] at this
  convert this using 1
  · refine Finset.sum_congr rfl fun (j : Fin (R.degree + 1)) _ => ?_
    rw [Z.real_comm]
    congr 4
    rw [Fin.val_rev, Nat.cast_sub j.2]; push_cast; ring
  · simp

theorem exists_lift (π : Z.Hom Y) (lie : Y.Lie) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ y in 𝓝 1, ∃ η, π η = y ∧
    ∀ f σ, R.Holds Fr f → (∀ z, |Z.pos z - Z.pos σ| ≤ 1 → |f z| ≤ 1) → |f (η * σ) - f σ| ≤ ε := by
  filter_upwards [eventually_small R c π lie (half_pos pos), (Y.continuous_pos.tendsto' 1 0 Y.pos_one).eventually (eventually_real R c (half_pos pos))]
    with y ⟨η, s, e⟩ r
  refine ⟨Z.real (Y.pos y) * η, by simp [e], fun f σ h b => ?_⟩
  have x := r _ (right_mem (holds_iff.1 h) (η * σ)) fun t l => by simpa using b _ (by simpa [s.1])
  have y := s.2 _ (right_mem (holds_iff.1 h) σ) 1 fun g p => by simpa using b _ (by simp [p])
  have := norm_add_le_of_le x y
  simp only [one_mul, mul_one, sub_add_sub_cancel, add_halves, ← mul_assoc] at this
  exact_mod_cast this

theorem exists_profile (lie : Z.Lie) {U : Set Z} (n : U ∈ 𝓝 1) : ∃ φ : Z → ℝ, (∃ K, LipschitzWith K φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    ∫ z, φ z = 1 ∧ ∀ f σ, R.Holds Fr f → ∫ z, Z.shift σ φ z * f z = f σ := by
  have := R.finiteDimensional_solutions c lie
  obtain ⟨K, n, closed, sub⟩ := exists_mem_nhds_isClosed_subset n
  let W := R.solutions Fr ⊔ ℝ ∙ 1
  have w : W ≤ continuousSubmodule Z ℝ ℝ := sup_le (fun _ h => h.1) ((Submodule.span_singleton_le_iff_mem ..).2 continuous_const)
  let B := lipschitzCompactSupport.pairing (P := lipschitzCompactSupport Z ⊓ .pi Kᶜ fun _ => ⊥) inf_le_left w
  obtain ⟨φ, e⟩ : LinearMap.proj 1 ∘ₗ W.subtype ∈ LinearMap.range B := by
    rw [← (LinearMap.range B).span_eq]
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := B) fun f h => abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
    have d : Continuous f.1 := w f.2
    obtain ⟨φ, m, nn, s, o⟩ := lipschitzCompactSupport.exists_bump (inter_mem n (d.tendsto 1 (Metric.closedBall_mem_nhds _ p)))
    have : ∫ z, φ z * f.1 z = 0 := (Submodule.mem_iInf _).1 h ⟨φ, m, fun z k => image_eq_zero_of_notMem_tsupport fun a => k (s a).1⟩
    simpa [this] using lipschitzCompactSupport.abs_mean_sub_le m nn o d (a := f.1 1) fun z a => (s a).2
  have e {f} (m : f ∈ W) : ∫ z, φ.1 z * f z = f 1 := congr($e ⟨f, m⟩)
  refine ⟨φ, φ.2.1.1, φ.2.1.2, (closure_minimal (Function.support_subset_iff'.2 φ.2.2) closed).trans sub,
    by simpa using e (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), fun f σ h => ?_⟩
  rw [← integral_mul_right_eq_self _ σ]
  simpa [Flow.shift] using e (Submodule.mem_sup_left (h.right σ))

theorem exists_density (lie : Z.Lie) {t : (Z → ℝ) → ℝ} (m : IsMeasure t) (h : ∀ᶠ v in cofinite,
    {θ | IsConj (Fr v) θ} ⊆ closure {θ | ∀ ψ ∈ lipschitzCompactSupport Z, ((R.h v).sum fun j c => c * t fun z => ψ ((θ ^ j)⁻¹ * z)) = 0}) :
    ∃ g, R.Holds Fr g ∧ ∀ ψ ∈ lipschitzCompactSupport Z, t ψ = ∫ z, ψ z * g z := by
  have := R.finiteDimensional_solutions c lie
  have holds {χ} (k : χ ∈ lipschitzCompactSupport Z) : R.Holds Fr fun σ => t fun z => χ (σ⁻¹ * z) := ⟨m.continuous k, h.mono fun v s θ j σ => by
    refine closure_minimal (t := {θ | ((R.h v).sum fun j c => c * t fun z => χ ((θ ^ j * σ)⁻¹ * z)) = 0}) (fun θ e => ?_) ?_ (s j)
    · simpa [mul_assoc] using e _ (lipschitzCompactSupport.left k σ⁻¹)
    · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul <| Complex.continuous_ofReal.comp <|
        (m.continuous k).comp (f := fun θ => θ ^ j * σ) (by fun_prop)) continuous_const⟩
  let B := lipschitzCompactSupport.pairing (W := R.solutions Fr) le_rfl fun _ h => h.1
  let l : lipschitzCompactSupport Z →ₗ[ℝ] ℝ := ⟨⟨(t ·), fun φ ψ => m.add _ φ.2 _ ψ.2⟩, fun c ψ => m.smul c _ ψ.2⟩
  let b := Module.finBasis ℝ (R.solutions Fr)
  obtain ⟨g, e⟩ : l ∈ LinearMap.range B.flip := Submodule.span_le.2 (Set.range_comp_subset_range b B.flip) <|
    mem_span_of_iInf_ker_le_ker fun ψ z => have : B ψ = 0 := b.ext ((Submodule.mem_iInf _).1 z); m.eq_zero ψ.2 fun _ k => congr($this ⟨_, holds k⟩)
  exact ⟨g, g.2, fun ψ k => congr($e.symm ⟨ψ, k⟩)⟩

theorem exists_continuous (lie : Z.Lie) {f : Z → ℝ} (i : LocallyIntegrable f)
    (h : ∀ᶠ v in cofinite, {θ | IsConj (Fr v) θ} ⊆ closure {θ | ∀ᵐ σ, ((R.h v).sum fun j c => c * f (θ ^ j * σ)) = 0}) :
    ∃ g, R.Holds Fr g ∧ f =ᵐ[volume] g := by
  have m : IsMeasure fun ψ => ∫ z, ψ z * f z := ⟨fun φ a ψ b => by simp [add_mul, integral_add (lipschitzCompactSupport.integrable a i) (lipschitzCompactSupport.integrable b i)],
    by simp [mul_assoc, integral_const_mul], fun K k => ⟨∫ z in K, ‖f z‖, fun ψ _ s b => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z n => by simp [image_eq_zero_of_notMem_tsupport (mt (@s z) n)]]
      exact norm_integral_le_of_norm_le (f := fun z => ψ z * f z) (i.integrableOn_isCompact k).norm
        (.of_forall fun z => (norm_mul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) (b z)))⟩⟩
  obtain ⟨g, k, e⟩ := R.exists_density c lie m <| h.mono fun v s => s.trans <| closure_mono fun θ z ψ m => by
    have e (x : Z) : ∫ z, ψ (x⁻¹ * z) * f z = ∫ z, ψ z * f (x * z) := by rw [← integral_mul_left_eq_self _ x]; simp
    have j (x : Z) : Integrable fun z => ψ z * f (x * z) := by simpa using (lipschitzCompactSupport.integrable (lipschitzCompactSupport.left m x⁻¹) i).comp_mul_left x
    simp only [e, Polynomial.sum, ← integral_complex_ofReal, ← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_eq_zero_of_ae (Eventually.mono z fun σ (e : ∑ _ ∈ _, _ = _) => ?_)
      simp only [Complex.ofReal_mul, mul_left_comm _ (ψ σ : ℂ), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ e
    · exact fun _ _ => (j _).ofReal.const_mul _
  refine ⟨g, k, (lipschitzCompactSupport.ae_eq_zero (i.sub k.1.locallyIntegrable) fun φ m => ?_).mono fun _ => sub_eq_zero.1⟩
  simp [mul_sub, integral_sub (lipschitzCompactSupport.integrable m i) (lipschitzCompactSupport.integrable m k.1.locallyIntegrable), e φ m]
end FormsAsCovers.Close.Recurrence
