import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open Complex Filter Polynomial Module LinearMap
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.MackeyLc
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem nilpotent (A : Module.End ℂ V) (h : ∀ j, trace ℂ V (A ^ (j + 1)) = 0) : IsNilpotent A := by
  obtain ⟨q, hq, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = k at hq
  rw [C_0, sub_zero] at hq hd
  obtain ⟨a, b, e⟩ : IsCoprime ((X : ℂ[X]) ^ (k + 1)) q := (irreducible_X.coprime_iff_not_dvd.2 hd).pow_left
  have z : aeval A (X ^ k * q) = 0 := hq ▸ A.aeval_self_charpoly
  have t (a : ℂ[X]) : trace ℂ V (aeval A (a * X ^ (k + 1))) = 0 := by
    induction a using Polynomial.induction_on' with
    | add p r hp hr => rw [add_mul, map_add, map_add, hp, hr, add_zero]
    | monomial i c => rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def, map_smul, ← add_assoc, h, smul_zero]
  have i : IsIdempotentElem (aeval A (a * X ^ (k + 1))) := by
    have : a * X ^ (k + 1) * (a * X ^ (k + 1)) = a * X ^ (k + 1) - a * b * X * (X ^ k * q) := by linear_combination (a * X ^ (k + 1)) * e
    rw [IsIdempotentElem, ← map_mul, this, map_sub, map_mul _ _ (X ^ k * q), z, mul_zero, sub_zero]
  have i0 : aeval A (a * X ^ (k + 1)) = 0 := by
    have := (IsIdempotentElem.isProj_range _ i).trace
    rw [t] at this
    exact range_eq_bot.1 (Submodule.finrank_eq_zero.1 (by exact_mod_cast this.symm))
  have : (X : ℂ[X]) ^ k = X ^ k * (a * X ^ (k + 1)) + b * (X ^ k * q) := by linear_combination -(X ^ k) * e
  exact ⟨k, by simpa only [map_add, map_mul _ (X ^ k) (a * _), map_mul _ b, i0, z, mul_zero, add_zero, map_pow, aeval_X] using congrArg (aeval A) this⟩

theorem kills (T : Module.End ℂ V) (N : Submodule ℂ V) (hN : ∀ x ∈ N, T x ∈ N) (h : ∀ x ∈ N, ∀ c : ℂ, c ≠ 0 → T x = c • x → x = 0) : ∀ x ∈ N, (T ^ finrank ℂ V) x = 0 := by
  have a : IsNilpotent (T.restrict hN) := by
    rw [LinearMap.isNilpotent_iff_charpoly]
    have m := (T.restrict hN).charpoly_monic
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic m, Multiset.eq_replicate_card.2 (show ∀ c ∈ (T.restrict hN).charpoly.roots, c = 0 from fun c hc => ?_)]
    · simp [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree]
    by_contra h0
    obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ c).2 ((mem_roots m.ne_zero).1 hc)).exists_hasEigenvector
    exact hx.2 (Subtype.ext (h x x.2 c h0 (congrArg Subtype.val hx.apply_eq_smul)))
  obtain ⟨k, hk⟩ := a
  intro x hx
  refine Module.End.ker_pow_le_ker_pow_finrank T k ?_
  rw [Module.End.pow_restrict] at hk
  exact congrArg Subtype.val (LinearMap.congr_fun hk ⟨x, hx⟩)

theorem trace_sum {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)] (ℓ : ∀ i, V →ₗ[ℂ] W i)
    (onto : ∀ i, Function.Surjective (ℓ i)) (T B : Module.End ℂ V) (c : ι → ℂ) (hc : Function.Injective c) (hT : ∀ i x, ℓ i (T x) = c i • ℓ i x)
    (ker : ∀ x (μ : ℂ), μ ≠ 0 → T x = μ • x → (∀ i, ℓ i x = 0) → x = 0) (Y : ∀ i, Module.End ℂ (W i)) (hY : ∀ i x, ℓ i ((B * T ^ finrank ℂ V) x) = Y i (ℓ i x)) :
    trace ℂ V (B * T ^ finrank ℂ V) = ∑ i, trace ℂ _ (Y i) := by
  choose r hr using fun i => (ℓ i).exists_rightInverse_of_surjective (range_eq_top.2 (onto i))
  have pw i k x : ℓ i ((T ^ k) x) = c i ^ k • ℓ i x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hT, ih, smul_smul, pow_succ']
  have ev i (p : ℂ[X]) x : ℓ i (aeval T p x) = p.eval (c i) • ℓ i x := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp [hp, hr, add_smul]
    | monomial k a => simp [aeval_monomial, pw, smul_smul]
  let s i : W i →ₗ[ℂ] V := aeval T (Lagrange.basis Finset.univ c i) ∘ₗ r i
  have s1 i y : ℓ i (s i y) = y := by
    simp only [s, comp_apply, ev]
    rw [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i), one_smul]; exact LinearMap.congr_fun (hr i) y
  have s0 i j (ne : i ≠ j) y : ℓ j (s i y) = 0 := by
    simp only [s, comp_apply, ev]
    rw [Lagrange.eval_basis_of_ne ne (Finset.mem_univ j), zero_smul]
  have kl := kills T (⨅ i, LinearMap.ker (ℓ i)) (fun x hx => by simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢; intro i; rw [hT, hx, smul_zero])
    fun x hx μ a b => ker x μ a b (by simpa using hx)
  have e : B * T ^ finrank ℂ V = ∑ i, ((B * T ^ finrank ℂ V) ∘ₗ s i) ∘ₗ ℓ i := by
    ext x
    have := kl (x - ∑ i, s i (ℓ i x)) (by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, map_sub, map_sum]
      intro j; rw [Finset.sum_eq_single j (fun i _ ne => s0 i j ne _) (by simp), s1, sub_self])
    rw [map_sub, sub_eq_zero] at this
    simp only [Module.End.mul_apply, LinearMap.sum_apply, comp_apply, ← map_sum]
    rw [this]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm']
  congr 1; ext y
  simp only [comp_apply, hY, s1]

theorem constant {ι : Type} [Fintype ι] {F : (ι → ℂ) → ℂ} (hF : Continuous F) (d : (ι → ℂ) → ℕ) (h : ∀ s, F s = d s) (s s') : d s = d s' := by
  have : Continuous d := (Nat.isClosedEmbedding_coe_real.isInducing.continuous_iff).2 ((continuous_re.comp hF).congr fun s => by simp [h])
  exact PreconnectedSpace.constant inferInstance this

theorem line {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (h : ∃ᶠ z in 𝓝[≠] z₀, f z = 0) (z) : f z = 0 :=
  (analyticOnNhd_univ_iff_differentiable.2 hf).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ z₀) h (Set.mem_univ z)

theorem entire_eq_zero_of_vanish_on_re {ι : Type} [Fintype ι] {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F) (x : ι → ℝ) (h : ∀ s, (∀ i, (s i).re = x i) → F s = 0) (s) : F s = 0 := by
  have a := line (f := fun z => F fun i => x i + (s i).im * I + z * (((s i).re - x i : ℝ) : ℂ)) (hF.comp (by fun_prop)) (z₀ := 0) ?_ 1
  · convert a using 2; ext i; apply Complex.ext <;> simp
  have t : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun y : ℝ => (y : ℂ) * I).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => by simpa using hy⟩
  exact t.frequently (.of_forall fun y => h _ fun i => by simp)

theorem unique {r : ℕ} {F : (Fin r → ℂ) → ℂ} (hF : Differentiable ℂ F) (l : Fin r → ℝ) (hl : ∀ i, l i ≠ 0) (w : Fin r → ℂ) (hw : ∀ i, w i ≠ 0)
    (h : ∀ s : Fin r → ℂ, (∀ i, ‖exp (s i * l i) * w i‖ = 1) → (Function.Injective fun A : Finset (Fin r) => ∏ i ∈ A, exp (s i * l i) * w i) → F s = 0) : F 0 = 0 := by
  let c (s : Fin r → ℂ) (A : Finset (Fin r)) := ∏ i ∈ A, exp (s i * l i) * w i
  let G (s : Fin r → ℂ) := ∏ p ∈ (Finset.univ : Finset (Finset (Fin r))).offDiag, (c s p.1 - c s p.2)
  have hG : Differentiable ℂ G := by unfold G c; fun_prop
  have G0 s : G s ≠ 0 ↔ Function.Injective (c s) := by
    simp only [G, Finset.prod_ne_zero_iff, Finset.mem_offDiag, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
    exact ⟨fun a A B e => by_contra fun n => a A B n e, fun a A B n => a.ne n⟩
  have z := entire_eq_zero_of_vanish_on_re (hF.mul hG) (fun i => -Real.log ‖w i‖ / l i) fun s hs => by
    refine mul_eq_zero.2 ((em (G s = 0)).symm.imp_left fun a => h s (fun i => ?_) ((G0 s).1 a))
    rw [norm_mul, norm_exp, re_mul_ofReal, hs, div_mul_cancel₀ _ (hl i), Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hw i)), inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw i))]
  let s₀ : Fin r → ℂ := fun i => log (2 ^ 2 ^ i.val / w i) / l i
  have g1 : G s₀ ≠ 0 := (G0 s₀).2 fun A B e => by
    have k A : c s₀ A = 2 ^ ∑ i ∈ A.map Fin.valEmbedding, 2 ^ i := by
      rw [Finset.sum_map, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_mul_cancel₀ _ (ofReal_ne_zero.2 (hl i)), exp_log (div_ne_zero (by simp) (hw i)), div_mul_cancel₀ _ (hw i)]; rfl
    rw [k, k] at e
    exact Finset.map_injective _ (Finset.geomSum_injective le_rfl (Nat.pow_right_injective le_rfl (by exact_mod_cast e)))
  have a := line (f := fun z => F (z • s₀)) (hF.comp (by fun_prop)) (z₀ := 1) ?_ 0
  · simpa using a
  have : ∀ᶠ z : ℂ in 𝓝 1, G (z • s₀) ≠ 0 := (hG.continuous.comp (by fun_prop : Continuous fun z : ℂ => z • s₀)).continuousAt.eventually_ne (by simpa using g1)
  exact ((this.filter_mono nhdsWithin_le_nhds).mono fun y hy => (mul_eq_zero.1 (z _)).resolve_right hy).frequently

end GeneralLinearForms.LocalBijection.MackeyLc
