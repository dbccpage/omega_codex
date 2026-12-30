import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Surfaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Filter Topology Set Polynomial

variable {K M : Type} [Field K] [Algebra K ℂ] [TopologicalSpace M] {p : M → ℂ} {Q : K[X][X]} {z a : ℂ}

theorem dense_isAlgebraic : Dense {c : ℂ | IsAlgebraic ℚ c} := by
  refine Dense.mono (range_subset_iff.2 fun q => ?_) (Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous)
  simpa [Complex.equivRealProdCLM_symm_apply] using (isAlgebraic_algebraMap q.1).add
    ((isAlgebraic_algebraMap q.2).mul (Complex.isIntegral_I ℚ).isAlgebraic)

theorem norm_leadingCoeff_mul_le {q : ℂ[X]} {B : ℝ} (hB : ∀ i, ‖q.coeff i‖ ≤ B) (ha : a ∈ q.roots) :
    ‖q.leadingCoeff * a‖ ≤ 2 * B := by
  lift B to NNReal using (norm_nonneg _).trans (hB 0)
  obtain ⟨h0, ha⟩ := mem_roots'.1 ha
  change ‖q.leadingCoeff * a‖₊ ≤ 2 * B
  grw [nnnorm_mul, (ha.norm_lt_cauchyBound h0).le]
  rw [cauchyBound, mul_add_one, mul_div_cancel₀ _ (by simpa), two_mul]
  exact add_le_add (Finset.sup_le fun i _ => hB i) (hB _)

def equationAt (Q : K[X][X]) (z : ℂ) : ℂ[X] := Q.map (aeval z).toRingHom

theorem analyticAt_equationAt (Q : K[X][X]) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => (equationAt Q q.1).eval q.2) q := by
  simp only [equationAt, eval_map, eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_fst.aeval_polynomial _).mul (analyticAt_snd.pow i)

theorem card_roots_equationAt (Q : K[X][X]) (z : ℂ) : (equationAt Q z).roots.toFinset.card ≤ Q.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem exists_branch (h : (equationAt Q z).eval a = 0) (h' : (equationAt Q z).derivative.eval a ≠ 0) :
    ∃ F, AnalyticAt ℂ F z ∧ ∀ᶠ q in 𝓝 (z, a), (equationAt Q q.1).eval q.2 = 0 ↔ F q.1 = q.2 := by
  have an := analyticAt_equationAt Q (z, a)
  have d := an.differentiableAt.hasFDerivAt.comp a (hasFDerivAt_prodMk_right (𝕜 := ℂ) z a)
  have e := (((equationAt Q z).hasDerivAt a).hasFDerivAt_equiv h').unique d
  have c := an.contDiffAt (n := ⊤)
  refine ⟨_, (c.contDiffAt_implicitFunction (by simp) ⟨_, e⟩).analyticAt, ?_⟩
  simpa only [h] using c.eventually_apply_eq_iff_implicitFunction (by simp) ⟨_, e⟩

theorem eventually_injOn {R : Finset ℂ} {F : ℂ → ℂ → ℂ} (hF : ∀ a ∈ R, ContinuousAt (F a) z)
    (e : ∀ a ∈ R, F a z = a) : ∀ᶠ w in 𝓝 z, InjOn (F · w) R := by
  refine R.eventually_all.2 fun a ha => R.eventually_all.2 fun b hb => ?_
  by_cases h : a = b
  · simp [h]
  exact (((hF a ha).ne_iff_eventually_ne (hF b hb)).1 (by rwa [e a ha, e b hb])).mono fun _ h k => (h k).elim

theorem isMultivalued_roots (hp : Continuous p)
    (h : ∀ x, (equationAt Q (p x)).Separable ∧ (equationAt Q (p x)).natDegree = Q.natDegree) :
    IsMultivalued p fun x => ((equationAt Q (p x)).roots.toFinset : Set ℂ) := by
  have mem {x a} : a ∈ (equationAt Q (p x)).roots.toFinset ↔ (equationAt Q (p x)).eval a = 0 := by
    simp [(h x).1.ne_zero]
  choose! F hF e using fun x a (ha : a ∈ (equationAt Q (p x)).roots.toFinset) =>
    exists_branch (mem.1 ha) ((h x).1.eval₂_derivative_ne_zero (.id ℂ) (mem.1 ha))
  refine ⟨fun x a ha => ⟨_, hF x a ha, ?_⟩, fun x => ?_⟩
  · exact (((hp.prodMap continuous_id).tendsto (x, a)).eventually (e x a ha)).mono fun q h k =>
      (h.1 (mem.1 k)).symm
  have val (a ha) : F x a (p x) = a := (e x a ha).self_of_nhds.1 (mem.1 ha)
  have near : ∀ᶠ w in 𝓝 (p x), ∀ a ∈ (equationAt Q (p x)).roots.toFinset,
      AnalyticAt ℂ (F x a) w ∧ (equationAt Q w).eval (F x a w) = 0 := (eventually_all_finset _).2 fun a ha => by
    have t := (hF x a ha).continuousAt.tendsto
    rw [val a ha] at t
    exact (hF x a ha).eventually_analyticAt.and
      (((tendsto_id.prodMk_nhds t).eventually (e x a ha)).mono fun _ h => h.2 rfl)
  refine ⟨_, (hp.tendsto x).eventually (near.and (eventually_injOn (fun a ha => (hF x a ha).continuousAt) val)),
    fun y hy b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.surjOn_of_injOn_of_card_le _ (fun a ha => mem.2 (hy.1 a ha).2) hy.2 (by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (h x).1), IsAlgClosed.card_roots_eq_natDegree, (h x).2]
    exact card_roots_equationAt ..) hb
  exact ⟨F x a ∘ p, fun u hu => ((hu.1 a ha).1.continuousAt.comp hp.continuousAt).continuousWithinAt, rfl,
    fun u hu => mem.2 (hu.1 a ha).2⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
