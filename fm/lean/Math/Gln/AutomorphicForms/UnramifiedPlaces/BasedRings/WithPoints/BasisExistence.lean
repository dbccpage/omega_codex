import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.WithPoints.Defs
set_option autoImplicit false
open Filter Topology MeasureTheory MonoidAlgebra
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
theorem trace_adams_eq_powerSum {n} (y : Fin n → Circle) (k : ℤ) : tr (ad k (ms y)) = ∑ j, (y j : ℂ) ^ k := by simp [tr, ad, ms]; rfl
theorem adams_pointSum {n} (y : Fin n → Circle) (k : ℤ) : ad k (ms y) = ms (y ^ k) := by simp [ad, ms]
theorem ad_ad (k l : ℤ) (a : PointCoefficients) : ad k (ad l a) = ad (l * k) a := DFunLike.congr_fun (show (ad k).comp (ad l) = ad (l * k) from ringHom_ext (by simp [ad]) (by simp [ad, zpow_mul])) a
theorem ad_one (a : PointCoefficients) : ad 1 a = a := DFunLike.congr_fun (show ad 1 = .id _ from ringHom_ext (by simp [ad]) (by simp [ad])) a
theorem tr_neg (a : PointCoefficients) : tr (ad (-1) a) = conj (tr a) := DFunLike.congr_fun (show tr.comp (ad (-1)) = (starRingEnd ℂ).comp tr from ringHom_ext (by simp [ad, tr])
  fun m => by simp [ad, tr]; exact (Circle.coe_inv m).symm.trans (Circle.coe_inv_eq_conj m)) a
theorem tr_le {n} (y : Fin n → Circle) : ‖tr (ms y)‖ ≤ n := by
  rw [← ad_one (ms y), trace_adams_eq_powerSum]; exact (norm_sum_le _ _).trans (by simp [Circle.norm_coe])
theorem ad_inj {a b : PointCoefficients} (h : ∀ k : ℕ, tr (ad k a) = tr (ad k b)) : a = b := by
  have i := ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (fun z : Circle => powersHom ℂ z) ((powersHom ℂ).injective.comp Circle.coe_injective)).restrict_scalars' ℤ
  refine coeff_injective (i (funext fun k => ?_))
  have := h k.toAdd
  simp [tr, ad, lift_apply, Finsupp.sum_mapDomain_index, add_mul, Finsupp.linearCombination_apply, Finsupp.sum_apply'] at this ⊢
  exact this
theorem itg {I : Type} [MeasurableSpace I] [DiscreteMeasurableSpace I] (μ : ProbabilityMeasure I) {g : I → ℂ} {B : ℝ} (h : ∀ i, ‖g i‖ ≤ B) : Integrable g μ :=
  .of_bound (Measurable.of_discrete).aestronglyMeasurable B (.of_forall h)
theorem Pre.bas (P : Pre) : ∃ b s σ, P.Bas b s σ := by
  choose σ hσ using P.dual
  let e : P.E → P.A := fun u => ⟨P.p u, Subring.subset_closure ⟨u, rfl⟩⟩
  let L := Finsupp.linearCombination ℤ e
  have bd : ∀ a : P.A, ∃ B, ∀ i, ‖P.χ i a‖ ≤ B := fun ⟨a, m⟩ => Subring.closure_induction (p := fun a _ => ∃ B, ∀ i, ‖tr (a i)‖ ≤ B) (s := Set.range P.p) (fun _ ⟨u, x⟩ => ⟨_, fun i => x ▸ show ‖tr (P.p u i)‖ ≤ _ from tr_le _⟩) ⟨0, by simp⟩ ⟨1, by simp⟩
    (fun _ _ _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, fun i => by rw [Pi.add_apply, map_add]; exact norm_add_le_of_le (x i) (y i)⟩) (by simp)
    (fun _ _ _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, fun i => by rw [Pi.mul_apply, map_mul]; exact norm_mul_le_of_le (x i) (y i)⟩) m
  have k : ∀ c v, Tendsto (fun k => ∫ i, P.χ i (L c) * conj (P.χ i (e v)) ∂P.m k) atTop (𝓝 (c v)) := fun c v => by
    have := tendsto_finsetSum c.support fun u _ => (P.orth u v).const_mul (c u : ℂ)
    rw [Finset.sum_eq_single v (by simp +contextual) (by simp), if_pos rfl, mul_one] at this
    refine this.congr fun k => ?_
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun u _ => (itg _ fun i => norm_mul_le_of_le (tr_le _) ((RCLike.norm_conj _).trans_le (tr_le _))).const_mul _]
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, zsmul_eq_mul, map_mul, map_intCast, Finset.sum_mul, mul_assoc]; rfl
  have li : LinearIndependent ℤ e := linearIndependent_iff.2 fun c z => Finsupp.ext fun v => by
    exact Int.cast_eq_zero.1 (Eq.symm (by simpa [show L c = 0 from z] using k c v))
  have e1 : e P.o = 1 := Subtype.ext (funext P.one)
  have mu : ∀ u v, ∃ W : Multiset P.E, e u * e v = (W.map e).sum := fun u v => (P.mul u v).imp fun W w => Subtype.ext (funext fun i => (w i).trans
    ((map_multiset_sum (P.φ i) _).trans (by rw [Multiset.map_map]; rfl)).symm)
  have mm : Submodule.span ℤ (Set.range e) * Submodule.span ℤ (Set.range e) ≤ Submodule.span ℤ (Set.range e) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact (mu u v).elim fun W w => show e u * e v ∈ _ from w ▸ multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t _ => Submodule.subset_span ⟨t, rfl⟩)
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range e) := fun a _ => by
    let S : Subring P.A := ((Submodule.span ℤ (Set.range e)).toSubalgebra (Submodule.subset_span ⟨_, e1⟩) fun _ _ x y => mm (Submodule.mul_mem_mul x y)).toSubring
    obtain ⟨c, x, y⟩ := (Subring.closure_le (t := S.map P.A.subtype)).2 (Set.range_subset_iff.2 fun u => ⟨e u, Submodule.subset_span ⟨u, rfl⟩, rfl⟩) a.2
    exact (Subtype.ext y : c = a) ▸ x
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis P.E ℤ P.A, b = e := ⟨.mk li sp, Module.Basis.coe_mk ..⟩
  replace k : ∀ a v, Tendsto (fun k => ∫ i, P.χ i a * conj (P.χ i (b v)) ∂P.m k) atTop (𝓝 (b.repr a v)) := fun a v => by simpa [L, ← hb] using k (b.repr a) v
  have mn : ∀ a, Tendsto (fun k => ∫ i, P.χ i a ∂P.m k) atTop (𝓝 (b.repr a P.o)) := fun a => by simpa [hb, e1] using k a P.o
  refine ⟨b, ((ad (-1)).compLeft P.I).restrict P.A P.A (Subring.closure_le (t := P.A.comap _).2 fun _ ⟨u, x⟩ => Subring.subset_closure ⟨σ u, x ▸ funext (hσ u)⟩), σ, fun u i => hb ▸ rfl, hb ▸ e1,
    fun u v w => ?_, fun _ _ => rfl, fun u => hb ▸ Subtype.ext (funext (hσ u)).symm, fun a u => Int.cast_injective (tendsto_nhds_unique (mn _) ((k a u).congr fun _ =>
      congrArg _ (funext fun i => by rw [map_mul]; exact congrArg _ (tr_neg _).symm))), bd, mn, fun a S n z => b.ext_elem fun u => ?_⟩
  · obtain ⟨W, x⟩ := hb ▸ mu u v
    rw [x, ← b.coord_apply, map_multiset_sum, Multiset.map_map]
    exact Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun t _ => by simp only [Function.comp, b.coord_apply, b.repr_self_apply]; positivity)
  obtain ⟨⟨B, x⟩, C, y⟩ := And.intro (bd a) (bd (b u))
  simpa using tendsto_nhds_unique (k a u) (squeeze_zero_norm (fun j => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun i o => by rw [z i o, zero_mul]]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ..) fun i _ => norm_mul_le_of_le (x i) ((RCLike.norm_conj _).trans_le (y i))) (mul_zero (B * C) ▸ n.const_mul (B * C)))
end UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
