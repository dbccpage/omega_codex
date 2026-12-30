import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialApproximation

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem pointwiseFixer_le_chartGroup {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) (i : Fin n) : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ≤ (c i).G := fun s hs => by
  obtain ⟨h, k⟩ := mem_Fx_insert_Cs_iff.1 hs
  obtain ⟨a, b, e⟩ := co.2.1 i
  have b0 : X.c b ≠ 0 := fun z => co.2.2.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, by simpa [z, eq_comm] using e⟩)
  rcases e with e | e <;> rw [e] at h
  · rw [map_add, map_mul, k, k] at h; exact mem_chartGroup_iff_fixes_coord.2 (mul_left_cancel₀ b0 (add_left_cancel h))
  · rw [map_add, map_div₀, k, k, div_eq_mul_inv, div_eq_mul_inv] at h; exact mem_chartGroup_iff_fixes_coord.2 (inv_injective (mul_left_cancel₀ b0 (add_left_cancel h)))
open scoped algebraAdjoinAdjoin in
theorem eq_one_or_eventually_eq_zero_key (ev : PlaceValuesAndConjugacy) (gl : ChartCoverGluing) (p2 : p ≠ 2) {t : X.Ω} {B n} {c : Fin n → AnnulusChart X} (co : ChartsCoverLine t B c) {S : Set X.Ω} (hS : S.Finite) (ψ : X.ValuationRings → Qb p) (h01 : ∀ V, ψ V = 0 ∨ ψ V = 1)
    (ap : ∀ i, ∀ η > 0, ∃ f ∈ adjoin (Qb p) S, ∀ V ∈ (c i).Y0, f ∈ V ∧ ‖ψ V - X.ev V f‖ ≤ η) :
    (∀ V ∈ X.PP t Bᶜ, ψ V = 1) ∨ ∀ᶠ z in cofinite, z ∉ B → ∀ V ∈ X.PP t {z}, ψ V = 0 := by
  classical
  have ht := co.2.2.1
  have := isGalois_adjoin_transcendental ht
  obtain ⟨-, ne, fin⟩ := (ev p X p2).2 t ht
  obtain ⟨ι, _, g, o, γ, g1, gi, gj, gm, gp⟩ := galois_exists_primitive_element_conjugates_perm (Algebra.adjoin (Qb p) {t}) (Qb p)⟮t⟯ X.Ω hS
  choose s hs es using fun i => exists_mem_pointwiseFixer_eq_algEquiv (g i)
  have so : s o = 1 := AlgEquiv.ext fun x => by rw [es, g1]; rfl
  choose f fm hf using fun j : Fin n × ℕ => ap j.1 (1 / ((j.2 : ℝ) + 1)) (by positivity)
  have sub : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  let R := approximablePolyGrowthSubring t (fun j : Fin n × ℕ => (c j.1).Y0) (fun j => 1 / ((j.2 : ℝ) + 1)) (fun _ _ v => v.1)
    fun j => ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  let a : ι → R := fun i => ⟨(fun V => ψ ((s i)⁻¹ • V), fun j => s i (f j)), 0, fun j V v => by
    have k := smul_mem_Y0_of_mem_G (pointwiseFixer_le_chartGroup co j.1 (inv_mem (hs i))) v
    have e := ev_smul_apply_of_fixes_c k.1 (mem_Fx_insert_Cs_iff.1 (hs i)).2 (hf j _ k).1
    have r := (apply_mem_smul_valuationSubring_iff (s := s i)).2 (hf j _ k).1
    rw [smul_inv_smul] at e r
    refine ⟨r, ?_, ?_⟩
    · rcases h01 ((s i)⁻¹ • V) with h | h <;> simp [h]
    · simpa only [e, pow_zero, mul_one] using (hf j _ k).2⟩
  let b : ι → R := fun i => ⟨(fun V => X.ev V (g i γ), fun _ => g i γ), by
    obtain ⟨m, h⟩ := exists_growthWeight_bound_of_isIntegral (gi i)
    refine ⟨m, fun j V v => ⟨(h V v.1 (sub _ v).2.1).1, (h V v.1 (sub _ v).2.1).2, ?_⟩⟩
    have := two_le_growthWeight t V
    simp only [sub_self, norm_zero]; positivity⟩
  have inf : ((X.ev · t) '' X.PP t Bᶜ).Infinite := co.1.infinite_compl.mono fun z hz =>
    have ⟨V, v⟩ := (ne z).1; ⟨V, PP_mono (Set.singleton_subset_iff.2 hz) v, v.2.2⟩
  have main : ∀ k, ∃ r : (Qb p)[X], ∀ V ∈ X.PP t Bᶜ, (indicatorRootPolynomial (fun i => ψ ((s i)⁻¹ • V)) fun i => X.ev V (g i γ)).coeff k = r.eval (X.ev V t) := fun k => by
    obtain ⟨m, q, d, h⟩ := exists_polynomial_approx_natDegree_le gl p2 co ((indicatorRootPolynomial a b).coeff k).2 fun j => by
      have e := map_coeff_indicatorRootPolynomial a b ((Pi.evalRingHom _ j).comp ((RingHom.snd _ _).comp R.subtype)) k
      refine (congrArg (· ∈ (Qb p)⟮t⟯) e).mpr ((mem_adjoin_iff_fixed ht).2 fun u hu => ?_)
      obtain ⟨σ, hσ⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 hu
      obtain ⟨e, he⟩ := gp σ
      have fm' : f j ∈ adjoin (Qb p)⟮t⟯ S := (adjoin_le_iff (T := (adjoin (Qb p)⟮t⟯ S).restrictScalars (Qb p))).2 (subset_adjoin _ S) (fm j)
      refine (map_coeff_indicatorRootPolynomial _ _ (u : X.Ω →+* X.Ω) k).trans (congrArg (coeff · k) (Fintype.prod_equiv e _ _ fun i => ?_))
      have e1 : u (s i (f j)) = s (e i) (f j) := by rw [← hσ, es, es, he i _ fm']
      have e2 : u (g i γ) = g (e i) γ := by rw [← hσ, he i _ gm]
      exact congrArg₂ (fun x y : X.Ω => C x * Polynomial.X + C (1 - x - x * y)) e1 e2
    obtain ⟨r, hr⟩ := exists_polynomial_of_tendsto_natDegree_le _ _ _ inf m q d h
    exact ⟨r, fun V v => (map_coeff_indicatorRootPolynomial a b ((Pi.evalRingHom _ V).comp ((RingHom.fst _ _).comp R.subtype)) k).symm.trans (hr V v)⟩
  choose r hr using main
  have go : g o γ = γ := by rw [g1]; rfl
  by_cases z : ∑ k ∈ Finset.range (Fintype.card ι + 1), aeval t (r k) * γ ^ k = 0
  · left
    have top : ∀ V ∈ X.PP t Bᶜ, ∏ i, ψ ((s i)⁻¹ • V) = (r (Fintype.card ι)).eval (X.ev V t) := fun V v => (indicatorRootPolynomial_coeff_card _ _).symm.trans (hr _ V v)
    have zo : r (Fintype.card ι) * (r (Fintype.card ι) - 1) = 0 := eq_zero_of_infinite_isRoot _ (inf.mono <| by
      rintro _ ⟨V, v, rfl⟩
      have : ∏ i, ψ ((s i)⁻¹ • V) = 0 ∨ ∏ i, ψ ((s i)⁻¹ • V) = 1 :=
        Finset.prod_induction _ (fun x => x = 0 ∨ x = 1) (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) (.inr rfl) fun i _ => h01 _
      simpa [← top V v, sub_eq_zero] using this)
    intro V v
    rcases mul_eq_zero.1 zo with e | e
    · rw [Finset.sum_range_succ, e, map_zero, zero_mul, add_zero] at z
      have P0 : ∑ k ∈ Finset.range (Fintype.card ι), monomial k (aeval t (r k)) = 0 :=
        eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ gj.injOn ((degree_lt_iff_coeff_zero _ _).2 fun m hm => by
          rw [finsetSum_coeff]
          exact Finset.sum_eq_zero fun k hk => by rw [coeff_monomial, if_neg]; exact ((Finset.mem_range.1 hk).trans_le hm).ne) fun i _ => by
          rw [eval_finsetSum, ← map_zero (g i), ← z, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eval_monomial, map_mul, map_pow, ← es i (aeval _ _), apply_eq_self_of_mem_adjoin (hs i) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _))]
      refine (indicatorRootPolynomial_ne_zero (fun i => ψ ((s i)⁻¹ • V)) (fun i => X.ev V (g i γ)) (fun i => h01 _) (Polynomial.ext fun k => ?_)).elim
      rcases lt_trichotomy k (Fintype.card ι) with l | rfl | l
      · have : aeval t (r k) = 0 := by simpa [coeff_monomial, l] using congrArg (coeff · k) P0
        rw [hr k V v, not_not.1 fun h => aeval_ne_zero_of_transcendental ht h this]; simp
      · rw [hr _ V v, e]; simp
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_indicatorRootPolynomial_lt _ _).trans_le l)
    · have := top V v
      rw [sub_eq_zero.1 e, eval_one] at this
      have := Finset.prod_ne_zero_iff.1 (this.trans_ne one_ne_zero) o (Finset.mem_univ _)
      rw [so, inv_one, one_smul] at this
      exact (h01 V).resolve_left this
  · refine .inr ((fin _ z).mono fun y h hy V v => (h01 V).resolve_right fun e => ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h V v)).2 ?_)
    have v' : V ∈ X.PP t Bᶜ := PP_mono (Set.singleton_subset_iff.2 hy) v
    obtain ⟨m, hm⟩ := exists_growthWeight_bound_of_isIntegral (go ▸ gi o)
    have γm := (hm V v.1 v.2.1).1
    have := eval_indicatorRootPolynomial_eq_zero (fun i => ψ ((s i)⁻¹ • V)) (fun i => X.ev V (g i γ)) (i := o) (by rw [so, inv_one, one_smul, e])
    rw [eval_eq_sum_range' (natDegree_indicatorRootPolynomial_lt _ _), go] at this
    rw [place_ev_sum v.1 _ _ fun k _ => mul_mem (aeval_mem_and_ev_aeval v.1 v.2.1 _).1 (pow_mem γm k), ← this]
    exact Finset.sum_congr rfl fun k _ => by rw [place_ev_mul v.1 (aeval_mem_and_ev_aeval v.1 v.2.1 _).1 (pow_mem γm k), (aeval_mem_and_ev_aeval v.1 v.2.1 _).2, place_ev_pow v.1 γm, hr k V v']
theorem s2_of_ev_gl0 : PlaceValuesAndConjugacy → ChartCoverGluing → S2 := by
  intro ev gl p _ X p2 t B n c φ S co hS h01 ap
  have : ∀ V, ∃ a : Qb p, (a = 0 ∨ a = 1) ∧ φ V = a := fun V => (h01 V).elim (fun h => ⟨0, .inl rfl, by simp [h]⟩) fun h => ⟨1, .inr rfl, by rw [h]; rfl⟩
  choose ψ h e using this
  have ap' : ∀ i, ∀ η > 0, ∃ f ∈ adjoin (Qb p) S, ∀ V ∈ (c i).Y0, f ∈ V ∧ ‖ψ V - X.ev V f‖ ≤ η := fun i η hη =>
    have ⟨f, m, ⟨_, b⟩, k⟩ := ap i η hη
    ⟨f, m, fun V v => ⟨(b V (Y0_subset_Y v)).1, by
      have := k V v
      rwa [e, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends] at this⟩⟩
  intro V v W w
  rw [e, e]
  rcases eq_one_or_eventually_eq_zero_key ev gl p2 co hS ψ h ap' with k | k
  · rw [k V v, k W w]
  rcases eq_one_or_eventually_eq_zero_key ev gl p2 co hS (1 - ψ ·) (fun V => by rcases h V with h | h <;> simp [h]) (fun i η hη =>
    have ⟨f, m, k⟩ := ap' i η hη
    ⟨1 - f, sub_mem (one_mem _) m, fun V v => ⟨sub_mem (one_mem _) (k V v).1, by
      rw [place_ev_sub v.1 (one_mem _) (k V v).1, placeValue_one v.1, sub_sub_sub_cancel_left, norm_sub_rev]; exact (k V v).2⟩⟩) with l | l
  · rw [sub_eq_self.1 (l V v), sub_eq_self.1 (l W w)]
  obtain ⟨z, a, b, d⟩ := (k.and (l.and co.1.eventually_cofinite_notMem)).exists
  obtain ⟨U, u⟩ := (((ev p X p2).2 t co.2.2.1).2.1 z).1
  have := b d U u
  simp [a d U u] at this
end ProPGrothendieck.SenTheoryCharts
