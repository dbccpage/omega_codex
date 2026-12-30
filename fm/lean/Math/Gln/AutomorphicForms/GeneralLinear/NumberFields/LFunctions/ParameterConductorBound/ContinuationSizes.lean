import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLine
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.PolynomialFactorisation

open NumberField Filter Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Link.G
open GeneralLinearForms.Proofs₂.GammaFactorReduction GeneralLinearForms.Proofs₂.FiniteOrderEntire
open GeneralLinearForms.Arcs (eulerTw placeNormNegPow Bdd Growth)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.B.growthK
variable {A : LFunctionData} {D n : ℕ} {e : Pl ℚ ≃ Nat.Primes} {K : Type} [Field K] [NumberField K] {a : ℕ → Pl K → ℂ} {β : Sys K} {s : ℂ}

theorem finiteOrder_multiset_prod {ι : Type} (μ : Multiset ι) {f : ι → ℂ → ℂ} (h : ∀ m, IsEntireFiniteOrderInStrips (f m)) : IsEntireFiniteOrderInStrips fun s => (μ.map (f · s)).prod := by
  induction μ using Multiset.induction_on with
  | empty => simpa using finiteOrder_const 1
  | cons m μ ih => simpa using finiteOrder_fun_mul _ _ (h m) ih

theorem finiteOrder_cpow_neg {x : ℝ} (hx : 0 < x) : IsEntireFiniteOrderInStrips fun s => (x : ℂ) ^ (-s) := by
  refine ⟨differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.2 hx.ne')), fun A => ⟨Real.exp (|Real.log x| * A), 0, fun s hs => ?_⟩⟩
  rw [norm_cpow_eq_rpow_re_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add, Real.exp_le_exp, Real.rpow_zero, neg_re]
  have := le_abs_self (Real.log x * -s.re)
  rw [abs_mul, abs_neg] at this
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (Real.log x))]

theorem q_pos (v : Pl ℚ) : 0 < q v := by linarith [(numberFieldPlaces_residueCard_holds ℚ).1 v]

theorem finiteOrder_eulerFactor (v : Pl ℚ) (c : Multiset ℂ) : IsEntireFiniteOrderInStrips fun s => eulerFactorPolynomial c (qs v s) :=
  finiteOrder_multiset_prod c (f := fun z s => 1 - z * qs v s) fun z => by
    simpa [sub_eq_add_neg, qs] using finiteOrder_add _ _ (finiteOrder_const 1) (finiteOrder_fun_mul _ _ (finiteOrder_const (-z)) (finiteOrder_cpow_neg (q_pos v)))

theorem finiteOrder_lFunction (h : A.Ok D) (hT : A.T = 0) : IsEntireFiniteOrderInStrips A.L := by
  obtain ⟨C, hC⟩ := h.order.2 1 one_pos
  have x : IsEntireFiniteOrderInStrips A.Ξ := ⟨h.order.1, fun _ => ⟨|C|, 1 + 1, fun s _ => (hC s).trans (by gcongr; exacts [le_abs_self C, by simp])⟩⟩
  convert finiteOrder_fun_mul _ _ (finiteOrder_fun_mul _ _ x (finiteOrder_multiset_prod A.μ fun m => finiteOrder_comp_add_const _ m (finiteOrder_inv_GammaR s_DirichletAnalysis_St_gam2))) (finiteOrder_cpow_neg h.QPositive) using 2
  simp [LFunctionData.L, hT, cpow_neg, div_eq_mul_inv, SelbergMembership.ig]

theorem std (h : A.Ok D) : Meromorphic A.L ∧ AnalyticOnNhd ℂ A.L {s | s.re < 0} := by
  have d1 := h.order.1.mul (Proofs₂.SelbergMembership_one.invGammaProd_differentiable A.μ)
  have d2 := (differentiable_id.const_cpow (.inl (ofReal_ne_zero.2 h.QPositive.ne'))).mul (dprod A.T (fun τ s => (s - τ * I) * (s - 1 - τ * I)) fun _ => by fun_prop)
  refine ⟨(mero d1).div (mero d2), fun s (hs : s.re < 0) => (d1.analyticAt s).div (d2.analyticAt s) (mul_ne_zero (pow_ne h.QPositive s) ?_)⟩
  simpa only [Multiset.prod_map_mul] using mul_ne_zero (imaginaryAxisPolynomial_ne_zero A.T hs.ne) (pol_ne A.T (by linarith))

theorem eul_le {c : Multiset ℂ} (hD : c.card ≤ D) (h : ∀ z ∈ c, ‖z‖ ≤ 1) (X : ℂ) : ‖eulerFactorPolynomial c X‖ ≤ (1 + ‖X‖) ^ D := by
  refine le_trans ?_ (pow_le_pow_right₀ (by simp) hD)
  clear hD
  induction c using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z c ih =>
    rw [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    refine mul_le_mul ((norm_sub_le ..).trans ?_) (ih fun x hx => h x (by simp [hx])) (norm_nonneg _) (by positivity)
    simpa using mul_le_of_le_one_left (norm_nonneg X) (h z (by simp))

theorem places (he : ∀ v, q v = (e v : ℕ)) (h : A.Ok D) (hs : 1 < s.re) : HasProd (fun v => (eulerFactorPolynomial (A.β (e v)) (qs v s))⁻¹) (A.L s) := by
  simpa [qs, he, Function.comp_def] using e.hasProd_iff.2 (h.euler s hs)

theorem tw_eq (c : Pl K → ℂ) : eulerTw c β s = ∏' v, (eulerFactorPolynomial ((β v).map (c v * ·)) (qs v s))⁻¹ := by
  simp [eulerTw, Arcs.pol, eulerFactorPolynomial, placeNormNegPow, qs, q, GaussianFoundations.Ideles.pnorm, mul_assoc, mul_left_comm]

theorem all {f : Pl K → ℂ} {x : ℂ} : HasProd (fun v : {v // v ∉ (∅ : Finset (Pl K))} => f v) x ↔ HasProd f x :=
  hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ (∅ : Finset (Pl K))}) (by simp)

theorem tw (ha : Bdd a) (h : ∀ v, (β v).card ≤ D ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun v => (eulerFactorPolynomial (inductionToRat (fun w => ten ((Multiset.range n).map (a · w)) (β w)) v) (qs v s))⁻¹) (∏ i ∈ Finset.range n, eulerTw (a i) β s) := by
  have (i : ℕ) : HasProd (fun v => (eulerFactorPolynomial ((β v).map (a i v * ·)) (qs v s))⁻¹) (eulerTw (a i) β s) := by
    have := conv (n := D) (S := ∅) (a := fun v => (β v).map (a i v * ·)) (fun v _ => ⟨by simpa using (h v).1, Multiset.forall_mem_map_iff.2 fun z hz =>
      (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (ha i v)).trans ((h v).2 z hz))⟩) hs
    rw [tw_eq]
    exact ((all (f := fun v => (eulerFactorPolynomial ((β v).map (a i v * ·)) (qs v s))⁻¹)).1 this.hasProd).multipliable.hasProd
  refine all.1 (up (S := ∅) (fun _ => by simp) ((all (f := fun w => (eulerFactorPolynomial (ten ((Multiset.range n).map (a · w)) (β w)) (qs w s))⁻¹)).2 ?_))
  convert hasProd_prod (s := Finset.range n) fun i _ => this i using 2
  rw [Finset.prod_inv_distrib, Finset.prod, ten, eulerFactorPolynomial, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl

theorem of_mem_ind {v : Pl ℚ} {z : ℂ} (h : z ∈ inductionToRat β v) : ∃ w : Pl K, ∃ f ≠ 0, w.under (𝓞 ℚ) = v ∧ z ^ f ∈ β w := by
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) v
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, Multiset.mem_sum, Multiset.mem_bind] at h
  obtain ⟨w, hw, y, hy, h⟩ := h
  have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1
  exact ⟨w, _, f0.ne', hT.ge hw, (Polynomial.mem_nthRoots f0).1 h ▸ hy⟩

theorem down (h : ∀ v, (inductionToRat β v).card ≤ D ∧ ∀ z ∈ inductionToRat β v, z ≠ 0 ∧ ‖z‖ ≤ 1) (w : Pl K) : (β w).card ≤ D ∧ ∀ z ∈ β w, ‖z‖ ≤ 1 := by
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) (w.under (𝓞 ℚ))
  have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 w).1
  have le : (β w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ))) ≤ inductionToRat β (w.under (𝓞 ℚ)) := by
    simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset]
    exact Finset.single_le_sum (f := fun w => (β w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))) (fun _ _ => zero_le) (hT.le rfl)
  refine ⟨le_trans ?_ ((Multiset.card_le_card le).trans (h _).1), fun z hz => ?_⟩
  · simpa [Function.comp_def, Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree] using Nat.le_mul_of_pos_right _ f0
  · obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z f0
    exact norm_pow y _ ▸ pow_le_one₀ (norm_nonneg _) ((h _).2 y (Multiset.mem_of_le le (Multiset.mem_bind.2 ⟨_, hz, (Polynomial.mem_nthRoots f0).2 rfl⟩))).2

theorem above (he : ∀ v, q v = (e v : ℕ)) (w : Pl K) (v : Pl ℚ) : ((e v : ℕ) : 𝓞 K) ∈ w.asIdeal ↔ w.under (𝓞 ℚ) = v :=
  (s_deg (dirichletMeanRulesImplication_holds s_chr) K).mem _ _ ((Nat.cast_injective (R := ℝ) (he v)) ▸ Ideal.absNorm_mem v.asIdeal) w

theorem mono {ϑ C C' : ℝ} {k : ℕ} (h : Growth a n ϑ k C β) (l : C ≤ C') : Growth a n ϑ k C' β :=
  let ⟨Λ, L, h1, h2, h3, h4⟩ := h
  ⟨Λ, L, h1, h2, h3, fun s hs => (h4 s hs).imp fun _ h => ⟨h.1, h.2.trans (by gcongr)⟩⟩

theorem bound {c c' x y z r : ℝ} {k k' : ℕ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (h1 : 1 ≤ c * x) (h2 : y ≤ c * x ^ (n * r)) (hk : r * k ≤ k') (h3 : x ^ k' ≤ c' * z) :
    y ^ k ≤ c ^ k / c ^ (n * r * k) * (c ^ k' * c') ^ n * z ^ n := by
  calc y ^ k ≤ (c * x ^ (n * r)) ^ k := by gcongr
    _ = c ^ k / c ^ (n * r * k) * (c * x) ^ (n * r * k) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.mul_rpow hc.le hx.le]; field_simp
    _ ≤ c ^ k / c ^ (n * r * k) * (c * x) ^ ((k' * n : ℕ) : ℝ) := by
      gcongr; push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    _ ≤ _ := by
      rw [Real.rpow_natCast, pow_mul, mul_pow, mul_assoc _ _ (z ^ n), ← mul_pow _ z, mul_assoc (c ^ k')]; gcongr

end GeneralLinearForms.B.growthK
