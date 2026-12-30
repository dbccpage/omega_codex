import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.PowerSeries.EvaluationPoints

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]
theorem c2_wt (n : ℕ) (S : Set (Fin n → ℕ)) (h : S.Nonempty) : ∃ k : Fin n → ℕ, (∀ i, i.1 = 0 → k i = 0) ∧ ∃ c ∈ S, ∀ d ∈ S, ∑ i, p ^ k i * d i ≤ ∑ i, p ^ k i * c i → d = c := by
  induction n with
  | zero => exact ⟨0, (·.elim0), h.imp fun c m => ⟨m, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨w, -, c, m', k⟩ := ih (Fin.tail '' S) (h.image _)
    obtain ⟨c, ⟨m, rfl⟩, l⟩ := (measure fun d : Fin (n + 1) → ℕ => d 0).wf.has_min {d ∈ S | Fin.tail d = c} m'
    refine ⟨Fin.cons 0 fun i => c 0 + w i, fun i => i.cases (by simp) fun i => by simp, c, m, fun d a b => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_zero, one_mul, pow_add, mul_assoc, ← Finset.mul_sum] at b
    have := Nat.lt_pow_self (n := c 0) (Fact.out : p.Prime).one_lt
    have e := k _ ⟨d, a, rfl⟩ (show ∑ i, p ^ w i * d i.succ ≤ ∑ i, p ^ w i * c i.succ by nlinarith)
    have e' : ∀ i : Fin n, d i.succ = c i.succ := congrFun e
    simp only [e'] at b
    have : ¬ d 0 < c 0 := l d ⟨a, e⟩
    exact funext fun i => i.cases (by omega) e'
theorem c2_ev {I J : Type} [Finite I] (a : I → MvPowerSeries J ℤ_[p]) (ha : ∀ k, constantCoeff (a k) = 1) : ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p], Continuous ev ∧ ∀ k, ev (X k) = a k - 1 := by
  have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have he : HasEval fun k => a k - 1 := ⟨fun k => WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp [ha]), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous (C : ℤ_[p] →+* MvPowerSeries J ℤ_[p]) := WithPiTopology.continuous_C
  exact ⟨eval₂Hom c' he, coe_eval₂Hom c' he ▸ continuous_eval₂ c' he, fun k => by rw [coe_eval₂Hom, eval₂_X]⟩
def th (p : ℕ) [Fact p.Prime] (n : ℕ) : MvPowerSeries (Fin (n + 1)) ℤ_[p] →+* PowerSeries (ZMod p) := (PowerSeries.map (PadicInt.toZMod.comp constantCoeff)).comp (finSuccEquiv ℤ_[p] n).toAlgHom.toRingHom
theorem th_co (n N : ℕ) (F) : PowerSeries.coeff N (th p n F) = PadicInt.toZMod (coeff (Finsupp.cons N 0) F) := by
  rw [← coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply]; rfl
theorem firstAxis_one_add_X_pow_sub_one (n k : ℕ) : th p n ((1 + X 0) ^ p ^ k) - 1 = .X ^ p ^ k := by
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom (PowerSeries.C_injective) p
  simp [th, add_pow_char_pow]
theorem kronecker_subst_firstAxis_ne_zero {I : Type} [Fintype I] {m : ℕ} (σ : Fin m ≃ I) {f : MvPowerSeries I ℤ_[p]} (h : ¬ (p : MvPowerSeries I ℤ_[p]) ∣ f) : ∃ k : I → ℕ, (∀ i, i.1 = 0 → k (σ i) = 0) ∧
    ∀ n (α : MvPowerSeries I ℤ_[p] →+* MvPowerSeries (Fin (n + 1)) ℤ_[p]), Continuous α → (∀ i, th p n (α (X i)) = .X ^ p ^ k i) → th p n (α f) ≠ 0 := by
  classical
  obtain ⟨k, k0, c, mc, mn⟩ := c2_wt (p := p) m {d | PadicInt.toZMod (coeff (Finsupp.equivFunOnFinite.symm (d ∘ σ.symm)) f) ≠ 0} (by
    by_contra o
    have : ∀ d : I →₀ ℕ, (p : ℤ_[p]) ∣ coeff d f := fun d => by
      rw [← PadicInt.norm_lt_one_iff_dvd, ← IR.toZMod_eq_zero_iff_norm_lt_one₃]
      exact by_contra fun w => o ⟨d ∘ σ, by simpa [Function.comp_assoc] using w⟩
    choose q e using this
    exact h ⟨q, MvPowerSeries.ext fun d => (e d).trans (by rw [← map_natCast C]; exact (coeff_C_mul d q _).symm)⟩)
  refine ⟨k ∘ σ.symm, by simpa using k0, fun n α ca e z => mc ?_⟩
  let N := ∑ i, p ^ k i * c i
  let l : MvPowerSeries I ℤ_[p] →+ ZMod p := (PowerSeries.coeff N).toAddMonoidHom.comp ((th p n).comp α).toAddMonoidHom
  have cz : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := continuous_of_continuousAt_zero PadicInt.toZMod (by
    rw [ContinuousAt, map_zero, nhds_discrete (ZMod p), Filter.tendsto_pure]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x m => (IR.toZMod_eq_zero_iff_norm_lt_one₃ x).2 (by simpa using m))
  have cl : Continuous l := (cz.comp ((WithPiTopology.continuous_coeff _ _).comp ca)).congr fun F => (th_co n N _).symm
  have ml : ∀ d a, l (monomial d a) = if N = ∑ i, p ^ k i * d (σ i) then PadicInt.toZMod a else 0 := fun d a => by
    show PowerSeries.coeff N (th p n (α _)) = _
    rw [monomial_eq', Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, IR.tt_C ca, map_mul, show th p n (C a) = .C (PadicInt.toZMod a) by simp [th], PowerSeries.coeff_C_mul]
    simp only [map_prod, map_pow, e, ← pow_mul, Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow, ← σ.sum_comp, Function.comp, σ.symm_apply_apply, mul_ite, mul_one, mul_zero]
  have := ((WithPiTopology.hasSum_of_monomials_self f).map l cl).unique (hasSum_single (Finsupp.equivFunOnFinite.symm (c ∘ σ.symm)) fun d o => by
    rw [Function.comp, ml]
    split_ifs with v
    · exact by_contra fun y => o (by rw [← mn (d ∘ σ) (by simpa [Function.comp_assoc] using y) v.ge]; simp [Function.comp_assoc])
    · rfl)
  rw [Function.comp, ml, if_pos (by simp [N])] at this
  rw [← this]
  show PowerSeries.coeff N (th p n (α _)) = _
  rw [z, map_zero]
theorem exists_weierstrass_polynomial_and_eliminant (n : ℕ) : ∃ ι : MvPowerSeries (Fin n) ℤ_[p] →+* MvPowerSeries (Fin (n + 1)) ℤ_[p], Continuous ι ∧ (∀ i, ι (X i) = X i.succ) ∧ ∀ F, th p n F ≠ 0 →
    (∃ P : Polynomial _, P.Monic ∧ ∀ E : _ →+* ℂ_[p], E F = 0 → (P.map (E.comp ι)).IsRoot (E (X 0))) ∧ ∀ G, IsRelPrime F G → ∃ R ≠ 0, ∀ E : _ →+* ℂ_[p], E F = 0 → E G = 0 → E (ι R) = 0 := by
  let e := (finSuccEquiv ℤ_[p] n).toRingEquiv
  refine ⟨e.symm.toRingHom.comp PowerSeries.C, continuous_pi fun d => ?_, fun i => e.symm_apply_eq.2 (by simp [e]), fun F h => ?_⟩
  · refine Continuous.congr (f := fun b => coeff d.tail (PowerSeries.coeff (d 0) (PowerSeries.C b))) ?_ fun b => ?_
    · simp only [PowerSeries.coeff_C]
      split_ifs
      · exact WithPiTopology.continuous_coeff _ _
      · exact continuous_const
    · rw [← e.apply_symm_apply (PowerSeries.C b)]
      exact (coeff_coeff_finSuccEquiv ..).trans (by rw [Finsupp.cons_tail]; rfl)
  have := (IR.isAdicComplete_and_uniqueFactorization_mvPowerSeries (A := ℤ_[p]) n).1
  have := (IR.isAdicComplete_and_uniqueFactorization_mvPowerSeries (A := ℤ_[p]) (n + 1)).2
  obtain ⟨f, u, H⟩ := (e F).exists_isWeierstrassFactorization fun z => h (PowerSeries.ext fun N => by
    have := congrArg (PowerSeries.coeff N) z
    rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, PadicInt.not_isUnit_iff, ← IR.toZMod_eq_zero_iff_norm_lt_one₃] at this
    exact this)
  have := H.isDistinguishedAt.monic.finite_quotient
  have := Module.Finite.equiv H.algEquivQuotient.toLinearEquiv
  have nt : ∀ E : _ →+* ℂ_[p], E F = 0 → ∀ a ∈ Ideal.span {e F}, E.comp e.symm.toRingHom a = 0 := fun E z a m => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 m
    simp [z]
  refine ⟨?_, fun G r => ?_⟩
  · obtain ⟨P, m, z⟩ := Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin n) ℤ_[p]) (Ideal.Quotient.mk (Ideal.span {e F}) PowerSeries.X)
    refine ⟨P, m, fun E o => ?_⟩
    have := congrArg (Ideal.Quotient.lift _ _ (nt E o)) z
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, show X 0 = e.symm PowerSeries.X from e.eq_symm_apply.2 (by simp [e])]
    exact this
  · obtain ⟨R, r0, d, z⟩ := (Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin n) ℤ_[p]) (Ideal.Quotient.mk (Ideal.span {e F}) (e G))).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_iff_right.2 ((Ideal.Quotient.mk_surjective.comp e.surjective).forall.2 fun a o => by
        rw [Function.comp, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, map_dvd_iff] at o
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (map_dvd e (r.dvd_of_dvd_mul_right o)))))
    refine ⟨R, r0, fun E o o' => (congrArg (Ideal.Quotient.lift _ _ (nt E o)) z).trans ?_⟩
    simp [o']
theorem c2_holds : C2 := by
  intro p _ I _ _ _ _ f g rp nd
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := I))
  let σ := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨k, k0, kr⟩ := kronecker_subst_firstAxis_ne_zero σ nd
  replace k0 := k0 0 rfl
  obtain ⟨α, ca, ea⟩ := c2_ev (p := p) (fun i => (1 + X (0 : Fin (n + 2))) ^ p ^ k i * if i = σ 0 then 1 else 1 + X (σ.symm i)) fun i => by split_ifs <;> simp
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff (φ := (1 + X (σ 0) : MvPowerSeries I ℤ_[p]))).2 (by simp) |>.exists_right_inv
  have u1 : constantCoeff u = 1 := by simpa using congrArg constantCoeff hu
  obtain ⟨α', ca', ea'⟩ := c2_ev (p := p) (fun j => (1 + X (σ j)) * if j = 0 then 1 else u ^ p ^ k (σ j)) fun i => by split_ifs <;> simp [u1]
  have hu' : (1 + X 0) * α u = 1 := by simpa [ea, k0] using congrArg α hu
  let ε : _ ≃+* _ := RingEquiv.ofRingHom α α' (IR.continuous_eval_mvPowerSeries_ext (ca.comp ca') continuous_id fun j => by
      by_cases o : j = 0
      · simp [ea, ea', o, k0]
      · simp [ea, ea', o]; rw [mul_right_comm, ← mul_pow, hu']; simp) (IR.continuous_eval_mvPowerSeries_ext (ca'.comp ca) continuous_id (σ.surjective.forall.2 fun j => by
      by_cases o : j = 0
      · simp [ea, ea', o, k0]
      · simp [ea, ea', o]; rw [mul_left_comm, ← mul_pow, hu]; simp))
  obtain ⟨ι, cι, eι, W⟩ := exists_weierstrass_polynomial_and_eliminant (p := p) (n + 1)
  obtain ⟨⟨P, mP, hP⟩, W⟩ := W (α f) (kr _ α ca (σ.surjective.forall.2 fun j => by
    rw [ea, map_sub, map_one, map_mul, ← firstAxis_one_add_X_pow_sub_one (n + 1)]
    refine j.cases (by simp) fun j => by simp [th]))
  obtain ⟨R, r0, hR⟩ := W (α g) (ε.surjective.forall.2 fun d a b => (rp ((map_dvd_iff ε).1 a) ((map_dvd_iff ε).1 b)).map ε)
  have := (IR.isAdicComplete_and_uniqueFactorization_mvPowerSeries (A := ℤ_[p]) (n + 1)).2
  obtain ⟨a, R, nR, rfl⟩ := WfDvdMonoid.max_power_factor' r0 (x := (p : MvPowerSeries (Fin (n + 1)) ℤ_[p])) fun o => PadicInt.prime_p.not_unit (by simpa using isUnit_iff_constantCoeff.1 o)
  obtain ⟨k', k0', kr'⟩ := kronecker_subst_firstAxis_ne_zero (.refl _) nR
  replace k0' : k' 0 = 0 := k0' 0 rfl
  obtain ⟨ψ, cψ, eψ⟩ := c2_ev (p := p) (fun i => (1 + X (0 : Fin 1)) ^ p ^ k' i) fun i => by simp
  obtain ⟨ι0, c0, -, W0⟩ := exists_weierstrass_polynomial_and_eliminant (p := p) 0
  obtain ⟨⟨P', mP', hP'⟩, -⟩ := W0 (ψ R) (kr' _ ψ cψ fun i => by rw [eψ, map_sub, map_one, firstAxis_one_add_X_pow_sub_one])
  obtain ⟨ι1, c1, e1, -⟩ := exists_weierstrass_polynomial_and_eliminant (p := p) 1
  obtain ⟨β, cβ, eβ⟩ := c2_ev (p := p) (Fin.cons (1 + X (0 : Fin 2)) fun i => (1 + X 1) ^ p ^ k' i : Fin (n + 2) → _) fun i => i.cases (by simp) (by simp)
  have bi : β.comp ι = ι1.comp ψ := IR.continuous_eval_mvPowerSeries_ext (cβ.comp cι) (c1.comp cψ) fun i => by simp [eι, eβ, eψ, e1]
  have f1 := Polynomial.finite_setOf_isRoot (mP'.map ((zC p).comp constantCoeff)).ne_zero
  have f2 : {e : MvPowerSeries (Fin 1) ℤ_[p] →+* ℂ_[p] | Continuous e ∧ (P'.map ((zC p).comp constantCoeff)).IsRoot (e (X 0))}.Finite :=
    .of_finite_image (f := fun e => e (X 0)) (f1.subset (by rintro _ ⟨e, m, rfl⟩; exact m.2)) fun e m e' m' w => IR.continuous_eval_mvPowerSeries_ext m.1 m'.1 fun i => by rwa [Subsingleton.elim i 0]
  have f3 := (f2.biUnion fun e _ => Polynomial.finite_setOf_isRoot (mP.map (e.comp ψ)).ne_zero).union f1
  obtain ⟨m, hm⟩ := (f3.image fun z => sInf {n | (1 + z) ^ p ^ n = 1}).bddAbove
  refine ⟨β.comp α, m, fun N ev t => ⟨⟨t.1.comp (cβ.comp ca), σ.surjective.forall.2 fun j => ?_⟩, fun h => ?_⟩⟩
  · have r : ∀ i a, ((1 + ev (X i)) ^ a) ^ p ^ N = 1 := fun i a => by rw [pow_right_comm, t.2, one_pow]
    refine j.cases (by simp [ea, eβ, r]) fun j => by simp [ea, eβ, r, mul_pow]
  rcases h with h | h
  · have a : ev (X 0) = 0 := by simpa [ea, eβ, k0] using h.2 (σ 0)
    have b : ev (X 1) = 0 := by simpa [ea, eβ, k0', a] using h.2 (σ (Fin.succ 0))
    exact ⟨t.1, Fin.forall_fin_two.2 (by simp [a, b])⟩
  have a := hR (ev.comp β) h.1 h.2
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, mul_eq_zero_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))] at a
  have b := hP' (ev.comp ι1) ((congrArg ev (DFunLike.congr_fun bi R)).symm.trans a)
  rw [show (ev.comp ι1).comp ι0 = (zC p).comp constantCoeff from IR.continuous_eval_mvPowerSeries_ext ((t.1.comp c1).comp c0) pt_z.1 (·.elim0)] at b
  have c := hP (ev.comp β) h.1
  rw [RingHom.comp_assoc, bi] at c
  refine ⟨t.1, fun i => ?_⟩
  have l := hm ⟨ev (X i), by
    revert i
    exact Fin.forall_fin_two.2 ⟨_root_.Or.inl (Set.mem_iUnion₂.2 ⟨ev.comp ι1, ⟨t.1.comp c1, b⟩, by simpa [eβ, RingHom.comp_assoc] using c⟩), _root_.Or.inr (by simpa [e1] using b)⟩, rfl⟩
  rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, show (1 + ev (X i)) ^ p ^ _ = 1 from Nat.sInf_mem (s := {n | (1 + ev (X i)) ^ p ^ n = 1}) ⟨N, t.2 i⟩, one_pow]
end ProPGrothendieck.PowerSeriesLayers
