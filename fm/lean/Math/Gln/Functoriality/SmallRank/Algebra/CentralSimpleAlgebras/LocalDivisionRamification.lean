import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionResidueField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open Polynomial

namespace DefiniteUnitaryGroup
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (ρ : Res D κ)
  (hρ : ∀ a, ρ.red (inc D a) = algebraMap F κ (r.red a))
  (H1 : ∀ x : D, ‖x‖ ≤ 1 → ∀ i, ‖(minpoly k x).coeff i‖ ≤ 1) {n : ℕ}
  (H2 : ∀ x : D, (minpoly k x).natDegree ≤ n)

set_option linter.unusedSectionVars false

include H1 in
theorem min_lift (x : closedUnitBallSubring₉ D) : ∃ p : (closedUnitBallSubring₉ k)[X], p.map (closedUnitBallSubring₉ k).subtype = minpoly k (x : D) ∧
    p.natDegree = (minpoly k (x : D)).natDegree ∧ p.Monic ∧ evalUnitBallPolynomial p x = 0 := by
  obtain ⟨p, h1, h2, h3⟩ := lifts_and_natDegree_eq_and_monic (f := (closedUnitBallSubring₉ k).subtype)
    (p := minpoly k (x : D))
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, H1 x x.2 i⟩, rfl⟩)
    (minpoly.monic (Algebra.IsIntegral.isIntegral (x : D)))
  exact ⟨p, h1, h2, h3, Subtype.ext (by rw [coe_unitBallEval, h1, minpoly.aeval]; rfl)⟩

include hρ H1 in
theorem deg_red_le (x : closedUnitBallSubring₉ D) :
    (minpoly F (ρ.red x)).natDegree ≤ (minpoly k (x : D)).natDegree := by
  obtain ⟨p, -, h2, h3, h4⟩ := min_lift H1 x
  rw [← h2, ← h3.natDegree_map r.red]
  refine natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (h3.map _).ne_zero
  rw [← red_unitBallEval r ρ hρ, h4, map_zero]

theorem exists_gen : ∃ x : closedUnitBallSubring₉ D, (minpoly F (ρ.red x)).natDegree = Module.finrank F κ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F κ
  obtain ⟨x, rfl⟩ := ρ.surj a
  exact ⟨x, (Field.primitive_element_iff_minpoly_natDegree_eq F _).1 ha⟩

include hρ H1 H2 in
theorem e_f (hn : 1 < n) (hd : Module.finrank k D = n ^ 2) (π : k) (h0 : π ≠ 0)
    (H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖π‖ ^ m) :
    Module.finrank F κ = n ∧ ∃ P : D, ‖P‖ ^ n = ‖π‖ := by
  classical
  have hf : Module.finrank F κ ≤ n := by
    obtain ⟨x, hx⟩ := exists_gen (F := F) ρ
    exact hx ▸ (deg_red_le r ρ hρ H1 x).trans (H2 _)
  have hπ : 0 < ‖π‖ := norm_pos_iff.2 h0
  let b := Module.finBasis F κ
  choose x hx using fun i => ρ.surj (b i)
  let J := {j : Fin n // ∃ y : D, ‖y‖ ^ n = ‖π‖ ^ (j : ℕ)}
  choose y hy using fun j : J => j.2
  let W := Submodule.span k (Set.range fun p : Fin (Module.finrank F κ) × J => (x p.1 : D) * y p.2)
  have step : ∀ z : D, z ≠ 0 → ∃ w ∈ W, ‖z - w‖ < ‖z‖ := by
    intro z hz
    obtain ⟨m, hm⟩ := H3 z hz
    have hn' : (0 : ℤ) < n := by omega
    have hj0 := Int.emod_nonneg m hn'.ne'
    have hj1 := Int.emod_lt_of_pos m hn'
    let c : k := π ^ (m / n)
    have hc : c ≠ 0 := zpow_ne_zero _ h0
    have h2 : ‖c⁻¹ • z‖ ^ n = ‖π‖ ^ (m % n).toNat := by
      rw [norm_smul, mul_pow, hm, norm_inv, norm_zpow, ← zpow_neg, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ hπ.ne', ← zpow_natCast, Int.toNat_of_nonneg hj0]
      congr 1
      have := Int.emod_add_mul_ediv m n
      linarith
    let j : J := ⟨⟨(m % n).toNat, by omega⟩, _, h2⟩
    have h3 : ‖y j‖ = ‖c⁻¹ • z‖ := by
      rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : n ≠ 0), hy, h2]
    have h4 : y j ≠ 0 := by
      rw [← norm_ne_zero_iff, h3, norm_ne_zero_iff]; exact smul_ne_zero (inv_ne_zero hc) hz
    let u : closedUnitBallSubring₉ D := ⟨c⁻¹ • z * (y j)⁻¹, by
      change ‖_‖ ≤ 1
      rw [norm_mul, norm_inv, ← h3, mul_inv_cancel₀ (norm_ne_zero_iff.2 h4)]⟩
    choose a ha using fun i => r.surj (b.repr (ρ.red u) i)
    have h5 : ρ.red u = ρ.red (∑ i, inc D (a i) * x i) := by
      simp only [map_sum, map_mul, hρ, ha, hx, ← Algebra.smul_def, b.sum_repr]
    rw [ρ.eq] at h5
    refine ⟨c • ((∑ i, inc D (a i) * x i : closedUnitBallSubring₉ D) * y j), W.smul_mem _ ?_, ?_⟩
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      refine W.sum_mem fun i _ => ?_
      rw [Subring.coe_mul, inc_coe, mul_assoc, ← Algebra.smul_def]
      exact W.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · have e : z = c • ((u : D) * y j) := by
        simp only [u]
        rw [inv_mul_cancel_right₀ h4, smul_inv_smul₀ hc]
      have e2 : ‖z‖ = ‖c‖ * ‖y j‖ := by
        rw [h3, ← norm_smul, smul_inv_smul₀ hc]
      rw [e2]
      nth_rewrite 1 [e]
      rw [← smul_sub, ← sub_mul, norm_smul, norm_mul]
      exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (norm_pos_iff.2 h4) h5) (norm_pos_iff.2 hc)
  have hW : ⊤ ≤ W := by
    intro z _
    have := FiniteDimensional.proper k D
    obtain ⟨w, hw, h⟩ := W.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, W.zero_mem⟩ z
    by_contra hz
    obtain ⟨w', hw', h'⟩ := step (z - w) fun h => hz (sub_eq_zero.1 h ▸ hw)
    have := Metric.infDist_le_dist_of_mem (x := z) (W.add_mem hw hw')
    rw [h, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
    exact h'.not_ge this
  have hc := finrank_le_of_span_eq_top (top_le_iff.1 hW)
  rw [hd, Fintype.card_prod, Fintype.card_fin] at hc
  have hJ : Fintype.card J ≤ n := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  refine ⟨by nlinarith, ?_⟩
  by_contra hP
  have := Fintype.card_subtype_lt (p := fun j : Fin n => ∃ y : D, ‖y‖ ^ n = ‖π‖ ^ (j : ℕ))
    (x := ⟨1, hn⟩) (by simpa using hP)
  rw [Fintype.card_fin] at this
  change Fintype.card J < n at this
  nlinarith

include hρ H1 H2 in
theorem not_triv (hn : 1 < n) (hf : Module.finrank F κ = n)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a) :
    ¬ ∀ z t, ρ.red (cjD z t) = ρ.red t := by
  intro hT
  obtain ⟨θ, hθ⟩ := exists_gen (F := F) ρ
  obtain ⟨p, -, h2, h3, h4⟩ := min_lift H1 θ
  have h5 : p.map r.red = minpoly F (ρ.red θ) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (h3.map _) (minpoly.dvd _ _ ?_) ?_
    · rw [← red_unitBallEval r ρ hρ, h4, map_zero]
    · rw [h3.natDegree_map, h2, hθ, hf]; exact H2 _
  obtain ⟨a, ha⟩ := hc θ fun y => by
    by_contra hy
    obtain ⟨u, h6, h7⟩ := unitBallEval_leibniz_mod_maximalIdeal r ρ hρ hT θ y (Units.mk0 _ (sub_ne_zero.2 hy)) rfl p
    rw [h4, eq_comm] at h6
    have : u = 0 := by simpa [sub_ne_zero.2 hy] using h6
    rw [this, map_zero, h5] at h7
    exact (Algebra.IsSeparable.isSeparable F (ρ.red θ)).aeval_derivative_ne_zero
      (minpoly.aeval _ _) h7.symm
  have := deg_red_le r ρ hρ H1 θ
  rw [hθ, hf, ha, minpoly.eq_X_sub_C, natDegree_X_sub_C] at this
  omega

include hρ H1 H2 in
theorem exists_frob (hn : n.Prime) (hf : Module.finrank F κ = n)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a) (P : Dˣ)
    (hP : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖(P : D)‖ ^ m) :
    ∃ s : ℕ, s.Coprime n ∧ ∀ t, ρ.red (cjD P t) = ρ.red t ^ Fintype.card F ^ s := by
  let σ₀ : κ →+* κ := ρ.red.liftOfSurjective ρ.surj ⟨ρ.red.comp (cjD P), fun a ha => by
      rw [RingHom.mem_ker] at *
      rw [RingHom.comp_apply, ρ.ker, norm_unitBallConj]
      exact (ρ.ker a).1 ha⟩
  have hσ : ∀ t, σ₀ (ρ.red t) = ρ.red (cjD P t) := fun t => by
    simp only [σ₀]
    rw [RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]; rfl
  let σ : κ →ₐ[F] κ := { σ₀ with
    commutes' := fun a => by
      obtain ⟨a, rfl⟩ := r.surj a
      rw [← hρ]
      refine (hσ _).trans (congrArg _ (Subtype.ext ?_))
      rw [coe_unitBallConj, inc_coe, ← Algebra.commutes, Units.mul_inv_cancel_right] }
  obtain ⟨s, hs⟩ := (FiniteField.bijective_frobeniusAlgHom_pow F κ).2 σ
  have h1 : ∀ t, ρ.red (cjD P t) = ρ.red t ^ Fintype.card F ^ (s : ℕ) := fun t => by
    rw [← hσ]
    change σ _ = _
    rw [← hs, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  refine ⟨s, ?_, h1⟩
  refine ((Nat.coprime_of_lt_prime ?_ (hf ▸ s.2) hn)).symm
  intro h0
  simp only [h0, pow_zero, pow_one] at h1
  apply not_triv r ρ hρ H1 H2 hn.one_lt hf hc
  have hm : ∀ z z' : Dˣ, ∀ t, cjD (z * z') t = cjD z (cjD z' t) := fun z z' t =>
    Subtype.ext (by simp [coe_unitBallConj, mul_assoc])
  let T : Subgroup Dˣ :=
    { carrier := {z | ∀ t, ρ.red (cjD z t) = ρ.red t}
      mul_mem' := fun ha hb t => by rw [hm, ha, hb]
      one_mem' := fun t => congrArg _ (Subtype.ext (by simp [coe_unitBallConj]))
      inv_mem' := fun {z} hz t => by
        rw [← hz, ← hm]; exact congrArg _ (Subtype.ext (by simp [coe_unitBallConj])) }
  intro z
  obtain ⟨m, h⟩ := hP z z.ne_zero
  have hu : z * P ^ (-m) ∈ T := fun t => by
    set u := z * P ^ (-m) with hu
    have h2 : ‖(u : D)‖ = 1 := by
      rw [hu, Units.val_mul, norm_mul, h, Units.val_zpow_eq_zpow_val, norm_zpow,
        ← zpow_add₀ (norm_ne_zero_iff.2 P.ne_zero)]
      simp
    let u' : closedUnitBallSubring₉ D := ⟨u, h2.le⟩
    have h3 : cjD u t * u' = u' * t := Subtype.ext (by simp [coe_unitBallConj, u'])
    have h4 := congrArg ρ.red h3
    rw [map_mul, map_mul, mul_comm] at h4
    exact mul_left_cancel₀ (ρ.ne.2 h2) h4
  have := T.mul_mem hu (T.zpow_mem (show P ∈ T from h1) m)
  rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at this

end DefiniteUnitaryGroup
end
section

open Polynomial

namespace DefiniteUnitaryGroup
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (ρ : Res D κ)
  (hρ : ∀ a, ρ.red (inc D a) = algebraMap F κ (r.red a))
  (H1 : ∀ x : D, ‖x‖ ≤ 1 → ∀ i, ‖(minpoly k x).coeff i‖ ≤ 1) {n : ℕ}

set_option linter.unusedSectionVars false

include hρ in
theorem hensel (g : (closedUnitBallSubring₉ k)[X]) (a : κ) (h0 : aeval a (g.map r.red) = 0)
    (h1 : aeval a (g.map r.red).derivative ≠ 0) : ∃ x : closedUnitBallSubring₉ D, ρ.red x = a ∧ evalUnitBallPolynomial g x = 0 := by
  have := FiniteDimensional.proper k D
  obtain ⟨θ, rfl⟩ := ρ.surj a
  have hc : IsCompact (Metric.closedBall (0 : D) 1 ∩ Metric.ball (θ : D) 1) :=
    (isCompact_closedBall _ _).inter_right (IsUltrametricDist.isClosed_ball _ _)
  obtain ⟨x, ⟨hx1, hx2⟩, hmin⟩ := hc.exists_isMinOn
    ⟨θ, mem_closedBall_zero_iff.2 (norm_coe_closedUnitBallSubring_le_one θ), Metric.mem_ball_self one_pos⟩
    (f := fun x : D => ‖aeval x (g.map (closedUnitBallSubring₉ k).subtype)‖)
    (Polynomial.continuous_aeval _).norm.continuousOn
  lift x to closedUnitBallSubring₉ D using mem_closedBall_zero_iff.1 hx1
  have hx : ρ.red x = ρ.red θ := ρ.eq.2 (by rwa [Metric.mem_ball, dist_eq_norm] at hx2)
  refine ⟨x, hx, by_contra fun he => ?_⟩
  have he1 : ‖(evalUnitBallPolynomial g x : D)‖ < 1 := by rw [← ρ.ker, red_unitBallEval r ρ hρ, hx, h0]
  have he0 : 0 < ‖(evalUnitBallPolynomial g x : D)‖ := norm_pos_iff.2 fun h => he (Subtype.ext h)
  have hd : ‖(evalUnitBallPolynomial g.derivative x : D)‖ = 1 := by
    rwa [← ρ.ne, red_unitBallEval r ρ hρ, hx, ← derivative_map]
  have hd0 : (evalUnitBallPolynomial g.derivative x : D) ≠ 0 := by rw [← norm_ne_zero_iff, hd]; simp
  have hh : ‖-((evalUnitBallPolynomial g.derivative x : D)⁻¹ * evalUnitBallPolynomial g x)‖ = ‖(evalUnitBallPolynomial g x : D)‖ := by simp [hd]
  let h : closedUnitBallSubring₉ D := ⟨-((evalUnitBallPolynomial g.derivative x : D)⁻¹ * evalUnitBallPolynomial g x), (hh.trans_lt he1).le⟩
  have hcm : Commute x h := Subtype.ext
    ((((commute_unitBallEval g.derivative x).map (closedUnitBallSubring₉ D).subtype).inv_right₀.mul_right
      ((commute_unitBallEval g x).map (closedUnitBallSubring₉ D).subtype)).neg_right).eq
  obtain ⟨c, e⟩ := unitBallEval_taylor g hcm
  have e2 : evalUnitBallPolynomial g x + evalUnitBallPolynomial g.derivative x * h = 0 := Subtype.ext (by simp [h, hd0])
  rw [e2, zero_add] at e
  have hm : ((x + h : closedUnitBallSubring₉ D) : D) ∈ Metric.closedBall (0 : D) 1 ∩ Metric.ball (θ : D) 1 := by
    refine ⟨mem_closedBall_zero_iff.2 (norm_coe_closedUnitBallSubring_le_one _), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← ρ.eq, map_add, hx, (ρ.ker h).2 (hh.trans_lt he1), add_zero]
  have := hmin hm
  simp only [Set.mem_ofPred_eq, ← coe_unitBallEval] at this
  rw [e, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, show ‖(h : D)‖ = _ from hh] at this
  have hc1 := norm_coe_closedUnitBallSubring_le_one c
  nlinarith [mul_pos he0 he0]

include hρ H1 in
theorem exists_min (hn : n.Prime) (hf : Module.finrank F κ = n) (u : closedUnitBallSubring₉ k) (a : κ)
    (ha : a ∉ (algebraMap F κ).range) (hu : r.red u = Algebra.norm F a) :
    ∃ x : D, (minpoly k x).natDegree = n ∧ (-1) ^ n * (minpoly k x).coeff 0 = u := by
  have hi : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  have hd : (minpoly F a).natDegree = n := by
    rcases (Nat.dvd_prime hn).1 (hf ▸ minpoly.degree_dvd hi) with h | h
    · exact absurd (minpoly.natDegree_eq_one_iff.1 h) ha
    · exact h
  have hc : (Algebra.lmul F κ a).charpoly = minpoly F a := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (LinearMap.charpoly_monic _) ?_ ?_
    · rw [← minpoly.algHom_eq _ (Algebra.lmul_injective (R := F)) a]
      exact LinearMap.minpoly_dvd_charpoly _
    · rw [LinearMap.charpoly_natDegree, hf, hd]
  have h0 : r.red u = (-1) ^ n * (minpoly F a).coeff 0 := by
    rw [hu, Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hf, ← hc]
  obtain ⟨p, h1, h2, h3⟩ := lifts_and_natDegree_eq_and_monic (f := r.red) (p := minpoly F a)
    ((lifts_iff_coeff_lifts _).2 fun i => r.surj _) (minpoly.monic hi)
  let g := p + C ((-1) ^ n * u - p.coeff 0)
  have hg : g.IsMonicOfDegree n :=
    IsMonicOfDegree.add_right ⟨h2.trans hd, h3⟩ (by rw [natDegree_C]; exact hn.pos)
  have hs : ((-1 : F) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hg1 : g.map r.red = minpoly F a := by
    rw [Polynomial.map_add, h1, map_C, map_sub, map_mul, h0, ← coeff_map, h1, map_pow, map_neg, map_one,
      ← mul_assoc, hs]
    simp
  obtain ⟨x, hx1, hx2⟩ := hensel r ρ hρ g a (by rw [hg1, minpoly.aeval]) (by
    rw [hg1]
    exact (Algebra.IsSeparable.isSeparable F a).aeval_derivative_ne_zero (minpoly.aeval _ _))
  have h4 := deg_red_le r ρ hρ H1 x
  rw [hx1, hd] at h4
  have h5 : g.map (closedUnitBallSubring₉ k).subtype = minpoly k (x : D) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (hg.monic.map _) (minpoly.dvd _ _ ?_) ?_
    · rw [← coe_unitBallEval, hx2]; rfl
    · rwa [hg.monic.natDegree_map, hg.natDegree_eq]
  refine ⟨x, by rw [← h5, hg.monic.natDegree_map, hg.natDegree_eq], ?_⟩
  have h6 : g.coeff 0 = (-1) ^ n * u := by rw [coeff_add, coeff_C_zero, add_sub_cancel]
  rw [← h5, coeff_map, h6]
  simp [← mul_assoc, ← mul_pow]

include hρ H1 in
theorem norm_surj (hn : n.Prime) (hf : Module.finrank F κ = n) (N : D → k)
    (hm : ∀ x y, N (x * y) = N x * N y)
    (hN : ∀ x, (minpoly k x).natDegree = n → N x = (-1) ^ n * (minpoly k x).coeff 0)
    (u : k) (hu : ‖u‖ = 1) : ∃ x, N x = u := by
  have key : ∀ (u : closedUnitBallSubring₉ k) (a : κ), a ∉ (algebraMap F κ).range → r.red u = Algebra.norm F a →
      ∃ x, N x = u := fun u a ha hu => by
    obtain ⟨x, h1, h2⟩ := exists_min r ρ hρ H1 hn hf u a ha hu
    exact ⟨x, (hN x h1).trans h2⟩
  lift u to closedUnitBallSubring₉ k using hu.le
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective F κ (r.red u)
  by_cases h : a ∈ (algebraMap F κ).range
  swap
  · exact key u a h ha.symm
  obtain ⟨θ, hθ⟩ := exists_gen (F := F) ρ
  have hγ : ρ.red θ ∉ (algebraMap F κ).range := fun h => by
    rw [minpoly.natDegree_eq_one_iff.2 h, hf] at hθ
    exact hn.one_lt.ne hθ
  generalize ρ.red θ = γ at hγ
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hγ (zero_mem _)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at ha
    exact r.ne.2 hu ha.symm
  obtain ⟨u0, h0⟩ := r.surj (Algebra.norm F γ)
  have hN0 : Algebra.norm F γ ≠ 0 := Algebra.norm_ne_zero_iff.2 hγ0
  have h1 : ‖(u0 : k)‖ = 1 := r.ne.1 (h0 ▸ hN0)
  have h2 : (u0 : k) ≠ 0 := by rw [← norm_ne_zero_iff, h1]; simp
  let u1 : closedUnitBallSubring₉ k := ⟨u / u0, by change ‖_‖ ≤ 1; rw [norm_div, hu, h1, div_one]⟩
  have h3 : u0 * u1 = u := Subtype.ext (mul_div_cancel₀ _ h2)
  obtain ⟨x, hx⟩ := key u0 γ hγ h0
  obtain ⟨y, hy⟩ := key u1 (a / γ) (by
    rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := h
    refine hγ ⟨d / c, ?_⟩
    rw [map_div₀, hc]
    field_simp) (by
    apply mul_left_cancel₀ hN0
    rw [← map_mul, mul_div_cancel₀ _ hγ0, ha, ← h0, ← map_mul, h3])
  exact ⟨x * y, by rw [hm, hx, hy, ← h3]; rfl⟩

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement

namespace DefiniteUnitaryGroup

theorem div_main {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
    [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {F : Type} [Field F] [Fintype F]
    (r : Res k F) {n : ℕ} (hn : n.Prime) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k))
    (ex : ∀ x : D, ∃ q, IsPrd n k x q) (root : ∀ (x : D) q, IsPrd n k x q → aeval x q = 0)
    (mul : ∀ x y : D, reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a)
    (π : k) (h0 : π ≠ 0) (hπ : ∀ c : k, c ≠ 0 → ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m) :
    ∃ (O : Subring D) (P : Dˣ) (κ : Type) (_ : Field κ) (_ : Fintype κ) (red : O →+* κ) (s : ℕ),
      (∀ x, x ∈ O ↔ ‖reducedNorm₂ n k x‖ ≤ 1) ∧ @IsOpen _ (moduleTopology k D) (O : Set D) ∧
      @IsCompact _ (moduleTopology k D) (O : Set D) ∧ ‖reducedNorm₂ n k (P : D)‖ = ‖π‖ ∧
      Fintype.card κ = Fintype.card F ^ n ∧ Function.Surjective red ∧
      (∀ x : O, red x = 0 ↔ ‖reducedNorm₂ n k (x : D)‖ < 1) ∧ s.Coprime n ∧
      (∀ x y : O, (y : D) * P = P * x → red y = red x ^ Fintype.card F ^ s) ∧
      (∀ (x : O) (a : k), (x : D) = algebraMap _ _ a → red x ^ Fintype.card F = red x) ∧
      ∀ u : k, ‖u‖ = 1 → ∃ x : D, reducedNorm₂ n k x = u := by
  obtain ⟨a, a1, a2, a3, H1⟩ := exists_abs hn.pos hd hu ex mul
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper k D
  have hmt : IsModuleTopology k D := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology k D]
  obtain ⟨κ, _, _, ⟨ρ⟩⟩ := exists_res D
  obtain ⟨φ, hρ⟩ := exists_alg r ρ
  let _ := φ.toAlgebra
  have hdv : ∀ (x : D) q, IsPrd n k x q → minpoly k x ∣ q := fun x q h => minpoly.dvd _ _ (root x q h)
  have H2 : ∀ x : D, (minpoly k x).natDegree ≤ n := fun x => by
    obtain ⟨q, h⟩ := ex x
    exact (natDegree_le_of_dvd (hdv x q h) h.1.ne_zero).trans_eq (natDegree_eq_of_isPrd hn.pos hd h)
  have H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖π‖ ^ m := fun x hx => by
    rw [a1]
    apply hπ
    rw [← norm_ne_zero_iff, ← a1]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  obtain ⟨hf, P, hP⟩ := e_f r ρ hρ H1 H2 hn.one_lt hd π h0 H3
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hn.ne_zero, eq_comm, norm_eq_zero] at hP
    exact h0 hP
  obtain ⟨s, hs, hs'⟩ := exists_frob r ρ hρ H1 H2 hn hf hc (Units.mk0 P hP0) fun x hx => by
    obtain ⟨m, h⟩ := H3 x hx
    refine ⟨m, ?_⟩
    rw [← pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hn.ne_zero, h, ← hP,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rfl
  have hb : (closedUnitBallSubring₉ D : Set D) = Metric.closedBall 0 1 :=
    Set.ext fun x => mem_closedBall_zero_iff.symm
  refine ⟨closedUnitBallSubring₉ D, Units.mk0 P hP0, κ, ‹_›, ‹_›, ρ.red, s, fun x => ?_, ?_, ?_, ?_, ?_, ρ.surj,
    fun x => ?_, hs, fun x y h => ?_, fun x c h => ?_,
    norm_surj r ρ hρ H1 hn hf _ mul fun x hx => ?_⟩
  · rw [← a1, pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne_zero]; rfl
  · rw [hb]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [hb]; exact isCompact_closedBall _ _
  · rw [← a1]; exact hP
  · rw [Module.card_eq_pow_finrank (K := F), hf]
  · rw [ρ.ker, ← a1, pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne_zero]
  · rw [← hs']
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_unitBallConj, ← h, Units.mul_inv_cancel_right]
  · have hc1 : ‖c‖ ≤ 1 := by rw [← norm_algebraMap' D, ← h]; exact norm_coe_closedUnitBallSubring_le_one x
    have e : x = inc D ⟨c, hc1⟩ := Subtype.ext h
    rw [e, hρ, ← map_pow, FiniteField.pow_card]
  · obtain ⟨q, h⟩ := ex x
    rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)) h.1 (hdv x q h)
      (by rw [natDegree_eq_of_isPrd hn.pos hd h, hx])]

theorem div_main' {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
    [iR : Ring D] [Nontrivial D] [Algebra k D] [Module.Finite k D] (hdiv : ∀ x : D, x ≠ 0 → IsUnit x)
    {F : Type} [Field F] [Fintype F]
    (r : Res k F) {n : ℕ} (hn : n.Prime) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k))
    (ex : ∀ x : D, ∃ q, IsPrd n k x q) (root : ∀ (x : D) q, IsPrd n k x q → aeval x q = 0)
    (mul : ∀ x y : D, reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a)
    (π : k) (h0 : π ≠ 0) (hπ : ∀ c : k, c ≠ 0 → ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m) :
    ∃ (O : Subring D) (P : Dˣ) (κ : Type) (_ : Field κ) (_ : Fintype κ) (red : O →+* κ) (s : ℕ),
      (∀ x, x ∈ O ↔ ‖reducedNorm₂ n k x‖ ≤ 1) ∧ @IsOpen _ (moduleTopology k D) (O : Set D) ∧
      @IsCompact _ (moduleTopology k D) (O : Set D) ∧ ‖reducedNorm₂ n k (P : D)‖ = ‖π‖ ∧
      Fintype.card κ = Fintype.card F ^ n ∧ Function.Surjective red ∧
      (∀ x : O, red x = 0 ↔ ‖reducedNorm₂ n k (x : D)‖ < 1) ∧ s.Coprime n ∧
      (∀ x y : O, (y : D) * P = P * x → red y = red x ^ Fintype.card F ^ s) ∧
      (∀ (x : O) (a : k), (x : D) = algebraMap _ _ a → red x ^ Fintype.card F = red x) ∧
      ∀ u : k, ‖u‖ = 1 → ∃ x : D, reducedNorm₂ n k x = u := by
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing D, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  exact div_main r hn hd hu ex root mul hc π h0 hπ

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement

namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E] (w : Pl E)

theorem res_fin : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
  Nat.finite_of_card_ne_zero (by rw [card_res w, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

theorem properSpace_adicCompletion₂ : ProperSpace (w.adicCompletion E) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers E)), res_fin w⟩

variable {w}
theorem nle (x : w.adicCompletion E) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (x : w.adicCompletion E) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff
theorem neq (x y : w.adicCompletion E) : ‖x‖ = ‖y‖ ↔ Valued.v x = Valued.v y := by
  simp only [le_antisymm_iff]
  exact and_congr Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_iff

theorem nzpow {π : w.adicCompletion E} (hπ : Valued.v π = WithZero.exp (-1 : ℤ))
    (c : w.adicCompletion E) (hc : c ≠ 0) : ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m := by
  refine ⟨-WithZero.log (Valued.v c), ?_⟩
  rw [← norm_zpow, neq, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  have h : Valued.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  simp [WithZero.exp_log h]

variable (w)
theorem nonempty_residueData_adicCompletion : Nonempty (Res (w.adicCompletion E)
    (IsLocalRing.ResidueField (w.adicCompletionIntegers E))) := by
  let j : closedUnitBallSubring₉ (w.adicCompletion E) →+* w.adicCompletionIntegers E :=
    (closedUnitBallSubring₉ _).subtype.codRestrict _ fun x => (nle x.1).1 x.2
  refine ⟨⟨(IsLocalRing.residue _).comp j, fun y => ?_, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨⟨x, (nle x.1).2 x.2⟩, rfl⟩
  · rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, nlt]
    exact Valuation.mem_maximalIdeal_iff _ _

end

theorem tDiv : LocalDivisionAlgebraProperties := by
  intro n E _ _ _ B _ _ _ _ _ w hn _ hd nf hdiv
  have := res_fin w
  have := Fintype.ofFinite (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
  have hF := card_res w
  rw [Nat.card_eq_fintype_card] at hF
  have := properSpace_adicCompletion₂ w
  obtain ⟨r⟩ := nonempty_residueData_adicCompletion w
  obtain ⟨π, hπ⟩ := exists_unif w
  have h0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨O, P, κ, _, _, red, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    div_main' (k := Ew E w) (D := LocalAlgebraAt B w) hdiv r hn
      (by rw [← hd]; exact Module.finrank_baseChange) (unit_n E _ hn.pos) (nf.ex _) (nf.root _)
      (nf.mul _) exists_eq_algebraMap_of_central_baseChange π h0 (nzpow hπ)
  rw [hF] at h5 h9 h10
  exact ⟨⟨O, P, κ, red, s, fun x => (h1 x).trans (nle _), h2, h3, ((neq _ _).1 h4).trans hπ, h5, h6,
    fun x => (h7 x).trans (nlt _), h8, h9, h10,
    fun u hu => h11 u (by rw [← norm_one (α := Ew E w), neq, hu, map_one])⟩⟩

end DefiniteUnitaryGroup
end
