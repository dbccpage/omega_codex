import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.ExactWeightStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.UnitLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.InnerCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Multiplicative MulAut
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
section
variable {p : ℕ} [Fact p.Prime] {M H : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [Group H] {ρ : H →* M} {A : H → M} (h : ∀ e, laL p (ρ e) (A e))
include h
theorem apply_inv_eq_neg (e : H) : A e⁻¹ = -A e := tendsto_nhds_unique (h e⁻¹) (by
  have := ((h e).mul (tendsto_pow_prime_pow_one_of_isLog (h e⁻¹))).neg
  rw [mul_one] at this
  exact this.congr fun k => by rw [smul_mul_assoc, sub_mul, ← map_pow, ← map_pow, ← map_mul, inv_pow, mul_inv_cancel, map_one, one_mul, ← smul_neg, neg_sub])
theorem apply_conj_eq_rho_conj (s e : H) : A (s * e * s⁻¹) = ρ s * A e * ρ s⁻¹ := tendsto_nhds_unique (h _) (by
  rw [map_mul, map_mul]
  exact isLogarithm_conj (h e) (S := ρ s) (S' := ρ s⁻¹) (by simp [← map_mul]) (by simp [← map_mul]))
variable [FiniteDimensional ℚ_[p] M] (N : Subgroup H) [nN : N.Normal]
theorem bracket_sub_smul_mem_span {s : H} {X : M} {q c : ℚ_[p]} (l : laL p q c) (e : ρ s * X * ρ s⁻¹ - q • X ∈ Submodule.span ℚ_[p] (A '' N)) : A s * X + X * A s⁻¹ - c • X ∈ Submodule.span ℚ_[p] (A '' N) := by
  have st : ∀ B ∈ Submodule.span ℚ_[p] (A '' N), ρ s * B * ρ s⁻¹ ∈ Submodule.span ℚ_[p] (A '' N) := fun B m => (Submodule.span_le (p := .comap (LinearMap.mulLeftRight ℚ_[p] (ρ s, ρ s⁻¹)) (.span ℚ_[p] (A '' N)))).2
    (by rintro _ ⟨n, o, rfl⟩; exact Submodule.subset_span ⟨_, nN.1 n o s, apply_conj_eq_rho_conj h s n⟩) m
  have pw : ∀ n : ℕ, ρ s ^ n * X * ρ s⁻¹ ^ n - q ^ n • X ∈ Submodule.span ℚ_[p] (A '' N) := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      convert add_mem (st _ i) (Submodule.smul_mem _ (q ^ n) e) using 1
      rw [pow_succ', pow_succ (ρ s⁻¹), pow_succ q]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_smul, mul_assoc, sub_add_sub_cancel]
  have t := ((((h s).mul_const X).mul (tendsto_pow_prime_pow_one_of_isLog (h s⁻¹))).add ((h s⁻¹).const_mul X)).sub (l.smul_const X)
  rw [mul_one] at t
  refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto t (.of_forall fun k => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ ((p : ℚ_[p]) ^ k)⁻¹ (pw (p ^ k))))
  simp only [smul_mul_assoc, mul_smul_comm, smul_assoc, ← smul_add, ← smul_sub, sub_mul, mul_sub, sub_smul, one_mul, mul_one, one_smul]
  congr 1; abel
theorem mul_sub_mem_span_image [IsUltrametricDist M] {n : H} (m : n ∈ N) (k : H) : A (n * k) - A k ∈ Submodule.span ℚ_[p] (A '' N) := by
  let y : ℕ → H := fun i => (n * k) ^ p ^ i * k⁻¹ ^ p ^ i
  have yN : ∀ i, y i ∈ N := fun i => (QuotientGroup.eq_one_iff _).1 (by simp [y, (QuotientGroup.eq_one_iff n).2 m])
  have t := ((h (n * k)).sub (h k)).mul (tendsto_pow_prime_pow_one_of_isLog (h k⁻¹))
  rw [mul_one] at t
  replace t : Tendsto (fun i => ((p : ℚ_[p]) ^ i)⁻¹ • (ρ (y i) - 1)) atTop _ := t.congr fun i => by
    rw [← smul_sub, smul_mul_assoc, sub_sub_sub_cancel_right, sub_mul, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, inv_pow k, mul_inv_cancel, map_one, ← inv_pow k]
  have u : Tendsto (fun i => ‖ρ (y i) - 1‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (by simpa only [y, map_mul ρ (_ ^ _), map_pow, mul_one] using (tendsto_pow_prime_pow_one_of_isLog (h (n * k))).mul (tendsto_pow_prime_pow_one_of_isLog (h k⁻¹)))
  have z : Tendsto (fun i => ((p : ℚ_[p]) ^ i)⁻¹ • (A (y i) - 0 - (ρ (y i) - 1))) atTop (𝓝 0) := squeeze_zero_norm' (a := fun i => p * ‖ρ (y i) - 1‖ * ‖((p : ℚ_[p]) ^ i)⁻¹ • (ρ (y i) - 1)‖) ((u.eventually (ge_mem_nhds (inv_prime_pos_and_le_half (p := p)).1)).mono fun i o => by
    rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lipschitz_norm_log_sub_log_sub_le le_rfl (by simp) o (h _) log_one_eq_zero) (norm_nonneg _)) (by simpa only [mul_zero, zero_mul] using (u.const_mul (p : ℝ)).mul t.norm)
  have := z.add t
  rw [zero_add] at this
  exact (Submodule.closed_of_finiteDimensional _).mem_of_tendsto this (.of_forall fun i => by
    rw [← smul_add, sub_add_cancel, sub_zero]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, yN i, rfl⟩))
end
theorem lw_eq_linearCombination {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (b : MulAut Q →₀ ℂ_[p]) (f) : lw b f = Finsupp.linearCombination ℂ_[p] (lg · f) b := rfl
theorem sub_smul_eq_sub_smul_sub_smul_sub {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (q : R) (a b c : M) : a - q • b = a - q • c - q • (b - c) := by rw [smul_sub, sub_sub_sub_cancel_right]
theorem exactWeightModInner_holds₂ : ExactWeightModInner := by
  classical
  rintro p hp Y τ s q u ⟨cτ, -, -, rel, -⟩ hs ht nq
  let H := Subgroup.closure {k : MulAut Y.Q | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}
  have iH : ∀ y, conj y ∈ H := fun y => cg_cl.2 ⟨(continuous_const.mul continuous_id).mul continuous_const, fun f o => C.form_comp_conj o trivial⟩
  have cz : ∀ y, Continuous fun z : ℤ_[p] => τ (ofAdd z) y := fun y => cτ.comp (continuous_ofAdd.prodMk continuous_const)
  have tH : ∀ z, τ z ∈ H := fun z => cg_cl.2 ⟨cτ.comp (Continuous.prodMk_right _), fun f o => funext fun y => PadicInt.denseRange_natCast.induction_on (p := fun z => f (τ (ofAdd z) y) = f y) z.toAdd
    (isClosed_eq (o.1.comp (cz y)) continuous_const) fun j => by rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact congrFun (((automorphism_condition_top_iff.1 ht).pow j).2 f o) y⟩
  obtain ⟨D, cp, hD, -⟩ := exists_compact_line_inner_group_pow_mem_layer τ cτ
  obtain ⟨G, c1, c2, c3, c4, -⟩ := (((cg_holds p Y).2.2 D cp).2.1 fun k m => let ⟨y, z, e⟩ := (hD k).1 m; e ▸ mul_mem (iH y) (tH z)).2 s (mem_normalizer_line_inner_group τ cτ hD hs.1 rel) hs
  refine ⟨G, (((cg_holds p Y).2.2 G c1).2.1 (c4.trans inf_le_left)).1, c1.1, c3, c2 ((hD _).2 ⟨1, ofAdd 1, by simp⟩), fun U cU n c γ α S hS => ?_⟩
  obtain ⟨O, j, cr, hN⟩ : ∃ N c, IsOpenCharacteristicSubgroup N ∧ ∀ f ∈ S, lgP N c f := by
    induction S using Finset.induction_on with
    | empty => exact ⟨⊤, 0, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, by simp⟩
    | insert f S _ ih =>
      obtain ⟨⟨u, M, m, k, v⟩, w⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      obtain ⟨N, c, h, i⟩ := ih w
      exact ⟨N ⊓ M, c + m, ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩, (Finset.forall_mem_insert _ _ _).2 ⟨logarithmCondition_mono ⟨u, v⟩ inf_le_right (by omega), fun f o => logarithmCondition_mono (i f o) inf_le_left (by omega)⟩⟩
  have sm : ∀ e : H, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e.1 := fun e => automorphism_condition_top_iff.2 (cg_cl.1 e.2)
  obtain ⟨d, ρ, R, φ, cR, h, -, k⟩ := exists_basis_over_subfield (SurfaceGroupOuterActions.M.mk_dense (C.proP_surfaceGroup Y) Y.sf) cr.1 ℚ_[p] ℂ_[p] H.subtype (fun e => (sm e).1) j fun e => cr.2 _ (sm e).1
  let M := SenTheoryCharts.Mx (Fin d) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
  have ex : ∀ e, ∃ A : Matrix (Fin d) (Fin d) ℚ_[p], laL p (M := M) (ρ e) A := fun e => exists_log_of_tendsto_pow_one (M := M) (by
    have := (cR.tendsto _).comp (tendsto_pi_nhds.2 (tendsto_aut_pow_apply (C.proP_surfaceGroup Y) Y.sf (sm e⁻¹)))
    rw [show (R fun y => y) = 1 by rw [← map_one ρ, (h 1).1, inv_one, map_one]; rfl] at this
    exact this.congr fun n => Eq.trans (by rw [(h _).1, ← inv_pow, map_pow]; rfl) (map_pow ρ e _))
  choose A hA using ex
  have ac : ∀ e (x : _ → ℂ_[p]), lgF φ (lgM (ρ e) x) = lgF φ x ∘ e⁻¹.1 := fun e x => funext fun q => by
    have : ∀ i q, φ i (e⁻¹.1 q) = _ := (h e).2
    simp only [Function.comp, scalarCombination_apply, baseChangeMulVec_apply, this, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have al : ∀ e (x : _ → ℂ_[p]), lg e⁻¹.1 (lgF φ x) = lgF φ (lgM (A e) x) := fun e x => funext fun y => Tendsto.limUnder_eq (by
    have ct : Continuous fun B : Matrix (Fin d) (Fin d) ℚ_[p] => lgF φ (lgM B x) y := by
      simp only [scalarCombination_apply, baseChangeMulVec_apply]
      exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ => ((continuous_algebraMap _ _).comp (continuous_apply_apply k i)).mul continuous_const).mul continuous_const
    refine ((ct.tendsto _).comp (hA e)).congr fun n => ?_
    show lgF φ (lgM (((p : ℚ_[p]) ^ n)⁻¹ • (ρ e ^ p ^ n - 1 : Matrix (Fin d) (Fin d) ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p]) x) y = _
    rw [matrixLogarithm_scalar_aux, ← map_pow, map_sub, map_one, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, ac, ← inv_pow e, map_inv₀, map_pow, map_natCast]
    rfl)
  let N := (In Y).subgroupOf H
  have : N.Normal := (show (In Y).Normal from ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨g y, by ext; simp⟩⟩).subgroupOf H
  have sp : ∀ B ∈ Submodule.span ℚ_[p] (A '' N), ∃ b : MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ U.map conj) ∧ ∀ x, lgF φ (lgM B x) = lw b (lgF φ x) := fun B m => by
    induction m using Submodule.span_induction with
    | mem B m =>
      obtain ⟨e, ⟨y, o⟩, rfl⟩ := m
      have := U.quotient_finite_of_isOpen cU.1
      obtain ⟨r, r0, -, w⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite y
      refine ⟨.single (e ^ r)⁻¹.1 (r : ℂ_[p])⁻¹, fun k m => Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ ⟨_, inv_mem w, by rw [map_inv, map_pow, o]; rfl⟩, fun x => ?_⟩
      rw [lw_eq_linearCombination, Finsupp.linearCombination_single, al, show A (e ^ r) = (r : ℚ_[p]) • A e from (tendsto_nhds_unique (X := M) (hA _) (map_pow ρ e r ▸ isLog_pow (hA e) r)).trans (Nat.cast_smul_eq_nsmul ..).symm,
        matrixLogarithm_scalar_aux, LinearMap.smul_apply, map_smul, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 r0.ne')]
    | zero => exact ⟨0, by simp, by simp [lw]⟩
    | add _ _ _ _ a b =>
      obtain ⟨a, a1, a2⟩ := a
      obtain ⟨b, b1, b2⟩ := b
      exact ⟨a + b, fun k m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (a1 k) (b1 k), fun x => by
        rw [map_add, LinearMap.add_apply, map_add, a2, b2, lw_eq_linearCombination, lw_eq_linearCombination, lw_eq_linearCombination, map_add]⟩
    | smul r _ _ a =>
      obtain ⟨a, a1, a2⟩ := a
      exact ⟨algebraMap _ ℂ_[p] r • a, fun k m => a1 k (Finsupp.support_smul m), fun x => by
        rw [matrixLogarithm_scalar_aux, LinearMap.smul_apply, map_smul, a2, lw_eq_linearCombination, lw_eq_linearCombination, map_smul]⟩
  let T := τ.codRestrict H tH
  have lz : ∀ z : ℤ_[p], A (T (ofAdd z)) = (z : ℚ_[p]) • A (T (ofAdd 1)) := fun z => tendsto_nhds_unique (X := M) (hA _) (isLogarithm_oneParameter_smul (M := M) (X := fun z => ρ (T (ofAdd z)))
    ((cR.comp (continuous_pi fun y => (cz y).comp continuous_neg)).congr fun z => by rw [(h _).1, ← map_inv]; rfl) (by rw [ofAdd_zero, map_one, map_one]; rfl) (fun a b => by rw [ofAdd_add, map_mul, map_mul]; rfl) (hA _) z)
  obtain ⟨l, l1, l2, -⟩ := fr_q nq
  let σ : H := ⟨s, Subgroup.subset_closure hs⟩
  let κ : H := ⟨_, iH c⁻¹⟩
  have kN : κ ∈ N := ⟨_, rfl⟩
  obtain ⟨b, b1, b2⟩ := sp _ (bracket_sub_smul_mem_span (M := M) hA N (s := σ) (X := A (κ * T (ofAdd (-n)))) l1 (by
    have := mul_sub_mem_span_image (M := M) hA N (mul_mem (this.1 κ kN σ) (show σ * T (ofAdd (-n)) * σ⁻¹ * (T (ofAdd (q * -n)))⁻¹ ∈ N from conj_line_mul_inv_scaled_mem_inner τ cτ hs.1 rel _)) (T (ofAdd (q * -n)))
    rw [show σ * κ * σ⁻¹ * (σ * T (ofAdd (-n)) * σ⁻¹ * (T (ofAdd (q * -n)))⁻¹) * T (ofAdd (q * -n)) = σ * (κ * T (ofAdd (-n))) * σ⁻¹ by group, apply_conj_eq_rho_conj (M := M) hA, lz, PadicInt.coe_mul, mul_smul, ← lz] at this
    convert sub_mem this (Submodule.smul_mem _ ((q : ℤ_[p]) : ℚ_[p]) (mul_sub_mem_span_image (M := M) hA N kN (T (ofAdd (-n))))) using 1
    exact sub_smul_eq_sub_smul_sub_smul_sub (M := M) _ _ _ _))
  refine ⟨-γ • b, fun k m => b1 k (Finsupp.support_smul m), fun f m => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, lgF φ x = f := ((k f).1 (hN f m)).imp fun x e => (funext (scalarCombination_apply φ x)).trans e
  have e1 : ∀ x, lg s (lgF φ x) = lgF φ (lgM (-A σ) x) := fun x => (al σ⁻¹ x).trans (by rw [apply_inv_eq_neg (M := M) hA]; rfl)
  have e2 : ∀ x, lg (τ (ofAdd 1) ^ n * conj c) (lgF φ x) = lgF φ (lgM (A (κ * T (ofAdd (-n)))) x) := fun x => .trans (congrArg (lg · _) (by
    show _ = (conj c⁻¹ * τ (ofAdd (-n)))⁻¹
    rw [mul_inv_rev, ← map_inv τ, ← map_inv conj, inv_inv, ← ofAdd_neg, neg_neg, ← nsmul_one, ofAdd_nsmul, map_pow])) (al _ x)
  have e3 : lw (-γ • b) (lgF φ x) = -γ • lgF φ (lgM (A σ * A (κ * T (ofAdd (-n))) + A (κ * T (ofAdd (-n))) * -A σ - l • A (κ * T (ofAdd (-n)))) x) := by
    have := b2 x
    rw [apply_inv_eq_neg (M := M) hA] at this
    rw [lw_eq_linearCombination, map_smul, ← lw_eq_linearCombination]
    exact congrArg _ this.symm
  rw [e3, l2, map_sub, matrixLogarithm_scalar_aux]
  simp only [P.ad, br, lw_eq_linearCombination, Function.iterate_one, Pi.add_apply, Pi.smul_apply, Finsupp.linearCombination_single, one_smul, e1, e2, ← map_smul (lgF φ), add_sub_cancel_left]
  simp only [map_sub, map_add, map_mul, map_neg, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.mul_apply]
  module
end ProPGrothendieck.SO.A
