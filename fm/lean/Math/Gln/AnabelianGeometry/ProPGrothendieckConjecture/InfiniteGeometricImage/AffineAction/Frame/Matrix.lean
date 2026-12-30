import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.UnitLogarithm

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} {k s : MulAut Y.Q} {m : Y.Q → ℂ_[p]}
scoped instance fr_fd : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx I ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix I I ℚ_[p]))
def frP (l : I → Y.Q → ℤ_[p]) (x : I → Y.Q) (k : MulAut Y.Q) : SenTheoryCharts.Mx I ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix (mx l x k)
def frA (l : I → Y.Q → ℤ_[p]) (x : I → Y.Q) (C : SenTheoryCharts.Mx I ℚ_[p]) (m : Y.Q → ℂ_[p]) : Y.Q → ℂ_[p] := fun y => ∑ j, zC p (l j y) * ∑ i, algebraMap ℚ_[p] ℂ_[p] (C i j) * m (x i)
theorem padic_matrix_sub_apply (C D : SenTheoryCharts.Mx I ℚ_[p]) (i j) : (C - D) i j = C i j - D i j := rfl
theorem matrix_mul_apply (C D : SenTheoryCharts.Mx I ℚ_[p]) (i j) : (C * D) i j = ∑ k, C i k * D k j := rfl
theorem padic_matrix_smul_apply (r : ℚ_[p]) (C : SenTheoryCharts.Mx I ℚ_[p]) (i j) : (r • C) i j = r * C i j := rfl
theorem padic_matrix_one_apply (i j : I) : (1 : SenTheoryCharts.Mx I ℚ_[p]) i j = if i = j then 1 else 0 := Matrix.one_apply
theorem fr_ap (k : MulAut Y.Q) (i j) : algebraMap ℚ_[p] ℂ_[p] (frP l x k i j) = zC p (l i (k (x j))) := rfl
theorem frame_action_sub (C D : SenTheoryCharts.Mx I ℚ_[p]) (m) : frA l x (C - D) m = frA l x C m - frA l x D m := funext fun y => by
  simp only [frA, padic_matrix_sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, mul_sub, Pi.sub_apply]
theorem frame_action_smul (r : ℚ_[p]) (C : SenTheoryCharts.Mx I ℚ_[p]) (m) : frA l x (r • C) m = algebraMap ℚ_[p] ℂ_[p] r • frA l x C m := funext fun y => by
  simp only [frA, padic_matrix_smul_apply, map_mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
section
variable (b : IsDualBasisOfForms U l x)
include b
theorem fr_one : frP l x 1 = 1 := (congrArg _ b.one).trans (map_one _)
theorem fr_mul (c : Continuous k) (e : IsOpenInvariant k U) (s) : frP l x (k * s) = frP l x k * frP l x s := (congrArg _ (b.mul c e s)).trans (map_mul _ _ _)
theorem fr_pow (c : Continuous k) (e : IsOpenInvariant k U) (n : ℕ) : frP l x (k ^ n) = frP l x k ^ n := (congrArg _ (b.pow c e n)).trans (map_pow _ _ _)
theorem tendsto_frame_matrix_of_tendsto_pointwise {T : Type} {F : Filter T} {f : T → MulAut Y.Q} (h : ∀ y, Tendsto (fun t => f t y) F (𝓝 (k y))) : Tendsto (fun t => frP l x (f t)) F (𝓝 (frP l x k)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (continuous_subtype_val.tendsto _).comp (((b.1 i).1.1.tendsto _).comp (h (x j)))
theorem fr_in {d} (h : d ∈ U) : frP l x (conj d) = 1 := by
  rw [← fr_one b]
  exact Matrix.ext fun i j => congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) (congrFun (form_comp_conj (b.1 i).1 h) (x j))
theorem fr_ex (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (e : IsOpenInvariant k U) : ∃ A, laL p (frP l x k) A :=
  exists_log_of_tendsto_pow_one (by rw [← fr_one b]; exact (tendsto_frame_matrix_of_tendsto_pointwise b (k := 1) (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf sm)).congr fun n => fr_pow b sm.1 e _)
theorem frame_action_apply_basis (C m j) : frA l x C m (x j) = ∑ i, algebraMap ℚ_[p] ℂ_[p] (C i j) * m (x i) := by
  rw [frA, Finset.sum_eq_single j (fun i _ n => by rw [(b.1 i).2.2, if_neg n, map_zero, zero_mul]) (by simp), (b.1 j).2.2, if_pos rfl, map_one, one_mul]
theorem hom_frame_action (C m) : IsZeroExtendedHom U (frA l x C m) := by
  rw [show frA l x C m = ∑ j, (∑ i, algebraMap ℚ_[p] ℂ_[p] (C i j) * m (x i)) • (zC p ∘ l j) from funext fun y => by simp [frA, mul_comm]]
  exact (sum_mem fun j _ => (formSubmodule U).smul_mem _ (isForm_padicComplex_comp (b.1 j).1) : _ ∈ formSubmodule U)
theorem hom_ext_of_eq_on_frame (h : IsZeroExtendedHom U m) {m'} (h' : IsZeroExtendedHom U m') (e : ∀ j, m (x j) = m' (x j)) : m = m' := funext fun y => by rw [b.2 m h, b.2 m' h']; simp only [e]
theorem frame_action_frame_action (C D m) : frA l x C (frA l x D m) = frA l x (D * C) m := funext fun y => Finset.sum_congr rfl fun j _ => congrArg _ (by
  simp only [frame_action_apply_basis b, matrix_mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem comp_eq_frame_action_frame_matrix (h : IsZeroExtendedHom U m) (c : Continuous k) (e : IsOpenInvariant k U) : m ∘ k = frA l x (frP l x k) m := hom_ext_of_eq_on_frame b (isForm_comp_of_isOpenInvariant h c e) (hom_frame_action b _ _) fun j => by
  rw [frame_action_apply_basis b]; simp only [fr_ap]; exact b.2 m h _
theorem frame_action_one₂ (h : IsZeroExtendedHom U m) : frA l x 1 m = m := hom_ext_of_eq_on_frame b (hom_frame_action b _ _) h fun j => by
  rw [frame_action_apply_basis b]; simp [padic_matrix_one_apply, apply_ite, ite_mul]
theorem tendsto_difference_quotient_frame_action (c : Continuous k) (e : IsOpenInvariant k U) {A} (a : laL p (frP l x k) A) (h : IsZeroExtendedHom U m) (y) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (m ((k ^ p ^ n) y) - m y)) atTop (𝓝 (frA l x A m y)) := by
  have ct : Continuous fun B : SenTheoryCharts.Mx I ℚ_[p] => frA l x B m y := continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_algebraMap _ _).comp (continuous_apply_apply i j)).mul continuous_const)
  refine ((ct.tendsto _).comp a).congr fun n => ?_
  rw [Function.comp_apply, frame_action_smul, frame_action_sub, ← fr_pow b c e, ← comp_eq_frame_action_frame_matrix b h (continuous_coe_pow c _) (e.pow _), frame_action_one₂ b h]
  simp
theorem lg_eq_frA (c : Continuous k) (e : IsOpenInvariant k U) {A} (a : laL p (frP l x k) A) (h : IsZeroExtendedHom U m) : lg k m = frA l x A m := funext fun y => (tendsto_difference_quotient_frame_action b c e a h y).limUnder_eq
theorem pb_sub_one_pow_eq_frA (c : Continuous k) (e : IsOpenInvariant k U) (n : ℕ) : ∀ {m}, IsZeroExtendedHom U m → ((pb k - 1) ^ n) m = frA l x ((frP l x k - 1) ^ n) m := by
  induction n with
  | zero => exact fun h => (frame_action_one₂ b h).symm
  | succ n i =>
    intro m h
    rw [pow_succ, End.mul_apply, show (pb k - 1) m = frA l x (frP l x k - 1) m by rw [frame_action_sub, ← comp_eq_frame_action_frame_matrix b h c e, frame_action_one₂ b h]; rfl, i (hom_frame_action b _ _), frame_action_frame_action b, ← pow_succ']
end
omit [Fintype I] [DecidableEq I] in
theorem exists_log_of_one_parameter_group {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] {X : ℤ_[p] → M} (c : Continuous X) (h0 : X 0 = 1) (hm : ∀ a b, X (a + b) = X a * X b) : ∃ A, laL p (X 1) A := by
  have pw : ∀ n : ℕ, X 1 ^ n = X n := fun n => by
    induction n with
    | zero => simp [h0]
    | succ n i => rw [pow_succ, i, ← hm]; congr 1; push_cast; ring
  refine exists_log_of_tendsto_pow_one ?_
  have : Tendsto (fun k : ℕ => ((p ^ k : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; linarith [(inv_prime_pos_and_le_half (p := p)).2.1] : ‖(p : ℤ_[p])‖ < 1)
  have t := (c.tendsto _).comp this
  rw [h0] at t
  exact t.congr fun k => by rw [pw]; rfl
open Multiplicative
variable {O : Subgroup Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u)
include tp
omit [Fintype I] [DecidableEq I] in
theorem continuous_line_element (z) : Continuous (τ z) := tp.1.comp (.prodMk_right z)
omit [Fintype I] [DecidableEq I] in
theorem fr_e0 : ∃ c, s * τ (ofAdd 1) * s⁻¹ = conj c * τ (ofAdd q.1) := tp.2.2.2.1.imp fun c e => by rw [e, inv_mul_cancel_right]
theorem fr_rel (hs : Continuous s) (cr : IsOpenCharacteristicSubgroup O) (b : IsDualBasisOfForms O l x) {A} (a : laL p (frP l x (τ (ofAdd 1))) A) : (∀ z : ℤ_[p], laL p (frP l x (τ (ofAdd z))) ((z : ℚ_[p]) • A)) ∧ frP l x s * A = ((q : ℤ_[p]) : ℚ_[p]) • (A * frP l x s) := by
  have ke : ∀ {k : MulAut Y.Q}, Continuous k → IsOpenInvariant k O := Ke_of_Cr cr
  have cτ := continuous_line_element tp
  have lz := isLogarithm_oneParameter_smul (X := fun z => frP l x (τ (ofAdd z))) (continuous_pi fun i => continuous_pi fun j => continuous_subtype_val.comp ((b.1 i).1.1.comp (tp.1.comp (continuous_ofAdd.prodMk continuous_const))))
    (by simp [fr_one b]) (fun y z => by rw [ofAdd_add, map_mul, fr_mul b (cτ _) (ke (cτ _))]) a
  refine ⟨lz, ?_⟩
  obtain ⟨c, e0⟩ := fr_e0 tp
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨n₁, n0, h1, -⟩ := exists_pow_trivial_on_level (p := p) (ke (cτ (ofAdd q.1)))
  obtain ⟨-, d, d1, -⟩ := exists_conj_mul_pow_eq_conj_mul_pow (O := ⊤) (k := τ (ofAdd q.1)) (fun _ => trivial) c n₁
  obtain ⟨-, d', d2, d3⟩ := exists_conj_mul_pow_eq_conj_mul_pow (O := O) (k := τ (ofAdd q.1) ^ n₁) (fun y => (Subgroup.Normal.mem_comm_iff ‹_›).1 (h1 y)) d O.index
  have dO : d' ∈ O := (QuotientGroup.eq_one_iff _).1 (d3.trans pow_card_eq_one')
  have nn : ((n₁ * O.index : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n0 O.index_ne_zero_of_finite)
  have e1 : s * (τ (ofAdd 1) ^ (n₁ * O.index) * s⁻¹) = conj d' * τ (ofAdd q.1) ^ (n₁ * O.index) := by rw [← mul_assoc, ← conj_pow, e0, pow_mul, d1, d2, ← pow_mul]
  have E := congrArg (frP l x) e1
  rw [fr_mul b hs (ke hs), fr_mul b (continuous_coe_pow (cτ _) _) (ke (continuous_coe_pow (cτ _) _)), fr_pow b (cτ _) (ke (cτ _)), fr_mul b (hasMultiplier_conj_one d').1 (ke (hasMultiplier_conj_one d').1), fr_in b dO, one_mul, fr_pow b (cτ _) (ke (cτ _)), ← mul_assoc] at E
  have i1 : frP l x s⁻¹ * frP l x s = 1 := by rw [← fr_mul b (continuous_inv_mulAut_of_t2 hs) (ke (continuous_inv_mulAut_of_t2 hs)), inv_mul_cancel, fr_one b]
  have i2 : frP l x s * frP l x s⁻¹ = 1 := by rw [← fr_mul b hs (ke hs), mul_inv_cancel, fr_one b]
  have := tendsto_nhds_unique (E ▸ isLogarithm_conj (isLog_pow a (n₁ * O.index)) i1 i2) (isLog_pow (lz q) _)
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p], mul_smul_comm, smul_mul_assoc] at this
  have := smul_right_injective _ nn this
  rw [← smul_mul_assoc, ← this, mul_assoc, i1, mul_one]
end ProPGrothendieck.SO.A
