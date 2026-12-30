import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.CharacterDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.TwistedDifference
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
theorem map_smul_eq_zero_of_nilpotent {p : ℕ} [Fact p.Prime] {Z I K : Type} [AddCommGroup Z] [Module ℂ_[p]⟦X⟧ Z] [Module.Finite ℂ_[p]⟦X⟧ Z] [Fintype K] (r : Z →ₗ[ℂ_[p]⟦X⟧] I → ℂ_[p]⟦X⟧) (N : Z →+ Z) (hN : ∀ (f : ℂ_[p]⟦X⟧) c, N (f • c) = eulerOperator f • c + f • N c)
    (kN : ∀ c, r c = 0 → r (N c) = 0) (D : ℕ → End ℂ_[p]⟦X⟧ Z) (hD : ∀ j c, D (j + 1) c = N (D j c) - D j (N c) + D j c) {m} (z : ∀ c, r (D m c) = 0) (n : K → End ℂ_[p]⟦X⟧ Z) (w : K → ℕ → ℂ_[p]⟦X⟧) (M : ℕ) (s : ℂ_[p]⟦X⟧)
    (kn : ∀ a c, r c = 0 → r (n a c) = 0) (nn : ∀ a c, r ((n a ^ M) c) = 0) (e : ∀ c, r (D 0 c) = r (s • c + ∑ a, ∑ i ∈ Finset.range M, w a i • (n a ^ (i + 1)) c)) (c) : r (s • c) = 0 := by
  let S := LinearMap.ker r
  have : IsTorsionFree ℂ_[p]⟦X⟧ (Z ⧸ S) := Function.Injective.moduleIsTorsionFree _ (Subtype.val_injective.comp r.quotKerEquivRange.injective) fun _ _ => by simp
  let n' := fun a => S.mapQ S (n a) (kn a)
  have q (a) (i : ℕ) (c) : (n' a ^ i) (S.mkQ c) = S.mkQ ((n a ^ i) c) := by
    induction i with
    | zero => rfl
    | succ i I => rw [pow_succ', pow_succ', End.mul_apply, I]; rfl
  have m0 {c} : S.mkQ c = 0 ↔ r c = 0 := Submodule.Quotient.mk_eq_zero _
  have T (j) : ∃ T : End ℂ_[p]⟦X⟧ (Z ⧸ S), (∀ c, T (S.mkQ c) = S.mkQ (D j c)) ∧ LinearMap.trace _ _ T = (fun g => eulerOperator g + g)^[j] (s * (finrank ℂ_[p]⟦X⟧ (Z ⧸ S) : ℂ_[p]⟦X⟧)) := by
    induction j with
    | zero =>
      refine ⟨s • 1 + ∑ a, ∑ i ∈ Finset.range M, w a i • n' a ^ (i + 1), fun c => ?_, ?_⟩
      · rw [sub_eq_zero.1 ((map_sub S.mkQ ..).symm.trans (m0.2 ((map_sub ..).trans (sub_eq_zero.2 (e c)))))]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, End.one_apply, q, map_add, map_smul, map_sum]
      · have this (a) (i : ℕ) : LinearMap.trace _ _ (n' a ^ (i + 1)) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent (IsNilpotent.pow_succ i ⟨M, LinearMap.ext (S.mkQ_surjective.forall.2 fun c => (q ..).trans (m0.2 (nn a c)))⟩)).eq_zero
        simp [this]
    | succ j I =>
      obtain ⟨T, t1, t2⟩ := I
      have k (c) (o : r c = 0) : r (D j c) = 0 := m0.1 (by rw [← t1, m0.2 o, map_zero])
      let N' : Z ⧸ S →+ Z ⧸ S := QuotientAddGroup.map _ _ N kN
      have b (c) : N' (S.mkQ c) = S.mkQ (N c) := rfl
      refine ⟨S.mapQ S (D (j + 1)) fun c o => show r (D _ c) = 0 by rw [hD, map_add, map_sub, kN _ (k c o), k _ (kN c o), k c o]; simp, fun _ => rfl, ?_⟩
      rw [Function.iterate_succ_apply', ← t2, ← sub_eq_iff_eq_add, ← map_sub]
      refine trace_bracket_connection eulerOperator N' (fun f => S.mkQ_surjective.forall.2 fun c => by rw [← map_smul, b, b, hN, map_add, map_smul, map_smul]) _ _ (S.mkQ_surjective.forall.2 fun c => ?_)
      rw [LinearMap.sub_apply, b, t1, t1, b, sub_eq_iff_eq_add, ← map_sub, ← map_add, ← hD]; rfl
  obtain ⟨T, t1, t2⟩ := T m
  rw [show T = 0 from LinearMap.ext (S.mkQ_surjective.forall.2 fun c => (t1 c).trans (m0.2 (z c))), map_zero] at t2
  have : CharZero ℂ_[p]⟦X⟧ := charZero_of_injective_algebraMap (algebraMap ℂ_[p] _).injective
  rcases mul_eq_zero.1 (eq_zero_of_iterate_derivation_add_id m t2.symm) with o | o
  · rw [o, zero_smul, map_zero]
  · have := (Module.finrank_zero_iff (R := ℂ_[p]⟦X⟧) (M := Z ⧸ S)).1 (Nat.cast_eq_zero.1 o)
    exact m0.1 (Subsingleton.elim ..)
theorem genericSpecialisation_holds : GSg := by
  intro p _ Q _ _ _ _ _ _ U h z χ ψ x ev p2 pp u cr ce q ch hx _ _ G θ d m H lG ku su tx dx z0 K _ n w M σ kn nn e c y o
  replace q : ∀ t, ev.toMonoidHom.comp χ t = _ := q
  generalize ev.toMonoidHom.comp χ = Ψ at *
  have := (le_fr pp u Ψ).2
  have c0 := le_c0 q
  have gθ := fun k o => lG k (su k (Finset.mem_union_left _ o))
  obtain ⟨E, hE⟩ := le_op u.1 cr ch (fun k o => lG k (su k (Finset.mem_union_right _ o))) hx q dx
  have dΨ (t) : eulerOperator (Ψ t) = x t • (X * Ψ t) := PowerSeries.ext fun i => by
    rw [coeff_eulerOperator, map_smul]
    cases i with
    | zero => simp
    | succ i => have := i.cast_add_one_ne_zero (R := ℂ_[p]); rw [coeff_succ_X_mul, q, coeff_smul_rescale_exp, coeff_smul_rescale_exp, Nat.factorial_succ, smul_eq_mul]; push_cast; field_simp; ring
  let N : ContinuousTwistedCocycles Ψ →+ ContinuousTwistedCocycles Ψ := .mk' (fun c => ⟨fun t => leL θ c.1 t + eulerOperator (c.1 t), mem_Zc_iff_continuous_cocycle.2 ⟨((le_out u.1 cr ch gθ c0 c.2).1.comp continuous_subtype_val).add (continuous_iff_continuousAt.2 fun t => powerSeries_tendsto_of_tendsto_coeff fun i => by
      simp only [coeff_eulerOperator]; exact (((le_cc i).comp (mem_Zc_iff_continuous_cocycle.1 c.2).1).tendsto t).const_mul _), fun s t => by
      simp only [Subgroup.coe_mul, le_lb u.1 cr ch gθ hx q c.2, (mem_Zc_iff_continuous_cocycle.1 c.2).2, map_add, eulerOperator_mul, dΨ, tx, Pi.neg_apply, smul_eq_C_mul, map_neg]; ring⟩⟩) fun a b => Subtype.ext (funext fun t => by
    have := leafAction_smul_add u.1 cr ch gθ c0 a.2 b.2 1 t
    rw [one_smul] at this
    simp only [Submodule.coe_add, Pi.add_apply, this, map_add]; ring)
  have Ne (c : ContinuousTwistedCocycles Ψ) (t) : (N c).1 t = leL θ c.1 t + eulerOperator (c.1 t) := rfl
  have hN (f) (c : ContinuousTwistedCocycles Ψ) : N (f • c) = eulerOperator f • c + f • N c := Subtype.ext (funext fun t => by
    have a := leafAction_smul_add u.1 cr ch gθ c0 c.2 (zero_mem _) f t
    have b : leL θ (0 : U → _) t = 0 := by simpa using (Ne 0 t).symm
    rw [add_zero, b] at a
    simp only [Ne, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, a, smul_eq_mul, eulerOperator_mul]; ring)
  have lN (c : ContinuousTwistedCocycles Ψ) (i) : lw θ (lec c.1 i) = -(i : ℂ_[p]) • lec c.1 i + lec (N c).1 i := by
    rw [← (le_out u.1 cr ch gθ c0 c.2).2]
    ext t
    by_cases k : t ∈ U
    · lift t to U using k
      simp [lec, lex_in, Ne, coeff_eulerOperator]
    · simp [lec, lex_out _ k]
  let D : ℕ → End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ) := Nat.rec E fun _ T => ⟨⟨fun c => N (T c) - T (N c) + T c, fun a b => by simp only [map_add]; abel⟩, fun f c => by simp only [map_smul, hN, map_add, RingHom.id_apply, smul_add, smul_sub]; abel⟩
  have hD (j c) : D (j + 1) c = N (D j c) - D j (N c) + D j c := rfl
  have D0 : D 0 = E := rfl
  clear_value D N
  have aD (j) : ∀ c i, lec (D j c).1 i = ad θ d 0 1 j (lec c.1 i) := by
    induction j with
    | zero => exact D0 ▸ hE
    | succ j I =>
      intro c i
      rw [ad, Function.iterate_succ_apply', ← ad]
      simp only [br, Pi.add_apply, Pi.smul_apply, sub_zero, one_smul]
      rw [lN c, (((lo_lw_and_lo_ad H u.1 su j).2 _ (cocycle_coeff_polynomial u.1 cr ch c0 c.2 i)).2.2 _ _ (cocycle_coeff_polynomial u.1 cr ch c0 (N c).2 i)).2, ← I, ← I, lN, hD]
      ext t
      by_cases k : t ∈ U
      · lift t to U using k
        simp [lec, lex_in]
      · simp [lec, lex_out _ k]
  have cD (j c) (t : U) (i) : coeff i ((D j c).1 t) = ad θ d 0 1 j (lec c.1 i) t := by rw [← aD, lec, lex_in]
  have := map_smul_eq_zero_of_nilpotent (LinearMap.funLeft _ _ (Subtype.val : commutator U → U) ∘ₗ (ContinuousTwistedCocycles Ψ).subtype) N hN (fun c k => funext fun t => ?_) D hD (m := m + 1) (fun c => funext fun t => PowerSeries.ext fun i => (cD ..).trans (z0 _ c.2 i _ t.2)) n
    (fun a i => C (w a i)) M (σ • X) (fun a c k => funext fun t => kn a c (fun y o => congrFun k ⟨y, o⟩) _ t.2) (fun a c => funext fun t => nn a c _ t.2) (fun c => funext fun t => ?_) c
  · simpa using congrFun this ⟨y, o⟩
  · have k' : ∀ y ∈ commutator U, c.1 y = 0 := fun y o => congrFun k ⟨y, o⟩
    refine (Ne ..).trans ?_
    rw [k' _ t.2, map_zero, add_zero, le_sum]
    refine Finset.sum_eq_zero fun g s => smul_eq_zero_of_right _ (PowerSeries.ext fun i => ?_)
    have (j : ℕ) : lec c.1 i ((g ^ j) t.1) = 0 := by
      let κ : U →* U := ((g ^ j).toMonoidHom.comp U.subtype).codRestrict U fun y => (ku _ (pow_mem (su g (Finset.mem_union_left _ s)) j) y).2 y.2
      exact (lex_in _ (κ t)).trans (by rw [k' _ (((Subgroup.map_commutator ⊤ ⊤ κ).le.trans (Subgroup.commutator_mono le_top le_top)) ⟨_, t.2, rfl⟩), map_zero])
    simp [lg, this, show lec c.1 i t.1 = 0 from this 0, tendsto_const_nhds.limUnder_eq]
  · refine (show _ = leL d c.1 t.1 from PowerSeries.ext fun i => (cD 0 c t i).trans (coeff_mk i fun i => lw d (lec c.1 i) t.1).symm).trans ((e c _ t.2).trans ?_)
    simp [smul_eq_C_mul, mul_assoc]
end ProPGrothendieck.SO.F
