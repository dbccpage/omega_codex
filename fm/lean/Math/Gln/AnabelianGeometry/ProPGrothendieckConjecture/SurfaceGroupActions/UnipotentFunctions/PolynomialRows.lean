import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem row_operator_eq_zero_of_character_eigenrow {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] {χ : Γ →* ℤ_[p]ˣ} {ν : Fam p Γ} (h : IsNaturalTensorDerivation χ 0 ν) (c : Continuous χ) (k : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* Matrix ι ι ℚ_[p]) (A : ι → ℚ_[p]), Continuous ρ → (∀ᶠ e in nhds 1, ∀ i, (∑ l, A l * ρ e l i) * ((χ e : ℤ_[p]) : ℚ_[p]) ^ k = A i) → ∀ i, ∑ l, A l • ν ι ρ l i = 0 := by
  induction k with
  | zero =>
    intro ι _ _ ρ A r a i
    simpa [mul_apply, Algebra.smul_def] using congrFun (congrFun (mul_tensorDerivation_eq_zero_of_invariant h r (of fun _ : Unit => A) (a.mono fun e t => Matrix.ext fun _ i => by simpa [mul_apply] using t i)) ()) i
  | succ k ih =>
    intro ι _ _ ρ A r a i
    simpa [kronecker_tensorDerivation_matrixRepTensor h r (continuous_characterMatrixRep c), h.1 (characterMatrixRep χ) fun _ => rfl, Fintype.sum_prod_type] using ih _ (matrixRepTensor ρ (characterMatrixRep χ)) (A ·.1) (continuous_matrixRepTensor r (continuous_characterMatrixRep c)) (a.mono fun e t i => by
        simp [← t i.1, matrixRepTensor, characterMatrixRep, Fintype.sum_prod_type, ← mul_assoc, ← Finset.sum_mul, pow_succ']) (i, ())
theorem exists_polynomial_of_fwdDiff_iter_eq_zero {c : ℕ} {g : ℤ_[p] → ℚ_[p]} (a : Continuous g) (h : ∀ k ≥ c, (fwdDiff 1)^[k] g 0 = 0) : ∃ P : ℚ_[p][X], ∀ z, g z = P.eval (z : ℚ_[p]) := by
  refine ⟨∑ k ∈ Finset.range c, C ((fwdDiff 1)^[k] g 0 / k.factorial) * descPochhammer _ k, fun z =>
    PadicInt.denseRange_natCast.induction_on z (isClosed_eq a ((Polynomial.continuous _).comp continuous_subtype_val)) fun n => ?_⟩
  have e := shift_eq_sum_fwdDiff_iter 1 g n 0
  rw [nsmul_one, zero_add] at e
  rw [e, eval_finsetSum, Finset.sum_subset (s₂ := Finset.range (n + 1 + c)) (by simp), ← Finset.sum_subset (s₁ := Finset.range c) (by simp)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div, PadicInt.coe_natCast]; ring
  · exact fun k _ a => by rw [h k (by simpa using a), smul_zero]
  · exact fun k _ a => by rw [Nat.choose_eq_zero_of_lt (by simpa using a), zero_smul]
theorem polynomialRows_of_AN : LogarithmConvergenceBounds₂ → KX := by
  intro an p _ X ν T u O c f t cu hu nt op o pf
  let N : Subgroup X.Q := ⨅ e, O.comap (X.κ e).toMonoidHom
  have mN : ∀ q, q ∈ N ↔ ∀ e, X.κ e q ∈ O := fun q => by simp [N]
  have oN : IsOpen (N : Set X.Q) := isOpen_iff_mem_nhds.2 fun q m => (isCompact_univ.eventually_forall_of_forall_eventually (P := fun q e => X.κ e q ∈ O) fun e _ =>
    (X.con.2.2.comp continuous_swap).continuousAt (o.mem_nhds ((mN q).1 m e))).mono fun q m => (mN q).2 fun e => m e trivial
  obtain ⟨d, ρ, φ, tf, -, sp, pl⟩ := ((an p X).2 N c oN).2.2
  replace pl := pl fun e q m => (mN _).2 fun e' => by simpa using (mN q).1 m (e' * e)
  obtain ⟨x, rfl⟩ := sp f (unipotent_mono pf (fun q m => by simpa using (mN q).1 m 1) le_rfl)
  obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective t
  have cv : Continuous fun z : ℤ_[p] => u (.ofAdd z) := cu
  obtain ⟨m, hm⟩ := (((cv.tendsto' 0 1 u.map_one).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))).eventually (oN.mem_nhds N.one_mem)).exists
  set r : ℤ_[p] := p ^ m
  have r0 : (r : ℚ_[p]) ≠ 0 := by simp [r, (Fact.out : p.Prime).ne_zero]
  have hP : ∀ i, ∃ P : ℚ_[p][X], ∀ z, φ i (u (.ofAdd (s + r * z))) = P.eval ((s + r * z : ℤ_[p]) : ℚ_[p]) := fun i => by
    have e : ∀ k z, algebraMap _ ℂ_[p] ((fwdDiff 1)^[k] (fun z => φ i (u (.ofAdd (s + r * z)))) z) = IteratedDifference₂ (List.replicate k (u (.ofAdd r))) (cb φ (Pi.single i 1)) (u (.ofAdd (s + r * z))) := fun k => by
      induction k with
      | zero => simp [IteratedDifference₂, cb, Pi.single_apply, Algebra.smul_def]
      | succ k a => exact fun z => by rw [Function.iterate_succ_apply', fwdDiff, map_sub, a, a, show s + r * (z + 1) = r + (s + r * z) by ring, ofAdd_add r, map_mul]; rfl
    obtain ⟨P, h⟩ := exists_polynomial_of_fwdDiff_iter_eq_zero (c := c) ((tf.2 i).1.comp (cv.comp (f := fun z => s + r * z) (by fun_prop))) fun k a => (map_eq_zero (algebraMap _ ℂ_[p])).1 ((e k 0).trans
      (congrFun ((unipotent_mono (pl _) le_rfl a).2 _ (by simp) fun x m => List.eq_of_mem_replicate m ▸ hm) _))
    exact ⟨P.comp (C (r : ℚ_[p])⁻¹ * (.X - C (s : ℚ_[p]))), fun z => (h z).trans (by simp [r0])⟩
  choose P hP using hP
  have key := fun k => row_operator_eq_zero_of_character_eigenrow nt X.con.2.1 k _ ρ (fun i => (P i).coeff k) tf.1 (by
    have : ∀ᶠ e in nhds (1 : X.E), ‖(X.χ e : ℤ_[p]) - 1‖ < (p : ℝ) ^ (-m : ℤ) := ContinuousAt.eventually_lt (((Units.continuous_val.comp X.con.2.1).sub continuous_const).norm.continuousAt)
      continuousAt_const (by simp [(Fact.out : p.Prime).pos])
    refine this.mono fun e a i => ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 a.le)
    have := eq_of_infinite_eval_eq ((∑ l, P l * C (ρ e l i)).comp (C ((X.χ e : ℤ_[p]) : ℚ_[p]) * .X)) (P i) (Set.infinite_of_injective_forall_mem
      (f := fun z : ℤ_[p] => ((s + r * z : ℤ_[p]) : ℚ_[p])) (fun y z h => Subtype.ext (by simpa [r0] using h)) fun z => by
        have := (tf.2 i).2 e (X.κ e (u (.ofAdd (s + r * z))))
        rw [map_inv, MulAut.inv_apply_self, hP, hu] at this
        rw [Set.mem_ofPred_eq, this, eval_comp, eval_mul, eval_C, eval_X, ← PadicInt.coe_mul, show X.χ e * (s + r * z) = s + r * (b * s + X.χ e * z) by linear_combination hb * s]
        simp only [hP, eval_finsetSum, eval_mul, eval_C, mul_comm])
    simp [← this, Finset.sum_mul, mul_right_comm])
  have e : ∀ i, φ i (u (.ofAdd s)) = ∑ k ∈ Finset.range (Finset.univ.sup (fun l => (P l).natDegree) + 1), (P i).coeff k * (s : ℚ_[p]) ^ k := fun i => by
    rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ i)))]
    simpa using hP i 0
  rw [op _ ρ φ tf]
  simp only [cb, e, Finset.sum_smul, mulVec, dotProduct, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun l _ => ?_)
  simp only [mul_comm (coeff _ _), mul_smul, ← smul_mul_assoc, ← Finset.sum_mul, ← Finset.smul_sum, key, smul_zero, zero_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
