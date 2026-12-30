import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
open Matrix MvPowerSeries
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor hasTaylor_apply BoundedBy evalAt IsTangent left right)
open ProP.Comparison.Model (along along_apply line map_along)

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω : Mat g ℂ} {f u : (Fin (g + g) → ℂ) → ℂ}

theorem comp_neg_mem {B} (hf : f ∈ thetaFunctions Ω B) : (fun x => f (-x)) ∈ thetaFunctions Ω B := by
  simpa [Matrix.map_neg, neg_mulVec] using pullback_mem (Ω' := Ω) (φ := -1) hf ⟨-1, by simp [Matrix.map_neg]⟩

theorem prod_translates_mem (f : Fin k → (Fin (g + g) → ℂ) → ℂ) (a : Fin k → Fin (g + g) → ℂ)
    (hf : ∀ i, f i ∈ ofDegree Ω 1) (ha : ∑ i, a i = 0) : (fun x => ∏ i, f i (x + a i)) ∈ ofDegree Ω k := by
  have e (B : Mat (g + g) ℤ) (v x) : cocycle (k • B) v x = ∏ i, cocycle (1 • B) v (x + a i) := by
    have h : (k • B).map (Int.cast : ℤ → ℂ) = k • B.map Int.cast := map_nsmul (Int.castRingHom ℂ).mapMatrix k B
    simp only [cocycle, one_smul, ← Complex.exp_sum, ← Finset.mul_sum, ← dotProduct_sum, ← mulVec_sum,
      Finset.sum_add_distrib, ha, add_zero, Fin.sum_const, h, smul_mulVec, mulVec_smul]
  refine ⟨fun x => Finset.analyticAt_fun_prod _ fun i _ => ((hf i).1 _).comp (analyticAt_id.add analyticAt_const),
    fun v hv x => ?_, fun n x => ?_⟩ <;> rw [e, ← Finset.prod_mul_distrib] <;>
    refine Finset.prod_congr rfl fun i _ => ?_ <;> rw [add_right_comm x]
  exacts [(hf i).2.1 v hv _, (hf i).2.2 n _]

variable (ι Ω) in
structure IsIntegralPair (k : ℕ) (F : (Fin (g + g) → ℂ) → (Fin (g + g) → ℂ) → ℂ) : Prop where
  left_mem : ∀ y, (F · y) ∈ ofDegree Ω k
  right_mem : ∀ x, F x ∈ ofDegree Ω k
  integral : ∀ x, SupLE ι 1 (F (toComplex x))

theorem isIntegralPair_add_sub (hf : f ∈ ofDegree Ω 1) (hu : u ∈ ofDegree Ω 1) (bf : SupLE ι 1 f)
    (bu : SupLE ι 1 u) : IsIntegralPair ι Ω 2 fun x y => f (x + y) * u (x - y) where
  left_mem y := by
    simpa [sub_eq_add_neg] using prod_translates_mem ![f, u] ![y, -y] (Fin.forall_fin_two.2 ⟨hf, hu⟩) (by simp)
  right_mem x := by
    simpa [sub_eq_add_neg, add_comm] using prod_translates_mem ![f, fun y => u (-y)] ![x, -x]
      (Fin.forall_fin_two.2 ⟨hf, comp_neg_mem hu⟩) (by simp)
  integral x y := by simpa using norm_mul_le_of_le (bf (x + y)) (bu (x - y))

variable (M : Model ι Ω)

def frameMap : (Fin g → ℂ) →L[ℂ] Fin (g + g) → ℂ := LinearMap.toContinuousLinearMap <| M.per⁻¹.mulVecLin ∘ₗ
  { toFun z := Fin.append z 0
    map_add' _ _ := funext <| Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat])
    map_smul' _ _ := funext <| Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat]) }

theorem hasTaylor_frameMap (hf : f ∈ ofDegree Ω k) : HasTaylor (fun z => f (frameMap M z)) (frameGerm M.per f) :=
  hasTaylor_frameGerm M.per (hf.1 0)

abbrev HasPairGerm (F : (Fin (g + g) → ℂ) → (Fin (g + g) → ℂ) → ℂ) (P : MvPowerSeries (Fin g ⊕ Fin g) ℂ) : Prop :=
  HasTaylor (fun z => F (frameMap M (z ∘ .inl)) (frameMap M (z ∘ .inr))) P

theorem hasPairGerm_along {P} (h : HasTaylor (fun z => f (frameMap M z)) P) (a b : ℤ) :
    HasPairGerm M (fun x y => f ((a : ℂ) • x + (b : ℂ) • y)) (along a b P) := by
  simp only [HasPairGerm, ← map_smul, ← map_add, along_apply]
  exact h.comp (φ := fun z : Fin g ⊕ Fin g → ℂ => (a : ℂ) • z ∘ .inl + (b : ℂ) • z ∘ .inr) (Ψ := line ℂ a b)
    (fun i => ((hasTaylor_apply _).const_mul _).add ((hasTaylor_apply _).const_mul _)) (by simp)

theorem quotient_pow_eq (f k) : M.quotient f (M.form none ^ k) =
    M.isNormalised.isTangent.expand (map (ι : ℂ →+* ℂ_[2]) (frameGerm M.per f) * M.system.inv ^ k) := by
  rw [quotient, map_mul]
  refine congrArg _ ((MvPowerSeries.inv_eq_iff_mul_eq_one (by simp [constantCoeff_series, form_origin])).2 ?_)
  rw [M.series_pow ((M.form_mem _).1 0), series, ← system_form, map_pow, ← mul_pow, ← map_mul, mul_comm,
    M.isNormalised.form_mul_inv, map_one, one_pow]

def pairQuotient (k : ℕ) (P : MvPowerSeries (Fin g ⊕ Fin g) ℂ) : MvPowerSeries (Fin g ⊕ Fin g) ℂ_[2] :=
  M.isNormalised.isTangent.expandPair
    (map (ι : ℂ →+* ℂ_[2]) P * (along 1 0 M.system.inv * along 0 1 M.system.inv) ^ k)

variable {M}

theorem norm_pair_lt (S : HasSeries M) {x y} (hx : ReducesToZero ι Ω x) (hy : ReducesToZero ι Ω y) :
    ‖Sum.elim (M.point x) (M.point y)‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 <|
    Sum.rec ((pi_norm_lt_iff one_pos).1 (S.norm x hx).1) ((pi_norm_lt_iff one_pos).1 (S.norm y hy).1)

open ProP.Comparison in
theorem left_mul_right {P Q : MvPowerSeries (Fin g) ℂ_[2]} (hP : BoundedBy 1 P) (hQ : BoundedBy 1 Q) :
    BoundedBy 1 (left P * right Q) ∧ ∀ a b : Fin g → ℂ_[2], ‖Sum.elim a b‖ < 1 →
      evalAt (Sum.elim a b) (left P * right Q) = evalAt a P * evalAt b Q := by
  have bX (i : Fin g ⊕ Fin g) : BoundedBy (K := ℂ_[2]) 1 (X i) :=
    Comparison.Model.hasCoeffsIn_X (R := Comparison.Model.unitBall ℂ_[2]) i
  have l : BoundedBy 1 (left P) := hP.subst (by simp) fun _ => bX _
  have r : BoundedBy 1 (right Q) := hQ.subst (by simp) fun _ => bX _
  refine ⟨by simpa using l.mul r, fun a b h => ?_⟩
  rw [evalAt_mul l.isConvergent r.isConvergent h, left, right, evalAt_subst hP.isConvergent (by simp) (fun _ => bX _) h,
    evalAt_subst hQ.isConvergent (by simp) (fun _ => bX _) h]
  simp only [evalAt_X, Sum.elim_inl, Sum.elim_inr]

theorem IsIntegralPair.series (H : HasCoordinates ι Ω) (S : HasSeries M) {F P} (hF : IsIntegralPair ι Ω k F)
    (hP : HasPairGerm M F P) : BoundedBy 1 (pairQuotient M k P) ∧
      ∀ x y, ReducesToZero ι Ω x → ReducesToZero ι Ω y →
        evalAt (Sum.elim (M.point x) (M.point y)) (pairQuotient M k P) =
          ι (F (toComplex x) (toComplex y) / (M.form none (toComplex x) * M.form none (toComplex y)) ^ k) := by
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation k 3 (by decide)
  have split (x y) : F x y = ∑ i, e i x * F (labelPoint a (t i)) y := by
    simpa [mul_comm] using (congrFun (sum _ (hF.left_mem y)) x).symm
  have eq : pairQuotient M k P = ∑ i, left (M.quotient (e i) (M.form none ^ k)) *
      right (M.quotient (F (labelPoint a (t i))) (M.form none ^ k)) := by
    rw [hP.unique (.sum .univ fun i => (hasPairGerm_along M (hasTaylor_frameMap M (he i).1) 1 0).mul
      (hasPairGerm_along M (hasTaylor_frameMap M (hF.right_mem (labelPoint a (t i)))) 0 1))
      (.of_forall fun z => by simpa using split _ _), pairQuotient, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [quotient_pow_eq, quotient_pow_eq, ← IsTangent.expandPair_left, ← IsTangent.expandPair_right]
    simp only [map_mul, map_pow, map_along]
    rw [mul_pow, mul_mul_mul_comm]
  have term (i) := left_mul_right (S.boundedBy k 1 _ (he i).1 (he i).2)
    (S.boundedBy k 1 _ (hF.right_mem (labelPoint a (t i))) (hF.integral _))
  rw [eq]
  refine ⟨Comparison.Series.isBound_boundedBy.sum zero_le_one fun i _ => (term i).1, fun x y hx hy => ?_⟩
  have small := norm_pair_lt S hx hy
  rw [Comparison.evalAt_sum _ (fun i => (term i).1.isConvergent) small, split, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(term i).2 _ _ small, S.evalAt_eq x hx k _ (he i).1, S.evalAt_eq y hy k _ (hF.right_mem _), ← map_mul,
    div_mul_div_comm, mul_pow]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
