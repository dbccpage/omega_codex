import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.CuspIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ProjectorRank
namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem projector_cusp_column {g m : ℕ} (P : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (hc0 : ∀ c k, ∑ j, (1 - P) k j * (if j = cu g c then (1 : ℂ_[p]) else 0) = 0) :
    ∀ k c, P k (cu g c) = if k = cu g c then 1 else 0 := by
  intro k c
  have := hc0 c k
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.sub_apply, Matrix.one_apply] at this
  exact (sub_eq_zero.1 this).symm

theorem derivative_cusp_column {g m : ℕ} (P P' : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (D : Fin (g * 2 + m) → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (hPcol : ∀ k c, P k (cu g c) = if k = cu g c then 1 else 0)
    (hc1 : ∀ c l k, ∑ j, (1 - P) k j * (if j = cu g c ∧ l = cu g c then (1 : ℂ_[p]) else 0) -
        ∑ j, D l k j * (if j = cu g c then (1 : ℂ_[p]) else 0) =
      ∑ j, P' l j * (if k = cu g c ∧ j = cu g c then (1 : ℂ_[p]) else 0)) :
    ∀ l k c, D l k (cu g c) = if k = cu g c then -P' l (cu g c) else 0 := by
  intro l k c
  have h := hc1 c l k
  have e1 : ∑ j, (1 - P) k j * (if j = cu g c ∧ l = cu g c then (1 : ℂ_[p]) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = cu g c
    · subst hj
      rw [Matrix.sub_apply, hPcol, Matrix.one_apply, sub_self, zero_mul]
    · simp [hj]
  have e2 : ∑ j, D l k j * (if j = cu g c then (1 : ℂ_[p]) else 0) = D l k (cu g c) := by simp
  have e3 : ∑ j, P' l j * (if k = cu g c ∧ j = cu g c then (1 : ℂ_[p]) else 0) =
      if k = cu g c then P' l (cu g c) else 0 := by
    by_cases hk : k = cu g c <;> simp [hk]
  rw [e1, e2, e3] at h
  split_ifs at h ⊢ <;> linear_combination -h

theorem Paa_idem {g m : ℕ} (P : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (hPP : P * P = P) (hN2 : ∀ i c, P (ab m i) (cu g c) = 0) :
    (Matrix.of fun i j => P (ab m i) (ab m j)) * (Matrix.of fun i j => P (ab m i) (ab m j)) =
      Matrix.of fun i j => P (ab m i) (ab m j) := by
  ext i j
  have := congrFun (congrFun hPP (ab m i)) (ab m j)
  rw [Matrix.mul_apply, sum_eq_sum_handle_add_sum_cusp] at this
  simp only [hN2, zero_mul, Finset.sum_const_zero, add_zero] at this
  simpa [Matrix.mul_apply] using this

theorem rank_ab {g m : ℕ} (P P' : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (D : Fin (g * 2 + m) → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (r0 : Fin (g * 2 + m) → ℂ_[p]) (r1 : Fin (g * 2 + m) → Fin (g * 2 + m) → ℂ_[p])
    (s : Fin (g * 2) → ℂ_[p]) (π : Equiv.Perm (Fin (g * 2)))
    (hPP : P * P = P)
    (hN1 : ∀ i j, P (ab m i) (ab m j) = P' (ab m i) (ab m j))
    (hN2 : ∀ i c, P (ab m i) (cu g c) = 0)
    (hN3 : ∀ c j, P' (cu g c) (ab m j) = 0)
    (hPcol : ∀ k c, P k (cu g c) = if k = cu g c then 1 else 0)
    (hDcol : ∀ l k c, D l k (cu g c) = if k = cu g c then -P' l (cu g c) else 0)
    (hr0a : ∀ i, r0 (ab m i) = 0) (hr0c : ∀ c, r0 (cu g c) = 1)
    (hr1c : ∀ l c, r1 l (cu g c) = 0)
    (habAbEntry : ∀ l i, r1 (ab m l) (ab m i) = if l = π i then s i else 0)
    (hcuspAbEntryZero : ∀ c i, r1 (cu g c) (ab m i) = 0)
    (hrh : ∀ l k, ∑ j, (1 - P) k j * r1 l j - ∑ j, D l k j * r0 j = ∑ j, P' l j * r1 j k) (hs : ∀ i, s i ≠ 0) :
    (Matrix.of fun i j => P (ab m i) (ab m j)).rank = g := by
  set Paa : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p] := Matrix.of fun i j => P (ab m i) (ab m j)
    with hPaadef
  set L : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p] :=
    Matrix.of fun k j => if j = π k then s k else 0 with hLdef
  have hPaa : Paa * Paa = Paa := Paa_idem p P hPP hN2
  have key : (1 - Paa) * L = L * Paaᵀ := by
    ext k l
    have h := hrh (ab m l) (ab m k)
    rw [sum_eq_sum_handle_add_sum_cusp, sum_eq_sum_handle_add_sum_cusp, sum_eq_sum_handle_add_sum_cusp] at h
    simp only [hr1c, hr0a, hr0c, hDcol, hcuspAbEntryZero, habAbEntry,
      ab_ne_cu₂, if_false, mul_zero, mul_one, Finset.sum_const_zero, add_zero, sub_zero,
      ← hN1, Matrix.sub_apply, Matrix.one_apply, handle_index_inj] at h
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, hLdef, hPaadef,
      Matrix.of_apply, Matrix.transpose_apply]
    rw [h]
    simp [mul_ite, ite_mul, mul_comm]
  have := pj2_alg Paa L hPaa (pj2_monoDet s hs π) key
  rw [Fintype.card_fin] at this
  omega

theorem rank_trace {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hPP : P * P = P) : (P.rank : K) = P.trace := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hPP]
  have := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 he).trace
  rw [Matrix.trace_toLin'_eq] at this
  rw [this]
  rfl

theorem rank_projector_eq_genus_add {g m : ℕ} (P : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (hPP : P * P = P) (hPcol : ∀ k c, P k (cu g c) = if k = cu g c then 1 else 0)
    (hab : (Matrix.of fun i j => P (ab m i) (ab m j)).rank = g) :
    P.rank = g + m := by
  have hN2 : ∀ i c, P (ab m i) (cu g c) = 0 := fun i c => by
    rw [hPcol, if_neg (ab_ne_cu₂ i c)]
  have h1 := rank_trace P hPP
  have h2 := rank_trace _ (Paa_idem p P hPP hN2)
  rw [hab] at h2
  have ht : P.trace = (Matrix.of fun i j => P (ab m i) (ab m j)).trace + m := by
    rw [Matrix.trace, Matrix.trace, sum_eq_sum_handle_add_sum_cusp]
    simp [Matrix.diag, hPcol]
  have : (P.rank : ℂ_[p]) = ((g + m : ℕ) : ℂ_[p]) := by
    rw [h1, ht, ← h2]
    push_cast
    ring
  exact_mod_cast this

theorem cusp_eq_zero_of_vecMul_projector_eq_zero {g m : ℕ} (P P' : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (D : Fin (g * 2 + m) → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p])
    (r0 : Fin (g * 2 + m) → ℂ_[p]) (r1 : Fin (g * 2 + m) → Fin (g * 2 + m) → ℂ_[p])
    (s : Fin (g * 2) → ℂ_[p]) (π : Equiv.Perm (Fin (g * 2)))
    (hPP : P * P = P)
    (hN1 : ∀ i j, P (ab m i) (ab m j) = P' (ab m i) (ab m j))
    (hN2 : ∀ i c, P (ab m i) (cu g c) = 0)
    (hN3 : ∀ c j, P' (cu g c) (ab m j) = 0)
    (hPcol : ∀ k c, P k (cu g c) = if k = cu g c then 1 else 0)
    (hDcol : ∀ l k c, D l k (cu g c) = if k = cu g c then -P' l (cu g c) else 0)
    (hr0a : ∀ i, r0 (ab m i) = 0) (hr0c : ∀ c, r0 (cu g c) = 1)
    (hr1c : ∀ l c, r1 l (cu g c) = 0)
    (habAbEntry : ∀ l i, r1 (ab m l) (ab m i) = if l = π i then s i else 0)
    (hcuspAbEntryZero : ∀ c i, r1 (cu g c) (ab m i) = 0)
    (hrh : ∀ l k, ∑ j, (1 - P) k j * r1 l j - ∑ j, D l k j * r0 j = ∑ j, P' l j * r1 j k) (y : Fin (g * 2 + m) → ℂ_[p]) (hy : ∀ j, ∑ i, y i * P i j = 0) :
    (∀ c, y (cu g c) = 0) ∧ ∀ j, ∑ i, y i * P' i j = 0 := by
  have hyc : ∀ c, y (cu g c) = 0 := by
    intro c
    have := hy (cu g c)
    simp only [hPcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    exact this
  have hab : ∀ j, ∑ i, y i * P' i (ab m j) = 0 := by
    intro j
    have := hy (ab m j)
    rw [sum_eq_sum_handle_add_sum_cusp] at this ⊢
    simp only [hyc, zero_mul, Finset.sum_const_zero, add_zero, hN3, mul_zero] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [hN1]
  have hcuspRowZero : ∀ c k, r1 (cu g c) k = 0 := by
    intro c k
    refine Fin.addCases (fun i => ?_) (fun c' => ?_) k
    · exact hcuspAbEntryZero c i
    · exact hr1c (cu g c) c'
  set β : Fin m → ℂ_[p] := fun c => ∑ l, y l * P' l (cu g c) with hβ
  set ρ1 : Fin (g * 2 + m) → ℂ_[p] := fun j => ∑ l, y l * r1 l j with hρ1
  have hu : ∀ k, ((1 - P) *ᵥ ρ1) k + ∑ c, (if k = cu g c then β c else 0) = 0 := by
    intro k
    have h1 : ∑ l, y l * (∑ j, (1 - P) k j * r1 l j - ∑ j, D l k j * r0 j) =
        ∑ l, y l * ∑ j, P' l j * r1 j k := Finset.sum_congr rfl fun l _ => by rw [hrh l k]
    have e1 : ∑ l, y l * ∑ j, P' l j * r1 j k = 0 := by
      rw [show ∑ l, y l * ∑ j, P' l j * r1 j k = ∑ j, (∑ l, y l * P' l j) * r1 j k by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
      rw [sum_eq_sum_handle_add_sum_cusp]
      simp only [hab, zero_mul, Finset.sum_const_zero, zero_add, hcuspRowZero, mul_zero]
    have e2 : ∀ l, ∑ j, D l k j * r0 j = ∑ c, (if k = cu g c then -P' l (cu g c) else 0) := by
      intro l
      rw [sum_eq_sum_handle_add_sum_cusp]
      simp only [hr0a, hr0c, hDcol, mul_zero, mul_one, Finset.sum_const_zero, zero_add]
    have e3 : ∑ l, y l * ∑ j, (1 - P) k j * r1 l j = ((1 - P) *ᵥ ρ1) k := by
      simp only [Matrix.mulVec, dotProduct, hρ1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e4 : ∑ l, y l * ∑ c, (if k = cu g c then -P' l (cu g c) else 0) =
        -∑ c, (if k = cu g c then β c else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · simp [hβ, mul_neg, Finset.sum_neg_distrib]
      · simp
    simp only [mul_sub, Finset.sum_sub_distrib, e2, e3, e4, e1] at h1
    linear_combination h1
  have hu0 : (1 - P) *ᵥ ρ1 + (fun k => ∑ c, (if k = cu g c then β c else 0)) = 0 :=
    funext fun k => by simpa using hu k
  have hP0 : P *ᵥ ((1 - P) *ᵥ ρ1) = 0 := by
    rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec]
  have hβ0 : ∀ c0, β c0 = 0 := by
    intro c0
    have := congrFun (congrArg (fun v => P *ᵥ v) hu0) (cu g c0)
    simp only [Matrix.mulVec_add, hP0, Matrix.mulVec_zero, zero_add, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero] at this
    rw [Finset.sum_comm] at this
    simpa [Finset.sum_ite_eq', hPcol, cu_inj_iff] using this
  refine ⟨hyc, fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun c => ?_) j
  · exact hab i
  · exact hβ0 c

end
end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
