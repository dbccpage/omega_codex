import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.AdjointCount

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {g k q : ℕ} [Fact q.Prime]

theorem tensorPower_prod_pairs {S : Type} [CommRing S] (M : Mx g S) (B : Fin k → Mx g S) (π : Fin k × Bool ≃ Fin (2 * k)) :
    slotwiseTensorAction (fun _ => M) (fun s => ∏ t, B t (s (π (t, false))) (s (π (t, true)))) = fun s => ∏ t, (M * B t * Mᵀ) (s (π (t, false))) (s (π (t, true))) := by
  funext x
  have e : ∀ t i j, (M * B t * Mᵀ) i j = ∑ p : _ × _, M j p.2 * M i p.1 * B t p.1 p.2 := fun t i j => by
    simp only [mul_apply, transpose_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, Finset.prod_univ_sum, Fintype.piFinset_univ, slotwiseTensorAction]
  refine Fintype.sum_equiv ((π.symm.arrowCongr (Equiv.refl _)).trans ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _))) _ _ fun b => ?_
  rw [← π.prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  simp only [Fintype.prod_bool]
  rfl

theorem tensorProdAction_smul {n r : ℕ} {S : Type} [CommRing S] (M : Fin r → Mat S n) (c : S) (v) : slotwiseTensorAction M (c • v) = c • slotwiseTensorAction M v := by
  funext x
  simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem tensorProdAction_add {n r : ℕ} {S : Type} [CommRing S] (M : Fin r → Mat S n) (v w) : slotwiseTensorAction M (v + w) = slotwiseTensorAction M v + slotwiseTensorAction M w := by
  funext x
  simp [slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
theorem tensorPower_smul_one {n r : ℕ} {S : Type} [CommRing S] (c : S) (v : (Fin r → Fin n) → S) : slotwiseTensorAction (fun _ => c • (1 : Mat S n)) v = c ^ r • v := by
  funext x
  rw [slotwiseTensorAction, Finset.sum_eq_single x]
  · simp
  · intro b _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm]), zero_mul]
  · simp

theorem mul_adj {S : Type} [Field S] {T : Mx g S} {c : S} (c0 : c ≠ 0) (h : Tᵀ * StandardAlternatingMatrix₂ S g * T = c • StandardAlternatingMatrix₂ S g) :
    adj T * T = c • 1 ∧ T * adj T = c • 1 ∧ T * StandardAlternatingMatrix₂ S g * Tᵀ = c • StandardAlternatingMatrix₂ S g := by
  have a : adj T * T = c • 1 := by
    rw [adj, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, h, Matrix.mul_smul, Matrix.neg_mul, symplecticForm_mul_self_eq_neg_one, neg_neg]
  have b : T * adj T = c • 1 := by
    rw [← mul_eq_one_comm.1 (show (c⁻¹ • adj T) * T = 1 by rw [Matrix.smul_mul, a, inv_smul_smul₀ c0]), Matrix.mul_smul, smul_inv_smul₀ c0]
  refine ⟨a, b, ?_⟩
  have := congrArg (· * StandardAlternatingMatrix₂ S g) b
  simpa [adj, Matrix.mul_assoc, symplecticForm_mul_self_eq_neg_one] using this

def MatrixRadiusCondition (r : ℝ) (M : Mx g ℂ_[q]) : Prop := ∀ s t, ‖M s t‖ ≤ r
theorem MatrixRadiusCondition.mul {a b} {M N : Mx g ℂ_[q]} (h : MatrixRadiusCondition a M) (h' : MatrixRadiusCondition b N) : MatrixRadiusCondition (a * b) (M * N) := fun s t => by
  have a0 := (norm_nonneg _).trans (h s t)
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 ((norm_nonneg _).trans (h' s t))) fun _ _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) a0)
theorem MatrixRadiusCondition.adj {a} {M : Mx g ℂ_[q]} (h : MatrixRadiusCondition a M) : MatrixRadiusCondition a (adj M) := by
  have e : MatrixRadiusCondition 1 (StandardAlternatingMatrix₂ ℂ_[q] g) := fun s t => standardSymplectic_apply_eq_intCast (S := ℂ_[q]) s t ▸ IsUltrametricDist.norm_intCast_le_one _ _
  simpa only [one_mul, mul_one, Z.adj] using (MatrixRadiusCondition.mul (M := -StandardAlternatingMatrix₂ ℂ_[q] g) (N := Mᵀ) (fun s t => (norm_neg _).trans_le (e s t)) fun s t => h t s).mul e

theorem MatrixRadiusCondition.inv {r} {N : Mx g ℂ_[q]} (h : MatrixRadiusCondition r N) (r0 : 0 ≤ r) (r1 : r < 1) : ∃ W, MatrixRadiusCondition 1 W ∧ W * (1 + N) = 1 := by
  have k : ∀ v : Fin (g + g) → ℂ_[q], ‖v‖ ≤ ‖(1 + N) *ᵥ v‖ := fun v => by
    by_contra! c
    have b : ‖-(N *ᵥ v)‖ ≤ r * ‖v‖ := by
      refine (norm_neg _).trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      rw [mulVec, dotProduct]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ =>
        (norm_mul _ _).trans_le (mul_le_mul (h _ _) (norm_le_pi_norm _ _) (norm_nonneg _) r0)
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c (b.trans_lt (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt c) r1)))
    simp [add_mulVec] at this
  have u := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w e => by
    have := k (v - w)
    rwa [mulVec_sub, e, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at this)
  refine ⟨_, fun s t => ?_, nonsing_inv_mul _ u⟩
  have := (norm_le_pi_norm _ s).trans (k ((1 + N)⁻¹ *ᵥ Pi.single t 1))
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, Pi.norm_single, norm_one] at this
  simpa using this

theorem prod_near {ι : Type} {ε : ℝ} (e0 : 0 ≤ ε) {a b : ι → ℂ_[q]} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (h : ∀ i, ‖a i - b i‖ ≤ ε) (s : Finset ι) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, show ∀ x y u v : ℂ_[q], x * y - u * v = x * (y - v) + (x - u) * v by intros; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih
    · exact (mul_le_of_le_one_right (norm_nonneg _) (mem_Op.1 (prod_mem fun i _ => mem_Op.2 (hb i)))).trans (h i)

theorem norm_tensorPower_sub_le₂ {ε : ℝ} (e0 : 0 ≤ ε) {M U : Mx g ℂ_[q]} (hM : MatrixRadiusCondition 1 M) (hU : MatrixRadiusCondition 1 U) (h : MatrixRadiusCondition ε (M - U)) (v : TensorCoordinates₂ g k ℂ_[q]) :
    ‖slotwiseTensorAction (fun _ => M) v - slotwiseTensorAction (fun _ => U) v‖ ≤ ε * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  rw [Pi.sub_apply, slotwiseTensorAction, slotwiseTensorAction, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => ?_
  rw [← sub_mul, norm_mul]
  exact mul_le_mul (prod_near e0 (fun _ => hM _ _) (fun _ => hU _ _) (fun _ => h _ _) _) (norm_le_pi_norm _ _) (norm_nonneg _) e0

theorem fermat {x y : ℂ_[q]} (hy : y ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) (h1 : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖x ^ q - y‖ < 1 := by
  have hx : ‖x‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (x - y) y).trans (max_le h.le h1)
  have a := prod_near (norm_nonneg _) (fun _ => hx) (fun _ => h1) (fun _ => le_rfl) (Finset.range q)
  simp only [Finset.prod_const, Finset.card_range] at a
  rw [← sub_add_sub_cancel _ (y ^ q)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (a.trans_lt h) ?_)
  obtain ⟨u, rfl⟩ := hy
  rw [norm_algebraMap'] at h1
  rw [← map_pow, ← map_sub, norm_algebraMap']
  obtain ⟨v, rfl⟩ : ∃ v : ℤ_[q], (v : ℚ_[q]) = u := ⟨⟨u, h1⟩, rfl⟩
  have : v ^ q - v ∈ RingHom.ker PadicInt.toZMod := by simp [RingHom.mem_ker]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at this
  exact this

theorem deg_adj {σ : Type} {D : ℕ} {φ : Mx g (MP σ ℤ)} (h : ∀ s t, (φ s t).totalDegree ≤ D) (s t) : (adj φ s t).totalDegree ≤ D := by
  have e : ∀ s t, (StandardAlternatingMatrix₂ (MP σ ℤ) g s t).totalDegree = 0 := fun s t => by rw [standardSymplectic_apply_eq_intCast]; exact MvPolynomial.totalDegree_C _
  rw [adj, mul_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [e, add_zero, mul_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [Matrix.neg_apply, MvPolynomial.totalDegree_neg, e, zero_add]
  exact h _ _

theorem map_standardSymplectic {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') : (StandardAlternatingMatrix₂ S g).map f = StandardAlternatingMatrix₂ S' g := by
  ext i j
  rw [map_apply, standardSymplectic_apply_eq_intCast, standardSymplectic_apply_eq_intCast (S := S'), map_intCast]
theorem map_adj {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (M : Mx g S) : (adj M).map f = adj (M.map f) := by
  rw [adj, Matrix.map_mul, Matrix.map_mul, Matrix.map_neg _ (map_neg f), map_standardSymplectic, transpose_map, adj]
end Z
end MumfordTateTateForms.LG.LevelRing
