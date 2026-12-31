import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
theorem sub_mem_submodule_of_nat_mul_dense {a : ℤ_[p] → End ℂ_[p] W} (c : ∀ (l : Dual ℂ_[p] W) w, Continuous fun s => l (a s w)) (K : Submodule ℂ_[p] W) (v w : W) (t : ℤ_[p]) (h : ∀ m : ℕ, a (m * t) v - w ∈ K) (s) : a (s * t) v - w ∈ K :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K _).1 fun l m => congrFun (PadicInt.denseRange_natCast.equalizer (g := fun s => l (a (s * t) v - w)) (h := 0)
    (by simp only [map_sub]; exact ((c l v).comp (continuous_mul_const t)).sub continuous_const) continuous_const (funext fun k => (Submodule.mem_dualAnnihilator l).1 m _ (h k))) s
theorem eventually_isNilpotent_prime_pow_sub_one [Module.Finite ℂ_[p] W] {a : ℤ_[p] → End ℂ_[p] W} (c : ∀ (l : Dual ℂ_[p] W) w, Continuous fun s => l (a s w)) (a0 : a 0 = 1) (m : ∀ s t, a (s + t) = a s * a t) {u : ℤ_[p]ˣ} (o : ¬ IsOfFinOrder u)
    {R : End ℂ_[p] W} (r : Function.Injective R) (e : ∀ s, R * a (u * s) = a s * R) : ∀ᶠ k in atTop, IsNilpotent (a (p ^ k) - 1) := by
  have pw : ∀ t (k : ℕ), a (k * t) = a t ^ k := fun t k => by induction k with
    | zero => simp [a0]
    | succ k i => rw [Nat.cast_succ, add_mul, one_mul, m, i, pow_succ]
  have e' : ∀ k : ℕ, R ^ k * a (u ^ k : ℤ_[p]ˣ) = a 1 * R ^ k := fun k => by induction k with
    | zero => simp
    | succ k i => rw [pow_succ R, pow_succ' u, mul_assoc, Units.val_mul, e, ← mul_assoc, i, mul_assoc]
  have f := (a 1).finite_hasEigenvalue
  have : ∀ μ ∈ {μ | (a 1).HasEigenvalue μ}, ∀ᶠ k in atTop, μ ^ p ^ k = 1 := fun μ h => by
    obtain ⟨v, h⟩ := End.HasEigenvalue.exists_hasEigenvector h
    choose l hl using fun s => Submodule.mem_span_singleton.1 (sub_mem_submodule_of_nat_mul_dense c (ℂ_[p] ∙ v) v 0 1 (fun k => by rw [pw, h.pow_apply, sub_zero]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) s)
    simp only [mul_one, sub_zero] at hl
    obtain ⟨i, -, j, -, n, q⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun k : ℕ => l (u ^ k : ℤ_[p]ˣ)) (fun k _ => End.hasEigenvalue_of_hasEigenvector (x := (R ^ k) v)
      ⟨End.mem_eigenspace_iff.2 (by rw [← End.mul_apply, ← e', End.mul_apply, ← hl, map_smul]), (map_ne_zero_iff _ (End.coe_pow R k ▸ r.iterate k)).2 h.2⟩) f
    have d : ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - (u ^ j : ℤ_[p]ˣ) ≠ 0 := fun z => n (injective_pow_iff_not_isOfFinOrder.2 o (Units.ext (sub_eq_zero.1 z)))
    generalize ((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) = x, ((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) = y at q d
    have g : a (x - y) v = v := by rw [sub_eq_neg_add, m, End.mul_apply, ← hl x, q, hl, ← End.mul_apply, ← m, neg_add_cancel, a0, End.one_apply]
    filter_upwards [eventually_ge_atTop (x - y).valuation] with k b
    obtain ⟨s, z⟩ : x - y ∣ p ^ k := by rw [PadicInt.unitCoeff_spec d, Units.mul_left_dvd]; exact pow_dvd_pow _ b
    have := sub_mem_submodule_of_nat_mul_dense c ⊥ v v (x - y) (fun k => by rw [pw, End.pow_apply, Function.iterate_fixed g, sub_self]; rfl) s
    rw [mul_comm, ← z, ← mul_one (_ ^ k), ← Nat.cast_pow, pw, h.pow_apply, Submodule.mem_bot, sub_eq_zero] at this
    exact smul_left_injective _ h.2 (this.trans (one_smul _ v).symm)
  filter_upwards [(eventually_all_finite f).2 this] with k h
  rw [← mul_one (_ ^ k), ← Nat.cast_pow, pw, End.isNilpotent_iff_of_finite]
  intro w
  induction (a 1).iSup_maxGenEigenspace_eq_top.ge (Submodule.mem_top (x := w)) using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ s t =>
    obtain ⟨i, s⟩ := s
    obtain ⟨j, t⟩ := t
    exact ⟨i + j, by rw [map_add, End.pow_map_zero_of_le (Nat.le_add_right i j) s, End.pow_map_zero_of_le (Nat.le_add_left j i) t, add_zero]⟩
  | mem μ x s =>
    by_cases z : x = 0
    · simp [z]
    obtain ⟨i, s⟩ := (End.mem_maxGenEigenspace _ _ _).1 s
    have b := h μ (End.hasEigenvalue_of_hasGenEigenvalue (k := i) (Submodule.ne_bot_iff _ |>.2 ⟨x, End.mem_genEigenspace_nat.2 s, z⟩))
    obtain ⟨q, t⟩ := (dvd_iff_isRoot (p := X ^ p ^ k - 1) (a := μ)).2 (by simp [b])
    have := congrArg (fun P => aeval (a 1) (P ^ i)) (t.trans (mul_comm _ _))
    simp only [mul_pow, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one, Algebra.algebraMap_eq_smul_one] at this
    exact ⟨i, by rw [this, End.mul_apply, s, map_zero]⟩
theorem eventually_pow_mul_mem_openSubgroup {Γ : Type} [Group Γ] [TopologicalSpace Γ] (c : Multiplicative ℤ_[p] →ₜ* Γ) (U : OpenSubgroup Γ) : ∀ᶠ k in atTop, ∀ s, c (.ofAdd (p ^ k * s)) ∈ U := by
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 (((c.continuous.comp continuous_ofAdd).tendsto' 0 1 (map_one c)).eventually_mem U.mem_nhds_one)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl)).eventually (Metric.ball_mem_nhds _ e)] with k b s
  rw [dist_zero_right] at b
  exact h (by rw [dist_zero_right, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) s.norm_le_one).trans_lt b)
def li {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℚ_[p] →+* End ℂ_[p] (ι → ℂ_[p]) := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
theorem continuous_dual_matrix_action {ι : Type} [Fintype ι] [DecidableEq ι] (l : Dual ℂ_[p] (ι → ℂ_[p])) (w) : Continuous fun A : Matrix ι ι ℚ_[p] => l (li A w) :=
  l.continuous_of_finiteDimensional.comp ((continuous_id.matrix_map (continuous_algebraMap _ _)).matrix_mulVec continuous_const)
theorem eventually_unipotent_of_conj_pow {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] [Fintype ι] [DecidableEq ι] {r : Γ → Matrix ι ι ℚ_[p]} (h : IsOpenSubgroupRepresentation r) (c : Multiplicative ℤ_[p] →ₜ* Γ) {η : Γ →* ℤ_[p]ˣ} {x} (o : ¬ IsOfFinOrder (η x))
    (e : ∀ x s, x * c (.ofAdd s) * x⁻¹ = c (.ofAdd (η x * s))) : ∀ᶠ k in atTop, IsNilpotent (li (r (c (.ofAdd (p ^ k)))) - 1) := by
  obtain ⟨U, u, r1, m⟩ := h
  obtain ⟨j, b⟩ := (eventually_pow_mul_mem_openSubgroup c U).exists
  obtain ⟨i, i0, -, v⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite) x
  have := eventually_isNilpotent_prime_pow_sub_one (a := fun s => li (r (c (.ofAdd (p ^ j * s))))) (u := η (x ^ i)) (R := li (r (x ^ i)⁻¹)) (fun l w => (continuous_dual_matrix_action l w).comp (u.comp_continuous (c.continuous.comp (continuous_ofAdd.comp (continuous_const_mul _))) b))
    (by simp [r1]) (fun s t => by rw [mul_add, ofAdd_add, map_mul, m _ (b s) _ (b t), map_mul]) (by rwa [map_pow, isOfFinOrder_pow, or_iff_left i0.ne'])
    (Function.LeftInverse.injective (g := li (r (x ^ i))) fun w => by rw [← End.mul_apply, ← map_mul, ← m _ v _ (inv_mem v), mul_inv_cancel, r1, map_one, End.one_apply])
    fun s => by rw [← map_mul, ← map_mul, ← m _ (inv_mem v) _ (b _), ← m _ (b _) _ (inv_mem v), mul_left_comm, ← e, mul_assoc, inv_mul_cancel_left]
  filter_upwards [(tendsto_sub_atTop_nat j).eventually this, eventually_ge_atTop j] with k s t
  rwa [← pow_add, Nat.add_sub_cancel' t] at s
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] (k1 : K1) {ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (z : IsSemisimplePoint ζ) {η : Γ →* ℤ_[p]ˣ} (c : Continuous η) (h : ζ (ch η) = 1)
include k1 z c h
theorem functional_polynomial_eval_eq_eval_one (P : ℂ_[p][X]) : (ζ fun x => P.eval (ch η x)) = P.eval 1 := by
  have : ∀ k : ℕ, ch η ^ k ∈ MatrixCoefficientGerms p Γ ∧ ζ (ch η ^ k) = 1 := fun k => by induction k with
    | zero => exact ⟨(k1 p Γ).1.1, z.1⟩
    | succ k i => rw [pow_succ]; exact ⟨((k1 p Γ).1.2 _ i.1).2.2 _ (character_mem_matrixCoefficients η c), by rw [z.2.2.1 _ i.1 _ (character_mem_matrixCoefficients η c), i.2, h, mul_one]⟩
  induction P using Polynomial.induction_on' with
  | add P Q s t => simp only [eval_add]; exact (map_add ζ _ _).trans (by rw [s, t])
  | monomial k b => simp only [eval_monomial]; exact (map_smul ζ b (ch η ^ k)).trans (by simp [(this k).2])
theorem point_cocycle_eq_of_unipotent {a : ℤ_[p] → End ℂ_[p] W} {d : ℤ_[p] → W} {w : W} (m : ∀ s, a (s + 1) = a s * a 1 ∧ d (s + 1) = d s + a s w) (n : IsNilpotent (a 1 - 1)) (l : Dual ℂ_[p] W) (cd : Continuous (l ∘ d)) :
    (ζ fun x => l (d (η x))) = l (d 1) := by
  obtain ⟨N, n⟩ := n
  have e : ∀ k, (fwdDiff 1)^[k + 1] (l ∘ d) = fun s => l (a s (((a 1 - 1) ^ k) w)) := fun k => by induction k with
    | zero => ext s; simp [fwdDiff, (m s).2]
    | succ k i => rw [Function.iterate_succ_apply', i]; ext s; simp [fwdDiff, (m s).1, pow_succ']
  let P : ℂ_[p][X] := ∑ k ∈ Finset.range (N + 1), C ((fwdDiff 1)^[k] (l ∘ d) 0 / k.factorial) * descPochhammer _ k
  have q : ∀ s, l (d s) = P.eval (algebraMap ℚ_[p] _ (s : ℤ_[p])) := congrFun (PadicInt.denseRange_natCast.equalizer cd (P.continuous.comp ((continuous_algebraMap _ _).comp continuous_subtype_val)) (funext fun j => by
    have := shift_eq_sum_fwdDiff_iter (1 : ℤ_[p]) (l ∘ d) j 0
    simp only [zero_add, nsmul_one] at this
    have u : ∀ k, (C ((fwdDiff 1)^[k] (l ∘ d) 0 / k.factorial) * descPochhammer _ k).eval (j : ℂ_[p]) = j.choose k • (fwdDiff 1)^[k] (l ∘ d) 0 := fun k => by
      rw [eval_mul, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div]; ring
    refine this.trans (.trans ?_ (by simp only [Function.comp, PadicInt.coe_natCast, map_natCast, P, eval_finsetSum, u]; rfl))
    refine (Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ j + N + 1)) fun k _ b => ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ b => ?_).symm
    · rw [Nat.choose_eq_zero_of_lt (by simpa using b), zero_smul]
    · obtain ⟨k, rfl⟩ : ∃ i, k = i + N + 1 := ⟨k - N - 1, by simp at b; omega⟩
      rw [e, pow_add, n]; simp))
  simp only [q]
  simpa using functional_polynomial_eval_eq_eval_one k1 z c h P
end ProPGrothendieck.IR.J2
