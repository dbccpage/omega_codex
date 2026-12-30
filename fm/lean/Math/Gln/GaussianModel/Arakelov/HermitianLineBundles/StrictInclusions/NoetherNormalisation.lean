import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.GelfandFormula
import Mathlib.RingTheory.Nullstellensatz

noncomputable section
namespace Arakelov.Analysis
open MvPolynomial Filter Finset Real
variable {σ ι κ : Type} {n k : ℕ} {r r' : ℝ}

theorem mem_span_monomials {G : Type} [AddCommMonoid G] {w : σ → G} {u : κ → MvPolynomial σ ℂ} {a : κ → G} (hu : ∀ k, (u k).IsWeightedHomogeneous w (a k))
    {f g} (h : f.IsWeightedHomogeneous w g) (m : f ∈ Ideal.span (.range u)) :
    f ∈ Submodule.span ℂ {u k * monomial α 1 | (k) (α) (_ : a k + Finsupp.weight w α = g)} := by
  rw [← h.weightedHomogeneousComponent_same]
  obtain ⟨c, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 m
  rw [map_finsuppSum]
  refine sum_mem fun k _ => ?_
  induction c k using MvPolynomial.induction_on' with
  | add p q a b => simpa [add_mul] using add_mem a b
  | monomial α c =>
    have h := (hu k).mul (isWeightedHomogeneous_monomial w α 1 rfl)
    dsimp only
    rw [show monomial α c * u k = c • (u k * monomial α 1) by rw [← mul_smul_comm, smul_monomial, mul_comm]; simp, map_smul]
    by_cases e : a k + Finsupp.weight w α = g
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same (by rwa [e] at h)]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, α, e, rfl⟩)
    · simp [h.weightedHomogeneousComponent_ne g (Ne.symm e)]

theorem exists_monomial_mem [Fintype σ] [Fintype ι] [DecidableEq ι] (b : σ → ι) {J : Ideal (MvPolynomial σ ℂ)}
    (h : ∀ v, (∀ f ∈ J, eval v f = 0) → ∃ i, ∀ s, b s = i → v s = 0) : ∃ K : ℕ, ∀ α : σ →₀ ℕ, (∀ i, K < ∑ s with b s = i, α s) → monomial α 1 ∈ J := by
  classical
  obtain ⟨K, hK⟩ := J.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨Fintype.card σ * K, fun α l => ?_⟩
  choose j m l using fun i => exists_lt_of_sum_lt (f := fun _ => K) (lt_of_le_of_lt (by grw [sum_const, card_le_univ]; rfl) (l i))
  simp only [mem_filter, mem_univ, true_and] at m
  refine J.mem_of_dvd ?_ (hK (Ideal.pow_mem_pow (x := ∏ s ∈ univ.image j, X s) ?_ K))
  · rw [monomial_eq, Finsupp.prod_pow, map_one, one_mul, ← prod_pow]
    refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun s k => ?_) (prod_dvd_prod_of_subset (univ.image j) _ _ (subset_univ _))
    obtain ⟨i, -, rfl⟩ := mem_image.1 k
    exact pow_dvd_pow _ (l i).le
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact fun v z => (h v z).elim fun i e => by rw [map_prod]; exact prod_eq_zero (mem_image_of_mem j (mem_univ i)) (by simp [e _ (m i)])

structure Step (δ : MvPolynomial (Fin (n + 1)) ℂ) (r r' : ℝ) where
  {m : ℕ}
  m_pos : 0 < m
  t : Fin n → MvPolynomial (Fin (n + 1)) ℂ
  homogeneous (j) : (t j).IsHomogeneous m
  {R R' : ℝ}
  pos : 0 < R
  lt : R < R'
  total_le (j) : total r (t j) ≤ R
  norm_lt (φ : _ →ₐ[ℂ] ℂ) : φ δ = 0 → (∀ j, ‖φ (t j)‖ ≤ R') → ∀ i, ‖φ (X i)‖ < r'
  finite : ∃ (κ : Type) (_ : Fintype κ) (e : κ → _), ∀ b, ∃ c : κ → MvPolynomial (Fin n) ℂ, δ ∣ b - ∑ k, aeval t (c k) * e k

variable {δ : MvPolynomial (Fin (n + 1)) ℂ}

theorem exists_step (h : δ ≠ 0) (hom : δ.IsHomogeneous k) (pos : 0 < r) (l : r < r') : Nonempty (Step δ r r') := by
  classical
  have p := half_pos (log_pos ((one_lt_div pos).2 l))
  obtain ⟨m, ⟨c, one, le⟩, big, m0⟩ := ((exists_fewer h hom p).and ((eventually_le_exp 4 0 p).and (eventually_gt_atTop 0))).exists
  let t (j : Fin n) := X j.succ ^ m - C (c j) * X 0 ^ m
  have ht j : (t j).IsHomogeneous m := (isHomogeneous_X_pow ..).sub (isHomogeneous_C_mul_X_pow ..)
  refine ⟨m0, t, ht, (by positivity : 0 < 2 * r ^ m), (by gcongr; norm_num : _ < 3 * r ^ m), fun j => ?_, fun φ z k i => ?_, ?_⟩
  · refine (map_sub_le_add ..).trans ?_
    simp [X_pow_eq_monomial, C_mul_monomial, total_monomial pos.le, one, two_mul]
  · refine lt_of_pow_lt_pow_left₀ m (pos.trans l).le ((le (φ ∘ X) (by rw [aeval_unique φ] at z; exact z) i).trans_lt ?_)
    have e : r' ^ m = exp (log (r' / r) / 2 * m) * (exp (log (r' / r) / 2 * m) * r ^ m) := by
      rw [← mul_assoc, ← exp_add, ← add_mul, add_halves, exp_mul, exp_log (div_pos (pos.trans l) pos)]; simp [div_pow, pos.ne']
    grw [(pi_norm_le_iff_of_nonneg (r := 3 * r ^ m) (by positivity)).2 (by simpa [t] using k), e]
    gcongr; linarith
  let u (j : Option (Fin n)) := j.elim δ t
  obtain ⟨K, hK⟩ := exists_monomial_mem (fun _ => ()) (J := .span (.range u)) fun v z => ⟨(), fun i _ => by
    have e j : v j.succ ^ m - c j * v 0 ^ m = 0 := by simpa [u, t] using z _ (Ideal.subset_span ⟨some j, rfl⟩)
    have := le v (z _ (Ideal.subset_span ⟨none, rfl⟩)) i
    simp only [e, ← Pi.zero_def, norm_zero, mul_zero, ← norm_pow, norm_le_zero_iff] at this
    exact eq_zero_of_pow_eq_zero this⟩
  have := (Finsupp.finite_of_degree_le (σ := Fin (n + 1)) K).fintype
  let e (α : {α : Fin (n + 1) →₀ ℕ | α.degree ≤ K}) := monomial α.1 (1 : ℂ)
  let S : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    { carrier := {b | ∃ c : _ → MvPolynomial (Fin n) ℂ, δ ∣ b - ∑ k, aeval t (c k) * e k}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, by convert h.add k using 1; simp [add_mul, sum_add_distrib]; ring⟩
      smul_mem' := fun z _ ⟨c, h⟩ => ⟨z • c, by simpa [C_mul', smul_sub, smul_sum] using h.mul_left (C z)⟩ }
  refine ⟨_, inferInstance, e, fun b => (?_ : b ∈ S)⟩
  rw [b.as_sum]
  refine sum_mem fun α _ => ?_
  suffices monomial α 1 ∈ S by simpa [smul_monomial] using S.smul_mem (b.coeff α) this
  clear * - hK ht hom m0
  induction α using (measure Finsupp.degree).wf.induction with | _ α ih =>
  obtain l | l := le_or_gt α.degree K
  · exact ⟨Pi.single ⟨α, l⟩ 1, by simp [Pi.single_apply, e]⟩
  refine Submodule.span_le.2 ?_ (mem_span_monomials (w := 1) (u := u) (a := (·.elim k fun _ => m)) (Option.rec hom ht) (isHomogeneous_monomial 1 rfl)
    (hK α (by simpa [Finsupp.degree_eq_sum] using l)))
  rintro _ ⟨_ | j, β, d, rfl⟩
  · exact ⟨0, by simp [u]⟩
  obtain ⟨c, h⟩ := ih β (show β.degree < α.degree by rw [← d, Finsupp.degree_eq_weight_one]; exact Nat.lt_add_of_pos_left m0)
  exact ⟨(X j * c ·), by simpa [u, mul_sub, mul_sum, mul_assoc] using h.mul_left (t j)⟩

namespace Step
variable (s : Step δ r r') (M : Type) [AddCommGroup M] [Module ℂ M] [Module (MvPolynomial (Fin (n + 1)) ℂ) M] [IsScalarTower ℂ (MvPolynomial (Fin (n + 1)) ℂ) M]
  [Module (MvPolynomial (Fin n) ℂ) M]

def Acts : Prop := ∀ (b : MvPolynomial (Fin n) ℂ) (m : M), b • m = aeval s.t b • m

variable {s M}

theorem Acts.tower (h : s.Acts M) : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) M := ⟨fun _ _ _ => by rw [h, h, map_smul, smul_assoc]⟩

theorem smul_eq (z : ∀ m : M, δ • m = 0) {a b} (h : δ ∣ a - b) (m : M) : a • m = b • m := by
  obtain ⟨c, h⟩ := h; rw [← sub_eq_zero, ← sub_smul, h, mul_smul, z]

theorem Acts.finite [Module.Finite (MvPolynomial (Fin (n + 1)) ℂ) M] (h : s.Acts M) (z : ∀ m : M, δ • m = 0) : Module.Finite (MvPolynomial (Fin n) ℂ) M := by
  obtain ⟨κ, _, e, he⟩ := s.finite
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin (n + 1)) ℂ) (M := M)
  refine ⟨Submodule.fg_def.2 ⟨.range fun p : _ × _ => e p.1 • g p.2, Set.finite_range _, top_unique fun m _ => ?_⟩⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hg.ge (x := m) trivial)
  refine sum_mem fun i _ => (he (b i)).elim fun c d => ?_
  rw [smul_eq z d, sum_smul]
  exact sum_mem fun k _ => by rw [mul_smul, ← h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)

theorem Acts.bd (h : s.Acts M) (pos : 0 < r) {p : Seminorm ℂ M} (b : ∀ i, Bd p (X i : MvPolynomial (Fin (n + 1)) ℂ) r) (j) :
    Bd p (X j : MvPolynomial (Fin n) ℂ) s.R := fun m => by rw [h, aeval_X]; exact (bd_total pos.le b _).mono (s.total_le j) m

theorem Acts.exists_seminorm_ge_bounded_succ (h : s.Acts M) (z : ∀ m : M, δ • m = 0) (pos : 0 < r') {p : Seminorm ℂ M} (bd : ∀ j, Bd p (X j : MvPolynomial (Fin n) ℂ) s.R') :
    ∃ q ≥ p, ∀ i, Bd q (X i : MvPolynomial (Fin (n + 1)) ℂ) r' := by
  classical
  have := h.tower
  have R0 := (s.pos.trans s.lt).le
  obtain ⟨κ, _, e, he⟩ := s.finite
  let q := ∑ k, p.comp (Algebra.lsmul ℂ ℂ M (e k))
  have hq m : q m = ∑ k, p (e k • m) := by simp [q]
  have (b : MvPolynomial (Fin (n + 1)) ℂ) : ∃ C : NNReal, ∀ m, p (b • m) ≤ C * q m := (he b).elim fun c d => ⟨⟨∑ k, total s.R' (c k), by positivity⟩, fun m => by
    grw [smul_eq z d, sum_smul, map_sum_le]
    refine (sum_le_sum fun k i => ?_).trans (sum_mul ..).ge
    grw [mul_smul, ← h _ _, bd_total R0 bd _ _, hq, ← single_le_sum (fun _ _ => apply_nonneg ..) i]⟩
  choose C hC using this
  obtain ⟨q', le, -, new⟩ := exists_renorm (p := C 1 • q) (fun b => ⟨∑ k, C (e k * b), by positivity, fun m => by
      change C 1 * q _ ≤ _ * (C 1 * q m)
      rw [mul_left_comm, sum_mul, hq]; gcongr; grw [← hC, mul_smul]⟩) pos (univ.image X) <|
    forall_mem_image.2 fun i _ φ l => s.norm_lt φ (norm_le_zero_iff.1 (l δ 0 le_rfl (by simp [Bd, z]))) (fun j => l _ _ R0 fun m => by
      change C 1 * q _ ≤ _ * (C 1 * q m)
      rw [mul_left_comm, hq, hq, mul_sum _ _ s.R']; gcongr; grw [← bd j _, h _ _, aeval_X, smul_comm]) i
  exact ⟨q', le_trans (fun m => by simpa using! hC 1 m) le, by simpa using new⟩

end Step
end Arakelov.Analysis
