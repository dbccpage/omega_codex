import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticHondaDiscDefs
noncomputable section
open Filter Topology Complex NumberField
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions.Leg

theorem exists_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ w, P w = 0 → ∃ n : ℕ, q ^ n * w = -1) ∧ ∀ w, P w = (1 + w) * P (q * w) := by
  have g := summable_geometric_of_lt_one (norm_nonneg q) hq
  have sm (w) : Summable fun n : ℕ => ‖q ^ n * w‖ := by simpa using g.mul_right ‖w‖
  refine ⟨fun w => ∏' n : ℕ, (1 + q ^ n * w), fun w => ?_, fun w h => ?_, fun w => ?_⟩
  · have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun (n : ℕ) w => q ^ n * w) (K := Metric.ball 0 (‖w‖ + 1)) Metric.isOpen_ball
      (g.mul_right (‖w‖ + 1)) (.of_forall fun n x hx => by grw [norm_mul, norm_pow, (mem_ball_zero_iff.1 hx).le]) (by fun_prop)
    exact (TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun s => by fun_prop) Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · contrapose! h
    exact tprod_one_add_ne_zero_of_summable (fun n e => h n (by linear_combination e)) (sm w)
  · dsimp only
    rw [tprod_eq_zero_mul'] <;> simp only [pow_succ, mul_assoc, pow_zero, one_mul]
    exact multipliable_one_add_of_summable (sm _)

def quasiPeriods (κ : ℂ) (Θ : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {l | ∃ c, ∀ z, Θ (z + l) = exp (c + κ * conj l * z) * Θ z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d + κ * conj b * a, fun z => by
    rw [← add_assoc, k, h, ← mul_assoc, ← exp_add, map_add]; ring_nf⟩
  neg_mem' := fun {a} ⟨c, h⟩ => ⟨κ * conj a * a - c, fun z => by
    have := h (z + -a)
    rw [neg_add_cancel_right] at this
    rw [this, ← mul_assoc, ← exp_add, map_neg]; ring_nf; simp⟩

theorem exists_theta {a b : ℂ} (h : 0 < (b / a).im) : b * conj a - conj b * a ≠ 0 ∧ ∃ Θ : ℂ → ℂ, Differentiable ℂ Θ ∧
    (∀ z, Θ z = 0 → ∃ m n : ℤ, z = (1 / 2 + m) * a + n * b) ∧
      a ∈ quasiPeriods (2 * π * I / (b * conj a - conj b * a)) Θ ∧ b ∈ quasiPeriods (2 * π * I / (b * conj a - conj b * a)) Θ := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have d0 : b * conj a - conj b * a ≠ 0 := fun e => h.ne' <| conj_eq_iff_im.1 <| by
    rw [map_div₀, div_eq_div_iff (by simpa) a0]; linear_combination -e
  refine ⟨d0, ?_⟩
  have hκ := div_mul_cancel₀ (2 * π * I) d0
  generalize 2 * π * I / (b * conj a - conj b * a) = κ at hκ ⊢
  let e (z : ℂ) := exp (2 * π * I * (z / a))
  have add (x y) : e (x + y) = e x * e y := by simp only [e, ← exp_add]; ring_nf
  have ea (x) : e (x + a) = e x := by rw [add]; simp [e, a0]
  have neg (x) : e x * e (-x) = 1 := by rw [← add]; simp [e]
  have pw (n : ℕ) : e b ^ n = e (n * b) := by simp only [e, ← exp_nat_mul]; ring_nf
  have half (x) (h : e x = -1) : ∃ m : ℤ, x = (1 / 2 + m) * a := by
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (h.trans exp_pi_mul_I.symm)
    exact ⟨m, (div_eq_iff a0).1 (mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hm))⟩
  obtain ⟨P, dP, zP, fP⟩ := exists_prod (q := e b) (by simpa [e, norm_exp] using mul_pos Real.two_pi_pos h)
  refine ⟨fun z => exp (κ * conj a / a * z ^ 2 / 2) * (P (e z) * P (e (b + -z))), by fun_prop, fun z hz => ?_,
    ⟨κ * conj a * a / 2, fun z => ?_⟩, κ * conj a / a * b ^ 2 / 2, fun z => ?_⟩
  · simp only [mul_eq_zero, exp_ne_zero, false_or] at hz
    rcases hz with hz | hz <;> obtain ⟨n, hn⟩ := zP _ hz <;> rw [pw, ← add] at hn <;> obtain ⟨m, hm⟩ := half _ hn
    · exact ⟨m, -n, by push_cast; linear_combination hm⟩
    · exact ⟨-m - 1, n + 1, by push_cast; linear_combination -hm⟩
  · dsimp only
    rw [ea, ← ea (b + -(z + a)), show b + -(z + a) + a = b + -z by ring, ← mul_assoc _ (exp _), ← exp_add]
    congr 2; field_simp; ring
  · have : P (e (z + b)) * P (e (b + -(z + b))) = e (-z) * (P (e z) * P (e (b + -z))) := by
      rw [show b + -(z + b) = -z by ring, fP (e z), fP (e (-z)), add_comm z, add, add]
      linear_combination -P (e b * e z) * P (e b * e (-z)) * neg z
    dsimp only
    rw [this]
    generalize P (e z) * _ = T
    simp only [e, ← mul_assoc, ← exp_add]
    rw [← hκ]
    congr 2; field_simp; ring

variable {p : ℕ} [Fact p.Prime] {𝔈 : Loc.Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool)

def bar (x : k) : k := (Algebra.trace ℚ k x : ℚ) - x

theorem emb_bar (x : k) : Q.emb s (bar x) = conj (Q.emb s x) := by
  classical
  have ne : ComplexEmbedding.conjugate Q.σ ≠ Q.σ := Q.imag
  have : ((Algebra.trace ℚ k x : ℚ) : ℂ) = ∑ σ : k →+* ℂ, σ x := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl).symm
  rw [← Finset.eq_univ_of_card {ComplexEmbedding.conjugate Q.σ, Q.σ} (by rw [Finset.card_pair ne, Embeddings.card, Q.rank]),
    Finset.sum_pair ne] at this
  rw [bar, map_sub, map_ratCast, this]
  cases s <;> simp [Quad.emb]

theorem exists_bar {x : k} (h : IsIntegral ℤ x) : ∃ n : ℤ, bar x = n - x := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) h)
  exact ⟨n, by simp [bar, ← hn]⟩

theorem int_bar {x : k} (h : IsIntegral ℤ x) : IsIntegral ℤ (bar x) := by
  obtain ⟨n, hn⟩ := exists_bar h
  exact hn ▸ (isIntegral_algebraMap (x := n)).sub h

theorem int_nat (n : ℕ) : IsIntegral ℤ (n : k) := natCast_mem (integralClosure ℤ k) n

variable (p k) in
def pInt : Subring k where
  carrier := {x | ∃ n : ℕ, IsIntegral ℤ ((p : k) ^ n * x)}
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  neg_mem' := fun ⟨n, h⟩ => ⟨n, by simpa using h.neg⟩
  mul_mem' := fun ⟨n, h⟩ ⟨m, l⟩ => ⟨n + m, (congrArg (IsIntegral ℤ) (by ring)).mp (h.mul l)⟩
  add_mem' := fun ⟨n, h⟩ ⟨m, l⟩ => ⟨n + m, (congrArg (IsIntegral ℤ) (by ring)).mp ((h.mul ((int_nat p).pow m)).add (l.mul ((int_nat p).pow n)))⟩

theorem mem_pInt {x : k} (h : IsIntegral ℤ x) : x ∈ pInt p k := ⟨0, by simpa⟩

structure IsSigma (δ : k) (Θ : ℂ → ℂ) : Prop where
  ne : δ ≠ 0
  int : IsIntegral ℤ δ
  odd : conj (Q.emb s δ) = -Q.emb s δ
  diff : Differentiable ℂ Θ
  zero : ∀ z, Θ z = 0 → ∃ x ∉ pInt p k, z = Q.emb s x
  per : ∀ x : k, IsIntegral ℤ x → Q.emb s x ∈ quasiPeriods (2 * π * I / Q.emb s δ) Θ

theorem exists_sigma : ∃ δ Θ, IsSigma Q s δ Θ := by
  obtain ⟨ω, hω⟩ : ∃ ω : Module.Basis (Fin 2) ℚ k, ∀ x, IsIntegral ℤ x ↔ x ∈ Submodule.span ℤ (.range ω) := by
    refine ⟨(integralBasis k).reindex (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis (integralBasis k)).symm.trans Q.rank)), fun x => ?_⟩
    rw [Module.Basis.range_reindex, mem_span_integralBasis]
    exact IsIntegralClosure.isIntegral_iff
  have int (i) := (hω _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨i, j, ij, h⟩ : ∃ i j, i ≠ j ∧ 0 < (Q.emb s (ω j) / Q.emb s (ω i)).im := by
    rcases lt_trichotomy (Q.emb s (ω 1) / Q.emb s (ω 0)).im 0 with h | h | h
    · refine ⟨1, 0, by simp, ?_⟩
      rw [← inv_div, inv_im]
      exact div_pos (neg_pos.2 h) (normSq_pos.2 (by simp [ω.ne_zero]))
    · rw [← conj_eq_iff_im, ← map_div₀, ← emb_bar, (Q.emb s).injective.eq_iff, bar] at h
      have : ω 1 = (Algebra.trace ℚ k (ω 1 / ω 0) / 2) • ω 0 := by
        rw [Rat.smul_def, ← div_eq_iff (ω.ne_zero 0)]; push_cast; linear_combination -h / 2
      simpa using congrArg (ω.repr · 1) this
    · exact ⟨0, 1, by simp, h⟩
  obtain ⟨d0, Θ, d, z, a, b⟩ := exists_theta h
  simp only [← emb_bar, ← map_mul, ← map_sub] at d0 a b
  refine ⟨_, Θ, (map_ne_zero _).1 d0, ((int j).mul (int_bar (int i))).sub ((int_bar (int j)).mul (int i)), by simp [emb_bar], d,
    fun w hw => ?_, fun x hx => ?_⟩
  · obtain ⟨m, n, rfl⟩ := z w hw
    refine ⟨(1 / 2 + m : ℚ) • ω i + (n : ℚ) • ω j, fun ⟨r, hr⟩ => ?_, by simp [Rat.smul_def, map_ofNat]⟩
    obtain ⟨c, hc⟩ := (ω.mem_span_iff_repr_mem ℤ _).1 ((hω _).1 hr) i
    obtain ⟨t, ht⟩ := ((Fact.out : p.Prime).odd_of_ne_two (by have := Q.seven_le; omega)).pow (n := r)
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, ht] at hc
    simp [ij] at hc
    have : (2 * (c - t - m - 2 * t * m) : ℤ) = 1 := by qify; linear_combination 2 * hc
    omega
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hω x).1 hx)
    rw [map_sum]
    refine sum_mem fun l _ => ?_
    rw [map_zsmul]
    obtain rfl | rfl : l = i ∨ l = j := by omega
    exacts [zsmul_mem a _, zsmul_mem b _]

end ArtinSoluble.L.Op.EllipticFunctions.Leg
