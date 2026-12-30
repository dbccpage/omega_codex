import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.DifferentialsAndHodgeTateMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights.Limit
open Filter Topology IntermediateField Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {k L : Type} [NormedField k] [IsUltrametricDist k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]
  [IsFunctionField k L] {t r s a : L} [IsParameter k t]

section
variable {v : AbsoluteValue L ℝ} (hv : IsGaussValuation k s v) (le : v t ≤ 1)
include hv le

open scoped algebraAdjoinAdjoin in
theorem exists_bound : ∃ K, ∀ a ∈ regular k t .univ, v a ≤ K * gaussNorm k t a := by
  classical
  have ht := IsParameter.transcendental (k := k) (t := t)
  have := IsFunctionField.finiteDimensional_adjoin ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  let e := Polynomial.algEquivOfTranscendental k t ht
  have := IsPrincipalIdealRing.of_surjective e e.surjective
  obtain ⟨ι, b, span⟩ : ∃ (ι : Finset L) (b : Module.Basis ι k⟮t⟯ L),
      (integralClosure (Algebra.adjoin k {t}) L).toSubmodule ≤ .span _ (Set.range b) :=
    let ⟨ι, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (Algebra.adjoin k {t}) k⟮t⟯ L
    ⟨ι, _, integralClosure_le_span_dualBasis b hb⟩
  choose K _ hK using fun i => CousinData.exists_bound k t (b.coord i)
  obtain ⟨w, hw⟩ := GaussPoint.exists_isGaussValuation k t
  have polynomial {x} (hx : x ∈ Algebra.adjoin k {t}) : v x ≤ w x :=
    linearFactors_induction hx (fun c => by rw [hv.2, hw.2]) fun c y h => by
      grw [map_mul, map_mul, hw.3, sub_eq_add_neg, hv.1 t, v.map_neg, hv.2, le, h]
  refine ⟨∑ i, K i * v (b i), fun a ha => ?_⟩
  conv_lhs => rw [← b.sum_repr a]
  rw [Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have : Module.IsTorsionFree (Algebra.adjoin k {t}) k⟮t⟯ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (IsFractionRing.injective ..)
  obtain ⟨x, hx⟩ := (b.mem_span_iff_repr_mem (Algebra.adjoin k {t}) a).1 (span (mem_regular_iff_isIntegral.1 ha)) i
  rw [Algebra.smul_def, map_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (((polynomial (hx ▸ x.2)).trans (hw.le_gaussNorm _)).trans (hK i a)) (v.nonneg _)

theorem apply_le_of_regular (ha : a ∈ regular k t .univ) : v a ≤ gaussNorm k t a := by
  obtain ⟨K, hK⟩ := exists_bound hv le
  by_contra! lt
  have pos := (gaussNorm_nonneg k t a).trans_lt lt
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (gaussNorm_nonneg k t a) pos.le)
    ((div_lt_one pos).2 lt)).const_mul K).eventually_lt_const (u := 1) (by simp)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos pos n), ← gaussNorm_pow, ← map_pow] at hn
  exact hn.not_ge (hK _ (pow_mem ha n))

theorem apply_le (ha : a ∈ inside k t) : v a ≤ gaussNorm k t a := by
  obtain ⟨d, hd, mem⟩ := exists_linearFactors_mul_mem_regular ha
  obtain ⟨w, hw, e⟩ := exists_eq_gaussNorm k t (d * a)
  obtain ⟨pos, eq⟩ : 0 < v d ∧ w d = v d := by
    clear mem e
    induction hd using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨c, hc, rfl⟩ := h
      replace hc : 1 < ‖c‖ := by simpa using hc
      refine ⟨v.pos (IsParameter.sub_algebraMap_ne_zero t c), ?_⟩
      rw [hw.3, max_eq_right hc.le, ← hv.2, ← v.map_neg]
      exact (sub_eq_add_neg t _ ▸ hv.1.add_eq_right_of_lt v.map_neg (by grw [v.map_neg, hv.2, le]; exact hc)).symm
    | one => simp
    | mul _ _ _ _ x y => simpa [x.2, y.2] using mul_pos x.1 y.1
  have := apply_le_of_regular hv le mem
  rw [← e, map_mul, map_mul, eq] at this
  exact (le_of_mul_le_mul_left this pos).trans (hw.le_gaussNorm a)

end

variable (k) in
def IsNull (s : L) (x : ℕ → L) : Prop := Tendsto (fun n => gaussNorm k s (x n)) atTop (𝓝 0)

omit [CharZero k] [IsFunctionField k L] in
theorem IsNull.mul {x : ℕ → L} (h : IsNull k t x) (a : L) : IsNull k t (a * x ·) :=
  squeeze_zero (fun _ => gaussNorm_nonneg ..) (fun _ => gaussNorm_mul_le ..) (by simpa using h.const_mul (gaussNorm k t a))

variable {p : ℕ} [Fact p.Prime] {f ω : ℕ → L} (small : ‖(p : k)‖ < 1) (pencil : IsCanonicalPencil k t r)
  (hf : ∀ n (v : Place k L), (p : ℤ) ^ n ∣ v.ord (f n))
include small pencil hf

theorem exists_inside : ∃ a : ℕ → L, (∀ n, dlog k t r (f n) - a n ∈ inside k t) ∧ ∀ s [IsParameter k s], IsNull k s a := by
  obtain ⟨ι, _, b, K, c, u, third⟩ := pencil.exists_thirdKind
  choose S hc mem using fun n => third (f n)
  refine ⟨_, mem, fun s hs => ?_⟩
  obtain ⟨A, hA, bound⟩ := exists_logDerivative_le small s
  have nonneg := gaussNorm_nonneg k s
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).const_mul
    |∑ i, K i * (gaussNorm k s (b i * r * derivative k t s) * A)|
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => nonneg _) (fun n => GaussPoint.sum_le k s (by positivity) fun v hv => ?_) lim
  grw [← le_abs_self]
  refine CousinData.triangle_sum k s fun i => ?_
  obtain ⟨m, hm⟩ := hf n v
  have h₁ : ‖v.ord (f n) * c v i‖ ≤ ‖(p : k)‖ ^ n * K i := norm_mul_le_of_le (by
    simpa [hm] using mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one k m)) (hc n v hv i)
  have h₂ := (gaussNorm_mul_le k s (b i * r * derivative k t s) _).trans (mul_le_mul_of_nonneg_left (bound (u v i)) (nonneg _))
  rw [smul_mul_assoc, gaussNorm_smul, dlog, ← derivative_mul_derivative hs.transcendental t]
  convert mul_le_mul h₁ h₂ (nonneg _) ((norm_nonneg _).trans h₁) using 1 <;> ring_nf

variable (s) [IsParameter k s]

theorem exists_side (hω : ∀ n, ω n ∈ regular k t .univ) (h : IsNull k t fun n => dlog k t r (f n) - ω n) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n v, IsGaussValuation k s v → v t ≤ 1 → v (dlog k t r (f n) - ω n) ≤ δ n := by
  obtain ⟨a, mem, null⟩ := exists_inside small pencil hf
  have lim := (h.add (null t)).add (null s)
  simp only [add_zero] at lim
  refine ⟨_, lim, fun n v hv le => ?_⟩
  grw [← gaussNorm_neg k t (a n), ← CousinData.triangle, ← sub_eq_add_neg, sub_right_comm, ← hv.le_gaussNorm,
    ← apply_le hv le (sub_mem (mem n) (regular_antitone (Set.subset_univ _) (hω n))), ← v.add_le, sub_right_comm,
    sub_add_cancel]

theorem isNull (hω : ∀ n, ω n ∈ polar k t) (h : IsNull k t fun n => dlog k t r (f n) - ω n) :
    IsNull k s fun n => dlog k t r (f n) - ω n := by
  have inv (x : L) : dlog k t⁻¹ (-r / t ^ 3) x = t⁻¹ * dlog k t r x := by
    rw [dlog, dlog, ← derivative_mul_derivative pencil.inv.transcendental t, Derivation.leibniz_inv,
      derivative_parameter, smul_eq_mul]
    ring
  obtain ⟨δ, lim, hδ⟩ := exists_side s small pencil hf (fun n => (mem_polar.1 (hω n)).1) h
  obtain ⟨δ', lim', hδ'⟩ := exists_side s small pencil.inv hf (fun n => (mem_polar.1 (hω n)).2) <| by
    simpa only [IsNull, gaussNorm_inv_parameter, inv, mul_sub] using h.mul t⁻¹
  refine squeeze_zero (g := fun n => max (δ n) (gaussNorm k s t * δ' n)) (fun _ => gaussNorm_nonneg ..)
    (fun n => GaussPoint.le_of_forall fun v hv => le_max_iff.2 <| (le_total (v t) 1).imp (hδ n v hv) fun le => ?_)
    (by simpa using lim.max (lim'.const_mul (gaussNorm k s t)))
  have := mul_le_mul (hv.le_gaussNorm t) (hδ' n v hv (by simpa using inv_le_one_of_one_le₀ le)) (v.nonneg _)
    (gaussNorm_nonneg ..)
  rwa [← map_mul, inv, ← mul_sub, mul_inv_cancel_left₀ (IsParameter.ne_zero k t)] at this

theorem isNull_dlog_sub_differentialFormAction (γ : L ≃ₐ[k] L) (hω : ∀ n, ω n ∈ polar k t) (h : IsNull k t fun n => dlog k t r (f n) - ω n) :
    IsNull k t fun n => dlog k t r (γ (f n)) - differentialFormAction t r γ (ω n) := by
  have transcendental (γ : L ≃ₐ[k] L) : Transcendental k (γ t) :=
    mt (isAlgebraic_algHom_iff γ.toAlgHom γ.injective).1 pencil.transcendental
  have := IsParameter.of_transcendental (transcendental γ.symm)
  have null : IsNull k t fun n => γ (dlog k t r (f n) - ω n) := (isNull (γ.symm t) small pencil hf hω h).congr fun n =>
    (GaussPoint.algHom_eq k (γ.symm t) γ.toAlgHom (γ.apply_symm_apply t) _).symm
  convert null.mul (r * derivative k t (γ t) / γ r) using 2 with n
  have := (map_ne_zero γ).2 pencil.ne_zero
  rw [differentialFormAction_apply, dlog, dlog, map_sub, map_div₀, map_mul, ← derivative_mul_derivative (transcendental γ) t,
    show γ (derivative k t (f n)) = derivative k (γ t) (γ (f n)) from map_derivative γ.toAlgHom t (f n)]
  field_simp

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights.Limit
