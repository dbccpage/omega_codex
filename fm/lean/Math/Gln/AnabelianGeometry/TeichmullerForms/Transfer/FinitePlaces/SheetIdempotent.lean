import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.SmallPolydisc
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Taylor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.MeanValue
open Filter Topology

variable {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem exists_completion (hv : IsNonarchimedean v) : ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L)
    (_ : IsUltrametricDist L) (ι : Qbar →+* L), ∀ c, ‖ι c‖ = v c := by
  let ι : Qbar →+* v.Completion := UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom
  have h (c) : ‖ι c‖ = v c := UniformSpace.Completion.norm_coe _
  refine ⟨v.Completion, inferInstance, inferInstance,
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => ?_, ι, h⟩
  rw [← map_natCast ι, h]
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (hv _ _).trans (max_le ih v.map_one.le)

theorem tendsto_of_bounded {c : (Fin d →₀ ℕ) → Qbar} {r s M : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (h : ∀ α, v (c α) * r ^ α.degree ≤ M) : Tendsto (fun α => v (c α) * s ^ α.degree) cofinite (𝓝 0) := by
  have hr := hs.trans_lt hsr
  have h1 : Tendsto (fun α : Fin d →₀ ℕ => α.degree) cofinite atTop :=
    tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le n).subset fun _ h => Nat.le_of_not_le h
  have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le)
    ((div_lt_one hr).2 hsr)).comp h1).const_mul M
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun α => ?_) h2
  calc _ = v (c α) * r ^ α.degree * (s / r) ^ α.degree := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h α) (by positivity)

theorem exists_truncation {f : MvPowerSeries (Fin d) Qbar} {r ε : ℝ} (hε : 0 < ε)
    (h : Tendsto (fun α => v (f.coeff α) * r ^ α.degree) cofinite (𝓝 0)) :
    ∃ Q : MvPolynomial (Fin d) Qbar, Q.coeff 0 = f.coeff 0 ∧
      ∀ α, v (Q.coeff α - f.coeff α) * r ^ α.degree ≤ ε := by
  have h1 := eventually_cofinite.1 (h.eventually (ge_mem_nhds hε))
  obtain ⟨S, hS⟩ := (h1.insert 0).exists_finset
  refine ⟨∑ α ∈ S, MvPolynomial.monomial α (f.coeff α), ?_, fun α => ?_⟩ <;>
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  · simp [hS]
  · split_ifs with hα
    · simpa using hε.le
    · rw [zero_sub, v.map_neg]
      exact not_not.1 fun h => hα ((hS α).2 (.inr h))

theorem exists_evaluation {L R : Type} [NormedField L] [CompleteSpace L] [IsUltrametricDist L] [CommRing R]
    {ι : Qbar →+* L} (hι : ∀ c, ‖ι c‖ = v c) (T : R →+* MvPowerSeries (Fin d) Qbar) {r : ℝ}
    (hT : ∀ b, Tendsto (fun α => v ((T b).coeff α) * r ^ α.degree) cofinite (𝓝 0)) {h : Fin d → Qbar}
    (hh : ∀ i, v (h i) ≤ r) : ∃ φ : R →+* L,
      (∀ b (Q : MvPolynomial (Fin d) Qbar), T b = Q → φ b = ι (Q.eval h)) ∧
      ∀ b ε, (∀ α, v ((T b).coeff α) * r ^ α.degree ≤ ε) → ‖φ b‖ ≤ ε := by
  let t (b : R) (α : Fin d →₀ ℕ) : L := ι ((T b).coeff α * ∏ i, h i ^ α i)
  have h1 (b α) : ‖t b α‖ ≤ v ((T b).coeff α) * r ^ α.degree := by
    rw [hι, map_mul, map_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [map_pow]
    gcongr
    exact hh _
  have h2 (b) : Summable (t b) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (h1 b) (hT b))
  have h3 (b) (Q : MvPolynomial (Fin d) Qbar) (hQ : T b = Q) : ∑' α, t b α = ι (Q.eval h) := by
    rw [tsum_eq_sum (s := Q.support), MvPolynomial.eval_eq', map_sum]
    · simp only [t, hQ, MvPolynomial.coeff_coe]
    · intro α hα
      simp only [t, hQ, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hα, zero_mul, map_zero]
  have : NonarchimedeanRing L := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  refine ⟨⟨⟨⟨fun b => ∑' α, t b α, by simpa using h3 1 1 (by simp)⟩, fun a b => ?_⟩,
    by simpa using h3 0 0 (by simp), fun a b => ?_⟩, h3,
    fun b ε hε => IsUltrametricDist.norm_tsum_le_of_forall_le fun α => (h1 b α).trans (hε α)⟩
  · dsimp only
    rw [(h2 a).tsum_mul_tsum_eq_tsum_sum_antidiagonal (h2 b) ((h2 a).mul_of_nonarchimedean (h2 b))]
    refine tsum_congr fun α => ?_
    simp only [t, map_mul T, MvPowerSeries.coeff_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 hβ, Finsupp.add_apply, pow_add,
      Finset.prod_mul_distrib, map_mul]
    ring
  · dsimp only
    rw [← (h2 a).tsum_add (h2 b)]
    simp only [t, map_add, add_mul]

variable {W : Type} [Field W] [Algebra Qbar W] (C : Coordinates W d)

theorem exists_taylorAt (z : Point W) (S : Subalgebra Qbar W) (h : ∀ (b : S) α, taylorCoeff C α b.1 ∈ z.ring) :
    ∃ T : S →ₐ[Qbar] MvPowerSeries (Fin d) Qbar, ∀ b α, (T b).coeff α = z (taylorCoeff C α b.1) := by
  simp only [← coeff_taylor] at h ⊢
  obtain ⟨T, hT⟩ : ∃ T : S → MvPowerSeries (Fin d) Qbar, ∀ b α, (T b).coeff α = z ((taylor C b.1).coeff α) :=
    ⟨fun b α => z ((taylor C b.1).coeff α), fun _ _ => rfl⟩
  refine ⟨AlgHom.ofLinearMap ⟨⟨T, fun a b => ?_⟩, fun c b => ?_⟩ ?_ fun a b => ?_, hT⟩ <;> ext α
  · simp only [hT, map_add, Subalgebra.coe_add, z.value_add (h a α) (h b α)]
  · simp [hT]
  · simp [hT, MvPowerSeries.coeff_one, apply_ite z.value]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, hT, Subalgebra.coe_mul, map_mul, MvPowerSeries.coeff_mul]
    rw [z.value_sum _ fun _ _ => mul_mem (h a _) (h b _)]
    exact Finset.sum_congr rfl fun _ _ => z.value_mul (h a _) (h b _)

def away {x : Fin d → W} {Δ : W} (h : Δ ∈ regular x) : Subalgebra Qbar W where
  carrier := {b | ∃ k, Δ ^ k * b ∈ regular x}
  mul_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hk hl⟩
  add_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, by
    convert add_mem (mul_mem hk (pow_mem h l)) (mul_mem hl (pow_mem h k)) using 1; ring⟩
  algebraMap_mem' c := ⟨0, by simp⟩

variable [Algebra.EssFiniteType Qbar W]

theorem exists_sheet_idempotent (hv : IsAbove v ℓ) {z : Point W} (hx : ∀ i, C.x i ∈ z.ring) {Δ G : W}
    (hΔ : InDifferent C.x Δ) (hzΔ : z Δ ≠ 0) {r η ε : ℝ} {t : Qbar} (ht : t ≠ 0) (htr : v t < r)
    (h : ∀ b k, Δ ^ k * b ∈ regular C.x → HasRadius C (v ∘ z) r b) (hG : G ∈ regular C.x)
    (hη : ∀ α, v (z (taylorCoeff C α G)) * r ^ α.degree ≤ η) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ e ∈ regular C.x, (∀ δ ∈ traceDual C.x, z (trace C.x (e * δ)) = z δ) ∧
      ∀ z', Near v C.x (fun i => z (C.x i)) (v t) z' → v (z' e) ≤ ε ∨ v (z' e) ≤ 1 ∧ v (z' G) ≤ η := by
  obtain ⟨n, f, g, hfg⟩ := Different.exists_isDiagonal hΔ
  obtain ⟨L, _, _, _, ι, hι⟩ := exists_completion hv.isNonarchimedean
  have hΔ0 := z.ne_zero_of_value_ne_zero hzΔ
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra Qbar W, ∀ b, b ∈ S ↔ ∃ k, Δ ^ k * b ∈ regular C.x :=
    ⟨away hfg.mem, fun _ => Iff.rfl⟩
  have hle : regular C.x ≤ S := fun b hb => (hS b).2 ⟨0, by simpa⟩
  let inc := Subalgebra.inclusion hle
  obtain ⟨T, hT⟩ := exists_taylorAt C z S fun b α => by
    obtain ⟨k, hk⟩ := (hS b).1 b.2
    simpa [hΔ0] using z.div_mem (g := Δ ^ (k + 2 * α.degree))
      (Different.regular_le hx (hΔ.pow_mul_taylorCoeff_mem C hk α)) (by simp [hzΔ])
  have hconv (b : S) : Tendsto (fun α => v ((T b).coeff α) * v t ^ α.degree) cofinite (𝓝 0) := by
    obtain ⟨k, hk⟩ := (hS b).1 b.2
    obtain ⟨M, hM⟩ := h b k hk
    simp only [hT]
    exact tendsto_of_bounded (v.nonneg t) htr hM
  let X (i) : regular C.x := ⟨C.x i, Different.x_mem_regular i⟩ - algebraMap Qbar _ (z (C.x i))
  have hTQ (Q : MvPolynomial (Fin d) Qbar) : T (inc (Q.aeval X)) = Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes, MvPolynomial.coe_C]; rfl
    | add P Q hP hQ => simp only [map_add, hP, hQ, MvPolynomial.coe_add]
    | mul_X Q i hQ =>
      simp only [map_mul, hQ, MvPolynomial.coe_mul, MvPolynomial.aeval_X, MvPolynomial.coe_X]
      congr 1
      ext α
      simp only [X, map_sub, AlgHom.commutes, hT, ← coeff_taylor]
      change z ((taylor C (C.x i)).coeff α) - (MvPowerSeries.C (z (C.x i))).coeff α = _
      simp only [taylor_x, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
      split_ifs with h0 h1
      · simpa using h1.symm.trans h0
      all_goals simp
  have hpoly (b : regular C.x) : b.1 ∈ Algebra.adjoin Qbar (Set.range C.x) ↔
      ∃ Q : MvPolynomial (Fin d) Qbar, Q.aeval X = b := by
    rw [← adjoin_rescale C.x (fun i => z (C.x i)) one_ne_zero, Different.mem_adjoin_iff]
    refine exists_congr fun Q => ?_
    rw [Subtype.ext_iff, ← Subalgebra.val_apply _ (Q.aeval X), MvPolynomial.comp_aeval_apply]
    simp [X]
  obtain ⟨M, hM0, hM⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun k =>
    eventually_bound C hv (fun i => z (C.x i)) ht (hfg.right k))).exists
  let Δ' : S := ⟨Δ⁻¹, (hS _).2 ⟨1, by simp [hΔ0]⟩⟩
  choose Q hQ0 hQ using fun k => exists_truncation (div_pos hε hM0) (hconv (inc ⟨f k, hfg.left k⟩ * Δ'))
  let e : regular C.x := ∑ k, (Q k).aeval X * ⟨g k, hfg.right k⟩
  refine ⟨e, e.2, fun δ hδ => ?_, fun z' hz' => ?_⟩
  · simp only [e, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    refine hfg.value_trace hx hzΔ (fun k => (hpoly _).2 ⟨_, rfl⟩) (fun k => ?_) hδ
    have h1 := hQ0 k
    rw [← MvPolynomial.coeff_coe, ← hTQ, hT, hT, taylorCoeff_zero, taylorCoeff_zero] at h1
    rw [← z.value_div (Different.regular_le hx (hfg.left k)) hzΔ, div_eq_mul_inv]
    exact h1
  obtain ⟨φ, hφQ, hφ⟩ := exists_evaluation hι T.toRingHom hconv fun i => (hz' i).2
  let ev := z'.eval _ (Different.regular_le fun i => (hz' i).1)
  let ψ := ι.comp ev.toRingHom
  have hψ (b : regular C.x) : v (z' b) = ‖ψ b‖ := (hι _).symm
  have hφψ (Q : MvPolynomial (Fin d) Qbar) : φ (inc (Q.aeval X)) = ψ (Q.aeval X) := by
    refine (hφQ _ Q (hTQ Q)).trans (congrArg ι (?_ : _ = ev (Q.aeval X)))
    simp only [MvPolynomial.comp_aeval_apply, X, map_sub, AlgHom.commutes]
    rfl
  clear_value ψ
  have hinv : φ (inc ⟨Δ, hfg.mem⟩) * φ Δ' = 1 := by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (mul_inv_cancel₀ hΔ0))
  have herr : ‖ψ e - (∑ k, φ (inc ⟨f k, hfg.left k⟩) * ψ ⟨g k, hfg.right k⟩) * φ Δ'‖ ≤ ε := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun k _ => ?_
    rw [map_mul, mul_right_comm, ← sub_mul, ← hφψ, ← map_mul, ← map_sub, norm_mul, ← hψ,
      ← div_mul_cancel₀ ε hM0.ne']
    refine mul_le_mul (hφ _ _ fun α => ?_) (hM k z' hz') (v.nonneg _) (div_pos hε hM0).le
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hTQ, MvPolynomial.coeff_coe] using hQ k α
  by_cases hE : ∑ k, φ (inc ⟨f k, hfg.left k⟩) * ψ ⟨g k, hfg.right k⟩ = 0
  · rw [hE, zero_mul, sub_zero, ← hψ] at herr
    exact .inl herr
  have heq (b) : ψ b = φ (inc b) := sub_eq_zero.1 ((mul_eq_zero.1 (hfg.mul_sub (φ.comp inc.toRingHom) ψ
    (fun b hb => by obtain ⟨Q, rfl⟩ := (hpoly b).1 hb; exact hφψ Q) b)).resolve_left
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hinv) hE))
  have hsum : ∑ k, φ (inc ⟨f k, hfg.left k⟩) * ψ ⟨g k, hfg.right k⟩ = φ (inc ⟨Δ, hfg.mem⟩) := by
    simp only [← heq, ← map_mul ψ, ← map_sum ψ]
    exact congrArg ψ (Subtype.ext (by push_cast; exact hfg.sum_eq))
  rw [hsum, hinv] at herr
  refine .inr ⟨?_, ?_⟩
  · rw [hψ, ← sub_add_cancel (ψ e) 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (herr.trans hε₁) norm_one.le)
  · rw [hψ ⟨G, hG⟩, heq]
    refine hφ _ _ fun α => le_trans ?_ (hη α)
    exact mul_le_mul (congrArg v (hT _ α)).le (by gcongr) (by positivity) (v.nonneg _)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.MeanValue
