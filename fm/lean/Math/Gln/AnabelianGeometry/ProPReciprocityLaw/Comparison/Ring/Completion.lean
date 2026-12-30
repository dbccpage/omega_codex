import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Gauss

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
open UniformSpace Topology

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (S : LocalData K)

def B : Type := Completion S.Alg

instance instNormedCommRingB : NormedCommRing S.B := inferInstanceAs (NormedCommRing (Completion S.Alg))

instance instNormedAlgebraSubtypePadicComplexMemIntermediateFieldPadicB : NormedAlgebra K S.B := inferInstanceAs (NormedAlgebra K (Completion S.Alg))

instance instCompleteSpaceB : CompleteSpace S.B := inferInstanceAs (CompleteSpace (Completion S.Alg))

def of : S.Alg →ₐ[K] S.B := ⟨Completion.coeRingHom (α := S.Alg), fun _ => rfl⟩

@[simp] theorem norm_of (d : S.Alg) : ‖S.of d‖ = ‖d‖ := Completion.norm_coe d

theorem denseRange_of : DenseRange S.of := Completion.denseRange_coe (α := S.Alg)

instance instNormOneClassB : NormOneClass S.B := ⟨by rw [← map_one S.of, norm_of, norm_one]⟩

instance instIsUltrametricDistB : IsUltrametricDist S.B := .isUltrametricDist_of_forall_norm_add_le_max_norm <|
  S.denseRange_of.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun a b => by
    simpa only [← map_add, norm_of] using IsUltrametricDist.norm_add_le_max a b

theorem exists_extension {R : Type} [NormedCommRing R] [CompleteSpace R] [Algebra K R]
    (F : S.Alg →ₐ[K] R) (h : ∀ d, ‖F d‖ ≤ ‖d‖) :
    ∃ G : S.B →ₐ[K] R, (∀ d, G (S.of d) = F d) ∧ Continuous G ∧ ∀ b, ‖G b‖ ≤ ‖b‖ := by
  have hF : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 (by simpa using h)
  obtain ⟨G, e, hG⟩ : ∃ G : S.B →+* R, (∀ d, G (S.of d) = F d) ∧ Continuous G :=
    ⟨Completion.extensionHom F.toRingHom hF, Completion.extensionHom_coe F.toRingHom hF,
      Completion.continuous_extension (α := S.Alg) (f := F)⟩
  refine ⟨⟨G, fun c => ?_⟩, e, hG, fun b => show ‖G b‖ ≤ ‖b‖ from
    S.denseRange_of.induction_on b (isClosed_le hG.norm continuous_norm) fun d => ?_⟩
  · rw [← S.of.commutes, ← F.commutes]; exact e _
  · rw [e, norm_of]; exact h d

theorem exists_θ : ∃ θ : S.B →ₐ[K] ℂ_[p],
    (∀ d, θ (S.of d) = S.ghost 1 d) ∧ Continuous θ ∧ ∀ b, ‖θ b‖ ≤ ‖b‖ :=
  S.exists_extension _ (norm_ghost_le_norm le_rfl)

def θ : S.B →ₐ[K] ℂ_[p] := S.exists_θ.choose

@[simp] theorem θ_of (d : S.Alg) : S.θ (S.of d) = S.ghost 1 d := S.exists_θ.choose_spec.1 d

theorem continuous_θ : Continuous S.θ := S.exists_θ.choose_spec.2.1

theorem norm_θ (b : S.B) : ‖S.θ b‖ ≤ ‖b‖ := S.exists_θ.choose_spec.2.2 b

def A : Subring S.B := (S.integral.map S.of.toRingHom).topologicalClosure

theorem isClosed_A : IsClosed (S.A : Set S.B) := isClosed_closure

def u : S.B := S.of S.param

@[simp] theorem θ_u : S.θ S.u = 0 := by rw [u, θ_of, ghost_param]

theorem mul_le_of_rescale {x y : ℝ} (hy : 0 ≤ y) (h : ∀ c : K, ‖c‖ * y < 1 → ‖c‖ * x ≤ 1) :
    ‖S.π‖ * x ≤ y := by
  by_contra! hlt
  have hπ := S.norm_pos
  obtain ⟨n, h₁, h₂⟩ := exists_mem_Ioc_zpow (pos_of_mul_pos_right (hy.trans_lt hlt) hπ.le)
    ((one_lt_inv₀ hπ).2 S.norm_lt_one)
  have := h (S.π ^ n)
  rw [zpow_add_one₀ (by positivity), le_mul_inv_iff₀' hπ] at h₂
  rw [norm_zpow, ← lt_div_iff₀' (by positivity), ← le_div_iff₀' (by positivity), one_div,
    ← inv_zpow] at this
  exact h₁.not_ge (this (hlt.trans_le h₂))

theorem exists_near (b : S.B) : ∃ d, ‖S.of d - b‖ < 1 := by
  simpa only [dist_eq_norm'] using S.denseRange_of.exists_dist_lt b one_pos

variable {S} {a b : S.B} {d : S.Alg} {n : ℕ}

theorem Integral.mem (hd : S.Integral d) : S.of d ∈ S.A := subset_closure ⟨d, hd, rfl⟩

@[elab_as_elim] theorem closure_induction {P : S.B → Prop} (ha : a ∈ S.A) (closed : IsClosed {b | P b})
    (h : ∀ d, S.Integral d → P (S.of d)) : P a :=
  closure_minimal (s := S.of '' S.integral) (t := {b | P b}) (Set.image_subset_iff.2 h) closed ha

theorem norm_le_of_mem (ha : a ∈ S.A) : ‖a‖ ≤ max ‖S.π‖ ‖S.θ a‖ :=
  closure_induction ha (isClosed_le continuous_norm (continuous_const.max S.continuous_θ.norm))
    fun d hd => by rw [norm_of, θ_of]; exact norm_le_max hd.mem_inf

theorem norm_le_one_of_mem (ha : a ∈ S.A) : ‖a‖ ≤ 1 :=
  closure_induction ha (isClosed_le continuous_norm continuous_const)
    fun d hd => by rw [norm_of]; exact (bounded_one hd.mem_inf).norm_le

theorem norm_sub_le_of_θ (ha : a ∈ S.A) (hb : b ∈ S.A) (h : ‖S.θ a - S.θ b‖ ≤ ‖S.π‖) :
    ‖a - b‖ ≤ ‖S.π‖ :=
  (norm_le_of_mem (sub_mem ha hb)).trans (max_le le_rfl (by rwa [map_sub]))

theorem norm_le_one_of_near (hd : S.π ^ n • d ∈ S.inf) : ‖S.of d - S.u ^ n * b‖ < 1 → ‖b‖ ≤ 1 := by
  refine S.denseRange_of.induction_on b (isClosed_imp (isOpen_lt (by fun_prop) continuous_const)
    (isClosed_le continuous_norm continuous_const)) fun a => ?_
  rw [u, ← map_pow, ← map_mul, ← map_sub, norm_of, norm_of]
  exact norm_quotient_le hd

variable (S) in
theorem isClosedEmbedding_mul (n : ℕ) : IsClosedEmbedding (S.u ^ n * ·) := by
  refine (AddMonoidHomClass.antilipschitz_of_bound (AddMonoidHom.mulLeft (S.u ^ n)) (K := ‖S.π‖₊⁻¹)
    fun b => ?_).isClosedEmbedding (uniformContinuous_addMonoidHom_of_continuous (continuous_const_mul _))
  refine (le_inv_mul_iff₀ S.norm_pos).2 (S.mul_le_of_rescale (norm_nonneg _) fun c hc => ?_)
  rw [← norm_smul]
  refine norm_le_one_of_near (pow_smul_mem n (zero_mem _)) ?_
  rwa [map_zero, zero_sub, norm_neg, mul_smul_comm, norm_smul]

theorem cancel (n : ℕ) (h : S.u ^ n * a = S.u ^ n * b) : a = b := (S.isClosedEmbedding_mul n).injective h

variable (S) in
theorem isClosed_dvd (n : ℕ) : IsClosed {b | S.u ^ n ∣ b} := by
  simpa only [Set.range, dvd_def, eq_comm] using (S.isClosedEmbedding_mul n).isClosed_range

theorem θ_eq_zero : S.θ b = 0 ↔ S.u ∣ b := by
  refine ⟨fun h => ?_, by rintro ⟨a, rfl⟩; rw [map_mul, θ_u, zero_mul]⟩
  rw [← pow_one S.u]
  refine (S.isClosed_dvd 1).closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  obtain ⟨c, hc, hlt⟩ := NormedField.exists_norm_lt K hδ
  obtain ⟨d, hd⟩ := S.exists_near (c⁻¹ • b)
  have := (S.norm_θ _).trans hd.le
  rw [map_sub, map_smul, h, smul_zero, sub_zero, θ_of] at this
  obtain ⟨a, ha⟩ := exists_sub_param_mul_mem this
  have := norm_sub_le_of ((S.norm_of _).trans_le (bounded_one ha).norm_le) hd.le
  rw [map_sub, map_mul, sub_sub_sub_cancel_left, ← u] at this
  refine ⟨_, dvd_mul_right _ (c • S.of a), ?_⟩
  rw [dist_eq_norm, pow_one, mul_smul_comm, ← smul_inv_smul₀ (norm_pos_iff.1 hc) b, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_right hc.le this).trans_lt hlt

theorem eq_zero_of_forall_dvd (h : ∀ n, S.u ^ n ∣ b) : b = 0 := by
  refine norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (S.mul_le_of_rescale le_rfl fun c _ => ?_)
    S.norm_pos)
  obtain ⟨d, hd⟩ := S.exists_near (c • b)
  obtain ⟨n, hn⟩ := S.exists_pow_smul_mem d
  obtain ⟨a, ha⟩ := dvd_smul_of_dvd c (h n)
  rw [ha] at hd
  rw [← norm_smul, ha]
  exact norm_mul_le_of ((unitBall S.B).pow_mem ((S.norm_of _).trans_le norm_param_le) n)
    (norm_le_one_of_near hn hd)

theorem pow_dvd_of_leading {m : ℕ} (h : ∀ n < m, ∀ a, b = S.u ^ n * a → S.θ a = 0) : S.u ^ m ∣ b := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih fun n hn => h n (by omega)
    rw [ha, pow_succ]
    exact mul_dvd_mul_left _ (θ_eq_zero.1 (h m (by omega) a ha))

theorem eq_zero_of_leading (h : ∀ n a, b = S.u ^ n * a → S.θ a = 0) : b = 0 :=
  eq_zero_of_forall_dvd fun _ => pow_dvd_of_leading fun n _ => h n

instance instNoZeroDivisorsB : NoZeroDivisors S.B where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    refine or_iff_not_imp_left.2 fun ha => eq_zero_of_leading fun n b' hb => by_contra fun hb' =>
      ha (eq_zero_of_leading fun m a' ha' => eq_zero_of_ne_zero_of_mul_right_eq_zero hb' ?_)
    rw [ha', hb] at h
    rw [← map_mul, show a' * b' = 0 from cancel (m + n) (by linear_combination h), map_zero]

end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
