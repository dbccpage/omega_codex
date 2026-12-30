import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.SheetIdempotent
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Tame

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter Topology
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω] [IsAlgClosure W Ω]
  [Algebra.EssFiniteType Qbar W]
variable (C : Coordinates W d)

theorem MeanValue.eval_le (hv : IsNonarchimedean v) {Q : MvPolynomial (Fin d) Qbar} {a : Fin d → Qbar} {R : ℝ}
    {n : ℕ} (hQ : ∀ α, v (Q.coeff α) ≤ 1) (hn : Q.totalDegree ≤ n) (hR : 1 ≤ R) (ha : ∀ i, v (a i) ≤ R) :
    v (Q.eval a) ≤ R ^ n := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_induction _ (v · ≤ R ^ n) (fun _ _ h h' => (hv _ _).trans (max_le h h'))
    (by rw [map_zero]; positivity) fun α hα => ?_
  refine le_trans ?_ (pow_le_pow_right₀ hR ((MeanValue.sum_le_totalDegree hα).trans hn))
  rw [map_mul, map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_of_le_one_left (by positivity) (hQ α)).trans ?_
  simp only [map_pow]
  gcongr
  exact ha _

theorem MeanValue.eventually_residue_le (hv : IsAbove v ℓ) {z : Point W} {R : ℝ} (hR : 1 ≤ R)
    (hz : InPolydisc v C.x R z) {t π : Qbar} (ht : t ≠ 0) (ht₁ : v t ≤ 1) (hπ : v π < 1) {b : Ω}
    (hb : b ∈ regular (algebraMap W Ω ∘ C.x))
    (h : ∀ z', MeanValue.Near v (algebraMap W Ω ∘ C.x) (fun i => z (C.x i)) (v t) z' → v (z' b) ≤ 1) (j : ℕ) :
    ∀ᶠ ρ in traces v C.x Ω j, v π * v t ^ d * v (z (trace C.x (ρ b))) ≤ R ^ (2 * d + j) := by
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  have hx (i) := (hz i).1
  obtain ⟨C', hC', -⟩ := exists_coordinates_extend C Ω
  obtain ⟨X, hX, hmax⟩ := Set.exists_max_image (insert 1 (Set.range C.x)) (fun y => v (z y)) (Set.toFinite _)
    (Set.insert_nonempty _ _)
  have h₁ : 1 ≤ v (z X) := by simpa using hmax 1 (.inl rfl)
  have ha (i) := hmax _ (.inr ⟨i, rfl⟩)
  obtain ⟨hXR, hXA⟩ : v (z X) ≤ R ∧ X ∈ Algebra.adjoin Qbar (Set.range C.x) := by
    rcases hX with rfl | ⟨i, rfl⟩
    exacts [by simpa, ⟨(hz i).2, Algebra.subset_adjoin ⟨i, rfl⟩⟩]
  have h1 := MeanValue.exists_eq_of_near C' hv (X := algebraMap W Ω X) (b := b) ht ht₁ hπ
    (by rcases hX with rfl | ⟨i, rfl⟩; exacts [.inl (by simp), .inr ⟨i, by simp [hC'], rfl⟩]) h₁ ha
  rw [hC'] at h1
  obtain ⟨m, n, s₀, s, hs₀, hdeg, hs, heq⟩ := h1 hb h
  filter_upwards [mem_inf_of_left (Different.eventually_bounded hs₀),
    mem_inf_of_right (Different.eventually_ofDegree (s := s₀) one_pos (by rwa [pow_one]) j),
    mem_inf_of_left (eventually_mem_traceDual C hv hb),
    mem_inf_of_left (eventually_all.2 fun i => eventually_mem_traceDual C hv (hs i))] with ρ h2 ⟨Q, hQ, h3⟩ h4 h5
  obtain ⟨Q', hQ', h6⟩ := (mem_polynomials_iff hv).1 h2
  obtain rfl : Q' = Q := algebraicIndependent C (h6.trans h3.symm)
  have key {a : W} {s : Ω} (ha : a ∈ Algebra.adjoin Qbar (Set.range C.x)) (hs : ρ s ∈ traceDual C.x) :
      trace C.x (ρ (algebraMap W Ω a * s)) ∈ z.ring ∧
        z (trace C.x (ρ (algebraMap W Ω a * s))) = z a * z (trace C.x (ρ s)) := by
    have h1 := Different.regular_le hx (Different.adjoin_le_regular ha)
    have h2 := Different.regular_le hx (Different.adjoin_le_regular (Different.traceDual_iff.1 hs 1 (one_mem _)))
    rw [one_mul] at h2
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, Different.trace_polynomial_mul ha]
    exact ⟨mul_mem h1 h2, z.value_mul h1 h2⟩
  have h7 (i) := key (sub_mem (Algebra.subset_adjoin (Set.mem_range_self i))
    (Subalgebra.algebraMap_mem _ (z (C.x i)))) (h5 i)
  have h8 := (key (Subalgebra.smul_mem _ (pow_mem hXA n) (π * (t / z X ^ 2) ^ d * z X ^ m)) h4).2
  simp only [z.value_sub (hx _) (z.algebraMap_mem _), z.value_algebraMap, sub_self, zero_mul, map_sub,
    ← IsScalarTower.algebraMap_apply] at h7
  simp only [Function.comp_apply] at heq
  rw [z.value_smul, Algebra.smul_def, map_mul (algebraMap W Ω), map_pow (algebraMap W Ω),
    ← IsScalarTower.algebraMap_apply, heq, map_add, map_add, map_sum, map_sum, ← h3,
    z.value_add (z.aeval_mem hx _) (sum_mem fun i _ => (h7 i).1), z.value_sum _ fun i _ => (h7 i).1,
    Finset.sum_eq_zero fun i _ => (h7 i).2, add_zero, z.value_aeval hx, z.value_pow] at h8
  have h9 := MeanValue.eval_le hv.isNonarchimedean hQ' hQ h₁ ha
  simp only [h8, map_mul, map_pow, map_div₀, Nat.div_one, div_pow] at h9
  refine le_trans ?_ (pow_le_pow_left₀ (v.nonneg _) hXR _)
  generalize v (z X) = A at h9 h₁
  have hA : 0 < A := one_pos.trans_le h₁
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right h9
    (show 0 ≤ (A ^ 2) ^ d / A ^ (n + m) by positivity)).trans_eq ?_) <;> field_simp <;> ring

theorem eventually_value_le (hv : IsAbove v ℓ) {z : Point W} {R r η c : ℝ} (hR : 1 ≤ R)
    (hz : InPolydisc v C.x R z) {Δ : W} (hΔ : InDifferent C.x Δ) (hzΔ : z Δ ≠ 0) (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ b k, Δ ^ k * b ∈ regular C.x → HasRadius C (v ∘ z) r b) {G : W} (hG : G ∈ regular C.x)
    {u : Ω} {m j : ℕ} (hm : 0 < m) (hu : u ^ m = algebraMap W Ω G) (hη : 0 ≤ η)
    (hGη : ∀ α, v (z (taylorCoeff C α G)) * r ^ α.degree ≤ η ^ m) (hc : R ^ (2 * d + j) * η < c * r ^ d) :
    ∀ᶠ ρ in traces v C.x Ω j, v (z (ρ u)) ≤ c := by
  have hRp : 0 < R ^ (2 * d + j) := by positivity
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := (((((by fun_prop : Continuous fun θ : ℝ => c * (θ * (θ * r) ^ d)).tendsto' 1 _
    (by simp)).eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨π, hθπ, hπ⟩ := hv.exists_btwn hθ0.le hθ1
  obtain ⟨t, hθt, htr⟩ := hv.exists_btwn (mul_pos hθ0 hr).le (mul_lt_of_lt_one_left hr hθ1)
  obtain ⟨κ, hηκ, hκ⟩ := hv.exists_btwn hη ((lt_div_iff₀' hRp).2 hθ)
  have ht : t ≠ 0 := v.pos_iff.1 ((mul_pos hθ0 hr).trans hθt)
  have hκ0 := hη.trans_lt hηκ
  have hureg : u ∈ regular (algebraMap W Ω ∘ C.x) :=
    IsIntegral.of_pow hm (by rw [hu]; exact Different.map_mem_regular Ω hG)
  obtain ⟨C', hC', -⟩ := exists_coordinates_extend C Ω
  obtain ⟨M, hκM, hM⟩ := ((eventually_ge_atTop (v κ)).and
    (MeanValue.eventually_bound C' hv (fun i => z (C.x i)) ht (hC' ▸ hureg))).exists
  have hM0 := hκ0.trans_le hκM
  obtain ⟨e, he, hres, hsheet⟩ := MeanValue.exists_sheet_idempotent C hv (fun i => (hz i).1) hΔ hzΔ ht htr h hG
    hGη (div_pos hκ0 hM0) ((div_le_one hM0).2 hκM)
  have he' := Different.map_mem_regular Ω he
  have h1 := MeanValue.eventually_residue_le C hv hR hz ht (htr.le.trans hr₁) hπ
    (Subalgebra.smul_mem _ (mul_mem he' hureg) κ⁻¹) (fun z' hz' => by
      have hle := Different.regular_le fun i => (hz' i).1
      rw [z'.value_smul, z'.value_mul (hle he') (hle hureg), map_mul, map_inv₀, inv_mul_le_one₀ hκ0, map_mul]
      have h2 := hsheet (z'.comap (IsScalarTower.toAlgHom Qbar W Ω)) fun i => by simpa using hz' i
      simp only [Point.value_comap, IsScalarTower.coe_toAlgHom', ← hu, z'.value_pow, map_pow] at h2
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact (mul_le_mul_of_nonneg_left (hM z' (hC' ▸ hz')) (v.nonneg _)).trans ((le_div_iff₀ hM0).1 h2)
      · exact (mul_le_of_le_one_left (v.nonneg _) h2).trans ((le_of_pow_le_pow_left₀ hm.ne' hη h3).trans hηκ.le)) j
  filter_upwards [h1, mem_inf_of_left (eventually_mem_traceDual C hv hureg)] with ρ h2 h3
  rw [ρ.map_smul_of_tower, map_smul, ← Algebra.smul_def, map_smul, smul_eq_mul, z.value_smul, hres _ h3, map_mul,
    map_inv₀, mul_left_comm, inv_mul_le_iff₀ hκ0] at h2
  refine le_of_mul_le_mul_right (le_trans ?_ (h2.trans ((lt_div_iff₀ hRp).1 hκ).le)) (by positivity)
  rw [mul_comm]
  gcongr

theorem traceBound_of_radius (hv : IsAbove v ℓ) {r R : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ w, IsGauss v C.x w → ∀ b, HasRadius C w r b) (hR : 1 < R * r ^ d) :
    TraceBound v C.x Ω R := by
  obtain ⟨Q, hQ, hΔ⟩ : ∃ Q : MvPolynomial (Fin d) Qbar, ⨆ α, v (Q.coeff α) = 1 ∧
      InDifferent C.x (MvPolynomial.aeval C.x Q) := by
    obtain ⟨Q, hQ, hΔ⟩ := exists_inDifferent C
    obtain ⟨α, hα, hmax⟩ := Q.support.exists_max_image (fun α => v (Q.coeff α))
      (MvPolynomial.support_nonempty.2 hQ)
    rw [MvPolynomial.mem_support_iff] at hα
    refine ⟨.C (Q.coeff α)⁻¹ * Q, IsGreatest.csSup_eq ⟨⟨α, by simp [hα]⟩, ?_⟩, ?_⟩
    · rintro _ ⟨β, rfl⟩
      simp only [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (v.pos hα)]
      by_cases hβ : Q.coeff β = 0
      exacts [by simp [hβ], hmax β (by simpa)]
    · rw [map_mul, MvPolynomial.aeval_C]
      exact hΔ.mul C (Subalgebra.algebraMap_mem _ _)
  intro j
  obtain ⟨m, hm⟩ := (mem_regular_iff C).1 (hΔ.mem_regular C)
  obtain ⟨S, hS, hnorm⟩ := exists_denominatorInv_points C hv (m + (j + 1)) Q
  have h1 : ∀ z ∈ S, ∀ᶠ ρ in traces v C.x Ω j, v (z (ρ 1)) ≤ R := fun z hz => by
    obtain ⟨hz, hzΔ⟩ := hS z hz
    rw [hQ] at hzΔ
    have h0 := v.pos_iff.1 (one_pos.trans_eq hzΔ.symm)
    refine eventually_value_le C hv le_rfl hz hΔ h0 hr hr₁ (fun b k hb => ?_) (one_mem _) one_pos (by simp)
      zero_le_one (fun α => ?_) (by simpa)
    · simpa [hzΔ] using hasRadius_point C hv hr h hΔ (fun w hw => ((hw.apply_aeval Q).trans hQ).le) hz h0 hb
    · rw [← coeff_taylor, map_one, MvPowerSeries.coeff_one]
      split_ifs with hα <;> simp [hα]
  filter_upwards [(eventually_all_finset S).2 h1, mem_inf_of_right (eventually_poleLE (Ω := Ω) C j),
    mem_inf_of_left (eventually_mem_traceDual (Ω := Ω) C hv (one_mem _))] with ρ h2 h3 h4 w hw
  have h5 := hnorm _ (h3 m _ hm (hΔ.mul_mem C h4)) R (fun z hz => by
    obtain ⟨hx, hzΔ⟩ := hS z hz
    rw [hQ] at hzΔ
    have h0 := v.pos_iff.1 (one_pos.trans_eq hzΔ.symm)
    have h6 := z.value_div (Different.regular_le (fun i => (hx i).1) (hΔ.mul_mem C h4)) h0
    rw [mul_div_cancel_left₀ _ (z.ne_zero_of_value_ne_zero h0)] at h6
    simpa [h6, hzΔ] using h2 z hz) w hw
  rwa [map_mul, hw.apply_aeval, hQ, one_mul] at h5

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
