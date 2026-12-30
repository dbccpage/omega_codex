import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.DerivationTwist

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

section vnorm

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g n : ℕ} {r : ℝ}

theorem vectorGaussNorm_nonneg₃ (w : Fin n → MvPowerSeries (Fin g) C') : 0 ≤ vectorGaussNorm r w :=
  Real.iSup_nonneg fun _ => polyradiusGaussNorm_nonneg _ _

theorem polyradiusGaussNorm_le_vectorGaussNorm₃ (w : Fin n → MvPowerSeries (Fin g) C') (i : Fin n) :
    polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ vectorGaussNorm r w :=
  le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin g => r) (w i)) (Set.finite_range _).bddAbove i

theorem vectorGaussNorm_le_of_forall_le₃ {w : Fin n → MvPowerSeries (Fin g) C'} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, polyradiusGaussNorm (fun _ : Fin g => r) (w i) ≤ M) : vectorGaussNorm r w ≤ M :=
  Real.iSup_le h hM

theorem vectorGaussNorm_add_le_max₂ (hr : 0 < r) {v w : Fin n → MvPowerSeries (Fin g) C'}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r (v + w) ≤ max (vectorGaussNorm r v) (vectorGaussNorm r w) :=
  vectorGaussNorm_le_of_forall_le₃ (le_max_of_le_left (vectorGaussNorm_nonneg₃ v)) fun i =>
    (polyradiusGaussNorm_add_le_max (fun _ => hr) (hv i) (hw i)).trans
      (max_le_max (polyradiusGaussNorm_le_vectorGaussNorm₃ v i) (polyradiusGaussNorm_le_vectorGaussNorm₃ w i))

theorem vectorGaussNorm_C_smul (hr : 0 < r) (a : C') {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    vectorGaussNorm r ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) = ‖a‖ * vectorGaussNorm r w := by
  unfold vectorGaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [polyradiusGaussNorm_mul (fun _ => hr) (C_mem_tateAlgebraEqualRadius₂ a) (hw i), polyradiusGaussNorm_C]

theorem vectorGaussNorm_pos (hr : 0 < r) {w : Fin n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) (h0 : w ≠ 0) : 0 < vectorGaussNorm r w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push_neg at h; exact h0 (funext h)
  exact lt_of_lt_of_le (polyradiusGaussNorm_pos (fun _ => hr) (hw i) hi) (polyradiusGaussNorm_le_vectorGaussNorm₃ w i)

end vnorm

set_option maxHeartbeats 2000000 in
theorem actionShiftNormBound_thm : actionShiftNormBound := by
  intro p C' _ _ g G _ _ actC act d hbase hStar B hSB hm x la' hla hgr σ
  obtain ⟨hpP, -, halg, hchar, hpn, -, -, -⟩ := hbase
  haveI := halg
  haveI := hchar
  obtain ⟨hiso, -, hsemi, -, -, hactr, hder⟩ := hStar
  have hp0 : 0 < p := hpP.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hL0 : 0 < ‖la'‖ := lt_trans (by exact_mod_cast hp0) hla
  have hsq1 : 1 < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hp1
  obtain ⟨s2, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (p : C') two_pos
  have hs2n : ‖s2‖ = (Real.sqrt p)⁻¹ := by
    have h2 : ‖s2‖ ^ 2 = (p : ℝ)⁻¹ := by rw [← norm_pow, hs2, hpn]
    rw [← Real.sqrt_inv, ← h2, Real.sqrt_sq (norm_nonneg _)]
  set r := ‖s2‖ with hrdef
  have hr : r ∈ admissibleNormRadii C' p :=
    ⟨by rw [rpow_neg_half_eq_inv_sqrt hp0, hs2n], by rw [hs2n]; exact inv_lt_one_of_one_lt₀ hsq1, s2, rfl⟩
  have hr0 : 0 < r := admissible_radius_pos hr hp0
  obtain ⟨s0, hs0, K0, hK0⟩ := hgr r hr
  have hv1 : ‖B.v σ‖ = 1 := by
    have h := hSB.2.2 σ
    have hp' : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have : B.v σ = 1 + (B.v σ - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one]
    exact max_eq_left (by linarith)
  have hv0 : B.v σ ≠ 0 := by rw [← norm_pos_iff, hv1]; exact one_pos
  set δ : C' := (B.v σ)⁻¹ * actC σ x - x with hδ
  have hshC : ∀ (a : C') w, w ∈ idempotentBundleSections (B.e r) r →
      shiftedConnection B x ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) =
        (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • shiftedConnection B x w := by
    intro a w hw
    unfold shiftedConnection
    rw [B.nabla_leibniz r hr _ (C_mem_tateAlgebraEqualRadius₂ a) w hw, MvPowerSeries.c_eq_algebraMap, Derivation.map_algebraMap,
      zero_smul, zero_add, smul_sub, smul_comm]
  have hshS : ∀ w, w ∈ idempotentBundleSections (B.e r) r → shiftedConnection B x w ∈ idempotentBundleSections (B.e r) r := fun w hw =>
    idempotentBundleSections_sub_mem (B.connectionMem r hr w hw) (idempotentBundleSections_C_smul_mem _ hw)
  set s' := max s0 0 with hs'
  have hs'0 : 0 ≤ s' := le_max_right _ _
  have hgrow : ∀ w ∈ idempotentBundleSections (B.e r) r, ∀ k,
      vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ |K0| * s' ^ k * vectorGaussNorm r w := by
    intro w hw k
    have hV0 := vectorGaussNorm_nonneg₃ (r := r) w
    rcases le_or_gt 0 s0 with hs00 | hs00
    · rw [hs', max_eq_left hs00]
      refine (hK0 w hw k).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K0) (pow_nonneg hs00 _)) hV0
    · have hV : vectorGaussNorm r w = 0 := by
        by_contra hne
        have hVp : 0 < vectorGaussNorm r w := lt_of_le_of_ne hV0 (Ne.symm hne)
        have h0 := hK0 w hw 0
        have h1 := hK0 w hw 1
        simp only [pow_zero, mul_one, pow_one, Function.iterate_zero_apply, Function.iterate_one] at h0 h1
        have hK1 : 1 ≤ K0 := by
          by_contra hc; push_neg at hc; nlinarith
        have h2 := vectorGaussNorm_nonneg₃ (r := r) (shiftedConnection B x w)
        nlinarith
      rw [hV, mul_zero]
      have := hK0 w hw k
      rw [hV, mul_zero] at this
      exact this
  let S : AddSubgroup (Fin B.n → MvPowerSeries (Fin g) C') :=
    { carrier := idempotentBundleSections (B.e r) r
      add_mem' := fun hv hw => idempotentBundleSections_add_mem hv hw
      zero_mem' := ⟨fun i => by simp, by simp⟩
      neg_mem' := fun {w} hw => by
        have := idempotentBundleSections_C_smul_mem (-1 : C') hw
        simpa using this }
  have hSmem : ∀ u : S, (u : Fin B.n → MvPowerSeries (Fin g) C') ∈ idempotentBundleSections (B.e r) r := fun u => u.2
  let T : AddMonoid.End S :=
    { toFun := fun w => ⟨shiftedConnection B x w, hshS w w.2⟩
      map_zero' := by ext1; simp [shiftedConnection]
      map_add' := fun v w => by
        ext1
        change shiftedConnection B x (v + w) = shiftedConnection B x v + shiftedConnection B x w
        simp only [shiftedConnection, map_add, smul_add]
        abel }
  let Dδ : AddMonoid.End S :=
    { toFun := fun w => ⟨(MvPowerSeries.C δ : MvPowerSeries (Fin g) C') • (w : Fin B.n → MvPowerSeries (Fin g) C'),
        idempotentBundleSections_C_smul_mem δ w.2⟩
      map_zero' := by ext1; simp
      map_add' := fun v w => by ext1; simp [smul_add] }
  have hTv : ∀ w : S, ((T w : S) : Fin B.n → MvPowerSeries (Fin g) C') = shiftedConnection B x w := fun w => rfl
  have hDv : ∀ w : S, ((Dδ w : S) : Fin B.n → MvPowerSeries (Fin g) C') =
      (MvPowerSeries.C δ : MvPowerSeries (Fin g) C') • (w : Fin B.n → MvPowerSeries (Fin g) C') := fun w => rfl
  have hTD : Commute T Dδ := by
    refine AddMonoidHom.ext fun w => Subtype.ext ?_
    change shiftedConnection B x ((MvPowerSeries.C δ : MvPowerSeries (Fin g) C') • (w : Fin B.n → MvPowerSeries (Fin g) C')) =
      (MvPowerSeries.C δ : MvPowerSeries (Fin g) C') • shiftedConnection B x w
    exact hshC δ w w.2
  set T' := T - Dδ with hT'
  have hTT' : Commute T (-T') := ((Commute.refl T).sub_right hTD).neg_right
  have hsum : T + -T' = Dδ := by rw [hT']; abel
  have hTk : ∀ k (w : S), (((T ^ k) w : S) : Fin B.n → MvPowerSeries (Fin g) C') = (shiftedConnection B x)^[k] w := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ']
      change ((T ((T ^ k) w) : S) : Fin B.n → MvPowerSeries (Fin g) C') = _
      rw [hTv, ih, Function.iterate_succ_apply']
  have hDk : ∀ k (w : S), (((Dδ ^ k) w : S) : Fin B.n → MvPowerSeries (Fin g) C') =
      (MvPowerSeries.C (δ ^ k) : MvPowerSeries (Fin g) C') • (w : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ']
      change ((Dδ ((Dδ ^ k) w) : S) : Fin B.n → MvPowerSeries (Fin g) C') = _
      rw [hDv, ih, smul_smul, ← map_mul, pow_succ', mul_comm δ]
  have hT'v : ∀ u : S, ((T' u : S) : Fin B.n → MvPowerSeries (Fin g) C') =
      shiftedConnection B x u - (MvPowerSeries.C δ : MvPowerSeries (Fin g) C') • (u : Fin B.n → MvPowerSeries (Fin g) C') :=
    fun u => rfl
  have hT'C : ∀ (a : C') (u : S),
      ((T' ⟨(MvPowerSeries.C a : MvPowerSeries (Fin g) C') • (u : Fin B.n → MvPowerSeries (Fin g) C'),
        idempotentBundleSections_C_smul_mem a u.2⟩ : S) : Fin B.n → MvPowerSeries (Fin g) C') =
        (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • ((T' u : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro a u
    rw [hT'v, hT'v]
    change shiftedConnection B x ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • (u : Fin B.n → MvPowerSeries (Fin g) C')) -
      _ = _
    rw [hshC a u u.2, smul_sub, smul_comm]
  have hPmem : ∀ τ : G, ∀ u : S, B.ρ τ u ∈ idempotentBundleSections (B.e r) r := fun τ u => B.ρ_mem r hr τ u u.2
  let P : G → S → S := fun τ u => ⟨B.ρ τ u, hPmem τ u⟩
  have hconj : ∀ w : S, B.ρ σ (shiftedConnection B x w) =
      (MvPowerSeries.C (B.v σ) : MvPowerSeries (Fin g) C') • ((T' (P σ w) : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro w
    have hw := w.2
    rw [hT'v]
    change B.ρ σ (B.na w - (MvPowerSeries.C x : MvPowerSeries (Fin g) C') • (w : Fin B.n → MvPowerSeries (Fin g) C')) = _
    rw [map_sub, B.rho_nabla r hr σ w hw, B.ρ_semi r hr σ _ (C_mem_tateAlgebraEqualRadius₂ x) w hw]
    change _ - (act σ (MvPowerSeries.C x)) • _ = _
    rw [ringAction_C_eq_C_actC actC act hsemi]
    change _ = _ • (shiftedConnection B x (B.ρ σ w) - _)
    unfold shiftedConnection
    have e : (MvPowerSeries.C (B.v σ) : MvPowerSeries (Fin g) C') * MvPowerSeries.C x +
        MvPowerSeries.C (B.v σ) * MvPowerSeries.C δ = MvPowerSeries.C (actC σ x) := by
      rw [← map_mul, ← map_mul, ← map_add, hδ]
      congr 1
      field_simp
      ring
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (B.ρ σ w i) * e
  have hconjk : ∀ k (w : S), B.ρ σ ((shiftedConnection B x)^[k] w) =
      (MvPowerSeries.C (B.v σ ^ k) : MvPowerSeries (Fin g) C') •
        (((T' ^ k) (P σ w) : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro k
    induction k with
    | zero => intro w; simp [P]
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', ← hTk k w, hconj ((T ^ k) w)]
      have hPk : P σ ((T ^ k) w) = ⟨(MvPowerSeries.C (B.v σ ^ k) : MvPowerSeries (Fin g) C') •
          (((T' ^ k) (P σ w) : S) : Fin B.n → MvPowerSeries (Fin g) C'), idempotentBundleSections_C_smul_mem _ ((T' ^ k) (P σ w)).2⟩ :=
        Subtype.ext (by change B.ρ σ (((T ^ k) w : S) : Fin B.n → MvPowerSeries (Fin g) C') = _; rw [hTk, ih])
      rw [hPk, hT'C, smul_smul, ← map_mul, ← pow_succ', pow_succ' T' k]
      rfl
  obtain ⟨Kσ, hKσ⟩ := B.ρ_bdd r hr σ
  obtain ⟨Ki, hKi⟩ := B.ρ_bdd r hr σ⁻¹
  set K1 := |Kσ| * |K0| * |Ki| with hK1
  have hK10 : 0 ≤ K1 := by positivity
  have hvn : ∀ u : S, 0 ≤ vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := fun u => vectorGaussNorm_nonneg₃ _
  have habs : ∀ (K : ℝ) (a : ℝ), 0 ≤ a → K * a ≤ |K| * a := fun K a ha =>
    mul_le_mul_of_nonneg_right (le_abs_self K) ha
  have hT'grow : ∀ k (u : S), vectorGaussNorm r (((T' ^ k) u : S) : Fin B.n → MvPowerSeries (Fin g) C') ≤
      K1 * s' ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro k u
    have hPw : P σ (P σ⁻¹ u) = u := Subtype.ext (by
      change B.ρ σ (B.ρ σ⁻¹ u) = u
      rw [← B.ρ_mul r hr σ σ⁻¹ u u.2, mul_inv_cancel, B.ρ_one r hr u u.2])
    have h1 := hconjk k (P σ⁻¹ u)
    rw [hPw] at h1
    have hv : vectorGaussNorm r ((MvPowerSeries.C (B.v σ ^ k) : MvPowerSeries (Fin g) C') •
        (((T' ^ k) u : S) : Fin B.n → MvPowerSeries (Fin g) C')) =
        vectorGaussNorm r (((T' ^ k) u : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
      rw [vectorGaussNorm_C_smul hr0 _ ((T' ^ k) u).2.1, norm_pow, hv1, one_pow, one_mul]
    rw [← hv, ← h1]
    have hsk : (shiftedConnection B x)^[k] (P σ⁻¹ u : Fin B.n → MvPowerSeries (Fin g) C') ∈ idempotentBundleSections (B.e r) r := by
      rw [← hTk]; exact ((T ^ k) (P σ⁻¹ u)).2
    calc vectorGaussNorm r (B.ρ σ ((shiftedConnection B x)^[k] (P σ⁻¹ u : Fin B.n → MvPowerSeries (Fin g) C')))
        ≤ |Kσ| * vectorGaussNorm r ((shiftedConnection B x)^[k] (P σ⁻¹ u : Fin B.n → MvPowerSeries (Fin g) C')) :=
          (hKσ _ hsk).trans (habs _ _ (vectorGaussNorm_nonneg₃ _))
      _ ≤ |Kσ| * (|K0| * s' ^ k * vectorGaussNorm r (B.ρ σ⁻¹ u)) :=
          mul_le_mul_of_nonneg_left (hgrow _ (P σ⁻¹ u).2 k) (abs_nonneg _)
      _ ≤ |Kσ| * (|K0| * s' ^ k * (|Ki| * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C'))) := by
          gcongr
          exact (hKi _ u.2).trans (habs _ _ (hvn u))
      _ = K1 * s' ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by rw [hK1]; ring
  have hg0 : polyradiusGaussNorm (fun _ : Fin g => r) (0 : MvPowerSeries (Fin g) C') = 0 := by
    simpa using polyradiusGaussNorm_C (fun _ : Fin g => r) (0 : C')
  have happ : ∀ (s : Finset ℕ) (F : ℕ → AddMonoid.End S) (u : S), (∑ m ∈ s, F m) u = ∑ m ∈ s, F m u := by
    intro s F u
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  have hsumle : ∀ (s : Finset ℕ) (f : ℕ → S) (M : ℝ), 0 ≤ M →
      (∀ m ∈ s, vectorGaussNorm r ((f m : S) : Fin B.n → MvPowerSeries (Fin g) C') ≤ M) →
      vectorGaussNorm r (((∑ m ∈ s, f m : S)) : Fin B.n → MvPowerSeries (Fin g) C') ≤ M := by
    intro s f M hM hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
      exact Real.iSup_le (fun i => by rw [Pi.zero_apply, hg0]; exact hM) hM
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddSubgroup.coe_add]
      exact (vectorGaussNorm_add_le_max₂ hr0 (f a).2.1 (∑ m ∈ s, f m).2.1).trans
        (max_le (hf a (Finset.mem_insert_self a s)) (ih fun m hm => hf m (Finset.mem_insert_of_mem hm)))
  have hnsmul : ∀ (c : ℕ) (u : S), vectorGaussNorm r (((c • u : S)) : Fin B.n → MvPowerSeries (Fin g) C') ≤
      vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro c u
    induction c with
    | zero =>
      simp only [zero_smul, ZeroMemClass.coe_zero]
      exact Real.iSup_le (fun i => by rw [Pi.zero_apply, hg0]; exact hvn u) (hvn u)
    | succ c ih =>
      rw [succ_nsmul, AddSubgroup.coe_add]
      exact (vectorGaussNorm_add_le_max₂ hr0 (c • u).2.1 u.2.1).trans (max_le ih le_rfl)
  have hneg : ∀ (j : ℕ) (y : S), vectorGaussNorm r ((((-T') ^ j) y : S) : Fin B.n → MvPowerSeries (Fin g) C') =
      vectorGaussNorm r (((T' ^ j) y : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro j y
    rw [neg_pow]
    rcases neg_one_pow_eq_or (AddMonoid.End S) j with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul]
      change vectorGaussNorm r (-(((T' ^ j) y : S) : Fin B.n → MvPowerSeries (Fin g) C')) = _
      have : -(((T' ^ j) y : S) : Fin B.n → MvPowerSeries (Fin g) C') =
          (MvPowerSeries.C (-1 : C') : MvPowerSeries (Fin g) C') • (((T' ^ j) y : S) : Fin B.n → MvPowerSeries (Fin g) C') := by
        simp
      rw [this, vectorGaussNorm_C_smul hr0 _ ((T' ^ j) y).2.1, norm_neg, norm_one, one_mul]
  have hTgrow : ∀ k (u : S), vectorGaussNorm r (((T ^ k) u : S) : Fin B.n → MvPowerSeries (Fin g) C') ≤
      |K0| * s' ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro k u; rw [hTk]; exact hgrow _ u.2 k
  have hbin : ∀ k (u : S), ‖δ‖ ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') ≤
      (|K0| * K1) * s' ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
    intro k u
    have hD := hDk k u
    rw [← hsum, hTT'.add_pow] at hD
    rw [← norm_pow, ← vectorGaussNorm_C_smul hr0 _ u.2.1, ← hD, happ]
    refine hsumle _ _ _ (by have := hvn u; positivity) fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    change vectorGaussNorm r ((((T ^ m) (((-T') ^ (k - m)) (((k.choose m : ℕ) : AddMonoid.End S) u))) : S) :
      Fin B.n → MvPowerSeries (Fin g) C') ≤ _
    refine (hTgrow m _).trans ?_
    rw [hneg]
    have h2 := hT'grow (k - m) (((k.choose m : ℕ) : AddMonoid.End S) u)
    have h3 : vectorGaussNorm r (((((k.choose m : ℕ) : AddMonoid.End S) u) : S) : Fin B.n → MvPowerSeries (Fin g) C') ≤
        vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
      rw [AddMonoid.End.natCast_apply]; exact hnsmul _ u
    calc |K0| * s' ^ m * vectorGaussNorm r (((T' ^ (k - m)) (((k.choose m : ℕ) : AddMonoid.End S) u) : S) :
          Fin B.n → MvPowerSeries (Fin g) C')
        ≤ |K0| * s' ^ m * (K1 * s' ^ (k - m) * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C')) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = |K0| * K1 * s' ^ k * vectorGaussNorm r (u : Fin B.n → MvPowerSeries (Fin g) C') := by
          rw [show k = m + (k - m) from (Nat.add_sub_cancel' hmk).symm, pow_add]
          rw [Nat.add_sub_cancel_left]
          ring
  obtain ⟨w0, hw0, hw00⟩ := exists_section_ne_zero₂ B hr hm
  have hpos : 0 < vectorGaussNorm r w0 := vectorGaussNorm_pos hr0 hw0.1 hw00
  have hk : ∀ k, ‖δ‖ ^ k ≤ (|K0| * K1) * s' ^ k := fun k =>
    le_of_mul_le_mul_right (hbin k ⟨w0, hw0⟩) hpos
  have hδs : ‖δ‖ ≤ s' := by
    by_contra hc
    push_neg at hc
    have hδ0 : 0 < ‖δ‖ := lt_of_le_of_lt hs'0 hc
    have hq : s' / ‖δ‖ < 1 := (div_lt_one hδ0).mpr hc
    have hM : 0 ≤ |K0| * K1 := by positivity
    obtain ⟨k, hkq⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (|K0| * K1 + 1))
      (show s' / ‖δ‖ < 1 from hq)
    have h1 := hk k
    have h2 : (|K0| * K1) * s' ^ k = (|K0| * K1) * (s' / ‖δ‖) ^ k * ‖δ‖ ^ k := by
      rw [div_pow]; field_simp
    have h3 : (|K0| * K1) * (s' / ‖δ‖) ^ k < 1 := by
      calc (|K0| * K1) * (s' / ‖δ‖) ^ k ≤ (|K0| * K1) * (1 / (|K0| * K1 + 1)) :=
            mul_le_mul_of_nonneg_left hkq.le hM
        _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
    have h4 : 0 < ‖δ‖ ^ k := pow_pos hδ0 k
    nlinarith
  exact hδs.trans (max_le hs0.le hL0.le)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
