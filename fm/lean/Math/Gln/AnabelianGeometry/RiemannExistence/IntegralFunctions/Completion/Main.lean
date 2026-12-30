import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Completion.ArtinRees

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial
open scoped Matrix

theorem artinReesFibreSeparation_R2 {H Dv fp : ℂ} {N1 L d : ℕ} (hH : H ≠ 0) (mmv fv : Fin d → ℂ)
    (e1 : Dv / H ^ N1 * fp = ∑ k, mmv k / H ^ L * fv k) :
    H ^ L * Dv * fp = H ^ N1 * ∑ k, mmv k * fv k := by
  have e2 : H ^ L * Dv * fp = H ^ L * H ^ N1 * (Dv / H ^ N1 * fp) := by field_simp
  rw [e2, e1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  field_simp

theorem artinReesFibreSeparation_rel {d N1 N2 L : ℕ} {H Dv D'v : ℂ} (hH : H ≠ 0) (mm : Fin d → Fin d → ℂ) (ak a'k fk f'k : Fin d → ℂ)
    (K : ∀ k, H ^ (N1 + L) * D'v * ak k = H ^ (N1 + N2) * ∑ j, mm k j * a'k j)
    (E : ∀ j, H ^ L * Dv * f'k j = H ^ N1 * ∑ k, mm k j * fk k) :
    D'v * H ^ N1 * ∑ k, ak k * fk k = Dv * H ^ N2 * ∑ j, a'k j * f'k j := by
  apply mul_left_cancel₀ (pow_ne_zero (N1 + L) hH)
  calc H ^ (N1 + L) * (D'v * H ^ N1 * ∑ k, ak k * fk k)
      = ∑ k, H ^ N1 * (H ^ (N1 + L) * D'v * ak k) * fk k := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k, ∑ j, H ^ N1 * H ^ (N1 + N2) * (mm k j * a'k j * fk k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [K k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j, ∑ k, H ^ N1 * H ^ (N1 + N2) * (mm k j * a'k j * fk k) := Finset.sum_comm
    _ = ∑ j, H ^ (N1 + N2) * a'k j * (H ^ N1 * ∑ k, mm k j * fk k) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ j, H ^ (N1 + N2) * a'k j * (H ^ L * Dv * f'k j) := by simp only [E]
    _ = H ^ (N1 + L) * (Dv * H ^ N2 * ∑ j, a'k j * f'k j) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)

theorem artinReesFibreSeparation_relAway {n : ℕ} {h D D' : MvPolynomial (Fin n) ℂ} (hrel : RelPrimeAway h D D') (N1 N2 : ℕ) :
    RelPrimeAway h (D * h ^ N2) (D' * h ^ N1) := by
  intro q hq h1 h2
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rcases hqp.dvd_or_dvd h1 with hD | hH
  · rcases hqp.dvd_or_dvd h2 with hD' | hH'
    · exact hrel q hq hD hD'
    · exact hqp.dvd_of_dvd_pow hH'
  · exact hqp.dvd_of_dvd_pow hH

theorem artinReesReduction_proof : ArtinReesReduction := by
  intro h4 ha hb h2 n h hh Y _ p hp hfin f f' D D' hf hf' hDf hDf' hD0 hD0' hrel x e
  classical
  by_cases hne : ∃ y, (p y : Fin n → ℂ) = (x : Fin n → ℂ)
  swap
  · exact ⟨fun _ => 0, ⟨continuous_const, 1, 0, fun _ => 0, fun t => by simp⟩, fun y hy => (hne ⟨y, hy⟩).elim⟩
  obtain ⟨y0, hy0⟩ := hne
  have hy0' : p y0 = x := Subtype.ext hy0
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  have hdpos : 0 < d := by
    rw [← hd x]
    have : Finite (p ⁻¹' {x}) := (hfin x).to_subtype
    have : Nonempty (p ⁻¹' {x}) := ⟨⟨y0, hy0'⟩⟩
    exact Nat.card_pos
  obtain ⟨V, S, hVo, hxV, hSc, hSp, hSf⟩ := artinReesFibreSeparation_sections hp hfin x y0 (hd x)
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hVo (x : Fin n → ℂ) hxV
  have hpc : Continuous p := hp.continuous
  obtain ⟨N1, hN1⟩ := hDf
  obtain ⟨N2, hN2⟩ := hDf'
  have hA4 := fun j : Fin d => (h4 h p hp hfin hh d hd f (fun y => f' y ^ (j : ℕ)) hf (pow_mem_bSet hf' j)).2
  choose a ha4 hid using hA4
  have hid' : ∀ (j : Fin d) (y : Y), FibreDiscriminant p hfin f (p y) * f' y ^ (j : ℕ) = ∑ k, a j k (p y) * f y ^ (k : ℕ) :=
    fun j y => hid j y
  have hnum : ∀ j k, ∃ (num : MvPolynomial (Fin n) ℂ) (L' : ℕ), ∀ w : NonvanishingLocus₃ h,
      a j k w = eval (w : Fin n → ℂ) num / eval (w : Fin n → ℂ) h ^ L' := fun j k => ha4 j k
  choose num L' hnumeq using hnum
  set L := ∑ j, ∑ k, L' j k with hL
  let mm : Fin d → Fin d → MvPolynomial (Fin n) ℂ := fun k j => num j k * h ^ (L - L' j k)
  have hmm : ∀ j k (w : NonvanishingLocus₃ h), a j k w = eval (w : Fin n → ℂ) (mm k j) / eval (w : Fin n → ℂ) h ^ L := by
    intro j k w
    have hw : eval (w : Fin n → ℂ) h ≠ 0 := w.2
    have hle : L' j k ≤ L := (Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, L' j k) (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    rw [hnumeq, map_mul, map_pow]
    conv_lhs => rw [← mul_div_mul_right _ _ (pow_ne_zero (L - L' j k) hw)]
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hR1 : ∀ u : NonvanishingLocus₃ h, eval (u : Fin n → ℂ) h ^ N1 * FibreDiscriminant p hfin f u = eval (u : Fin n → ℂ) D := by
    intro u; have hw : eval (u : Fin n → ℂ) h ≠ 0 := u.2; rw [hN1 u]; field_simp
  have hR3 : ∀ u : NonvanishingLocus₃ h, eval (u : Fin n → ℂ) h ^ N2 * FibreDiscriminant p hfin f' u = eval (u : Fin n → ℂ) D' := by
    intro u; have hw : eval (u : Fin n → ℂ) h ≠ 0 := u.2; rw [hN2 u]; field_simp
  have hR2 : ∀ (j : Fin d) (y : Y), eval (p y : Fin n → ℂ) h ^ L * eval (p y : Fin n → ℂ) D * f' y ^ (j : ℕ) =
      eval (p y : Fin n → ℂ) h ^ N1 * ∑ k, eval (p y : Fin n → ℂ) (mm k j) * f y ^ (k : ℕ) := by
    intro j y
    refine artinReesFibreSeparation_R2 (p y).2 _ _ ?_
    have e1 := hid' j y
    rw [hN1 (p y)] at e1
    simpa only [hmm] using e1
  let m : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker (eval (x : Fin n → ℂ))
  let W : Matrix (Fin d) (Fin d ⊕ Fin d) (MvPolynomial (Fin n) ℂ) := fun k => Sum.elim
    (fun l => if k = l then h ^ (N1 + L) * D' else 0) (fun j => -(h ^ (N1 + N2) * mm k j))
  have hφ : ∀ (u : Fin d ⊕ Fin d → MvPolynomial (Fin n) ℂ) k, Matrix.mulVecLin W u k =
      h ^ (N1 + L) * D' * u (Sum.inl k) - h ^ (N1 + N2) * ∑ j, mm k j * u (Sum.inr j) := by
    intro u k
    change ∑ s, W k s * u s = _
    rw [Fintype.sum_sum_type]
    simp only [W, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
    ring
  obtain ⟨k2, hk2⟩ := artinReesFibreSeparation_artinRees m (Matrix.mulVecLin W)
  obtain ⟨k1, hk1⟩ := artinReesFibreSeparation_artinRees_mul (ι := Fin d) m D hD0
  set N := 2 * k1 + k2 + 1 with hNdef
  have hmemB : ∀ b : Y → ℂ, b ∈ IntegralContinuousFunctions h p → ∀ i, (fun w => b (S i w)) ∈ TaylorRing (x : Fin n → ℂ) N := by
    intro b hbB i
    obtain ⟨P, C, r, hr, H⟩ := ha h hh p hp hfin b hbB x V (S i) hVo hxV (hSc i) (hSp i) N
    exact ⟨P, artinReesFibreSeparation_approx_of C r hr H⟩
  let Fv : Fin d → TaylorRing (x : Fin n → ℂ) N := fun i => ⟨_, hmemB f hf i⟩
  let Gv : Fin d → TaylorRing (x : Fin n → ℂ) N := fun i => ⟨_, hmemB f' hf' i⟩
  let τ := taylorQuotientMap hb (x : Fin n → ℂ) N
  let π := Ideal.Quotient.mk (m ^ N)
  have hτπ : ∀ P, τ (polyToTaylorRing (x : Fin n → ℂ) N P) = π P := fun P => artinReesFibreSeparation_tau_poly hb _ N P
  have exists_place_above₆ : ∀ w ∈ Metric.ball (x : Fin n → ℂ) r0, ∃ hU : w ∈ NonvanishingLocus₃ h,
      (hfin ⟨w, hU⟩).toFinset = Finset.univ.image (fun i => S i w) ∧ Function.Injective (fun i => S i w) :=
    fun w hw => hSf w (hball hw)
  have hpS : ∀ i, ∀ w ∈ Metric.ball (x : Fin n → ℂ) r0, (p (S i w) : Fin n → ℂ) = w :=
    fun i w hw => hSp i w (hball hw)
  let Vq := Matrix.vandermonde (fun i => τ (Fv i))
  let V'q := Matrix.vandermonde (fun i => τ (Gv i))
  let Mq : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) ℂ ⧸ m ^ N) := fun k j => π (mm k j)
  have h1 : π h ^ N1 * Vq.det ^ 2 = π D := by
    have key : τ (polyToTaylorRing (x : Fin n → ℂ) N h ^ N1 * (Matrix.vandermonde Fv).det ^ 2) = τ (polyToTaylorRing (x : Fin n → ℂ) N D) := by
      refine artinReesFibreSeparation_tau_congr hb _ _ r0 hr0 (fun w hw => ?_)
      obtain ⟨hU, himg, hinj⟩ := exists_place_above₆ w hw
      change taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N h ^ N1 * (Matrix.vandermonde Fv).det ^ 2) = taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N D)
      rw [map_mul, map_pow, map_pow, map_det_vandermonde]
      have := hR1 ⟨w, hU⟩
      rw [artinReesFibreSeparation_disc hfin f hdpos ⟨w, hU⟩ (fun i => S i w) himg hinj] at this
      exact this
    rw [map_mul, map_pow, map_pow, map_det_vandermonde, hτπ, hτπ] at key
    exact key
  have h3 : π h ^ N2 * V'q.det ^ 2 = π D' := by
    have key : τ (polyToTaylorRing (x : Fin n → ℂ) N h ^ N2 * (Matrix.vandermonde Gv).det ^ 2) = τ (polyToTaylorRing (x : Fin n → ℂ) N D') := by
      refine artinReesFibreSeparation_tau_congr hb _ _ r0 hr0 (fun w hw => ?_)
      obtain ⟨hU, himg, hinj⟩ := exists_place_above₆ w hw
      change taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N h ^ N2 * (Matrix.vandermonde Gv).det ^ 2) = taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N D')
      rw [map_mul, map_pow, map_pow, map_det_vandermonde]
      have := hR3 ⟨w, hU⟩
      rw [artinReesFibreSeparation_disc hfin f' hdpos ⟨w, hU⟩ (fun i => S i w) himg hinj] at this
      exact this
    rw [map_mul, map_pow, map_pow, map_det_vandermonde, hτπ, hτπ] at key
    exact key
  have h2' : (π h ^ L * π D) • V'q = π h ^ N1 • (Vq * Mq) := by
    ext i j
    have key : τ (polyToTaylorRing (x : Fin n → ℂ) N h ^ L * polyToTaylorRing (x : Fin n → ℂ) N D * Gv i ^ (j : ℕ)) =
        τ (polyToTaylorRing (x : Fin n → ℂ) N h ^ N1 * ∑ k, polyToTaylorRing (x : Fin n → ℂ) N (mm k j) * Fv i ^ (k : ℕ)) := by
      refine artinReesFibreSeparation_tau_congr hb _ _ r0 hr0 (fun w hw => ?_)
      change taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N h ^ L * polyToTaylorRing (x : Fin n → ℂ) N D * Gv i ^ (j : ℕ)) =
        taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N h ^ N1 * ∑ k, polyToTaylorRing (x : Fin n → ℂ) N (mm k j) * Fv i ^ (k : ℕ))
      simp only [map_mul, map_pow, map_sum]
      have := hR2 j (S i w)
      rw [hpS i w hw] at this
      exact this
    simp only [map_mul, map_pow, map_sum, hτπ] at key
    simp only [Matrix.smul_apply, Matrix.vandermonde_apply, smul_eq_mul, Vq, V'q, Mq]
    rw [key]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  let ε0 : Fin d → ℂ := fun i => eval (x : Fin n → ℂ) h ^ (N1 + N2) * e (S i x)
  let ε : Fin d → MvPolynomial (Fin n) ℂ ⧸ m ^ N := fun i => π (C (ε0 i))
  obtain ⟨hz, hα⟩ := artinReesFibreSeparation_cramer Vq V'q Mq (π h) (π D) (π D') N1 N2 L h1 h3 h2' ε
  set α := Vq.det • (Vq.adjugate *ᵥ ε) with hαdef
  set α' := V'q.det • (V'q.adjugate *ᵥ ε) with hα'def
  choose αt hαt using fun i => Ideal.Quotient.mk_surjective (α i)
  choose α't hα't using fun i => Ideal.Quotient.mk_surjective (α' i)
  have hαt' : ∀ i, π (αt i) = α i := hαt
  have hα't' : ∀ i, π (α't i) = α' i := hα't
  let u : Fin d ⊕ Fin d → MvPolynomial (Fin n) ℂ := Sum.elim αt α't
  have hπφ : ∀ k, π (Matrix.mulVecLin W u k) =
      ((π h ^ (N1 + L) * π D') • α - π h ^ (N1 + N2) • (Mq *ᵥ α')) k := by
    intro k
    rw [hφ]
    simp only [u, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_pow, map_sum, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Mq, hαt', hα't']
  have hDφ : ∀ k, D * Matrix.mulVecLin W u k ∈ m ^ N := by
    intro k
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (D * Matrix.mulVecLin W u k) = 0
    rw [map_mul, hπφ k]
    have := congrFun hz k
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  have hAR1 : ∀ k, Matrix.mulVecLin W u k ∈ m ^ (N - k1) := hk1 N (by omega) _ hDφ
  obtain ⟨v, hv, huv⟩ := hk2 (N - k1) (by omega) u ((artinReesFibreSeparation_mem_smul_top _ _).2 hAR1)
  have hv' : ∀ s, v s ∈ m ^ (N - k1 - k2) := (artinReesFibreSeparation_mem_smul_top _ _).1 hv
  let aa := u - v
  have hker : ∀ k, h ^ (N1 + L) * D' * aa (Sum.inl k) = h ^ (N1 + N2) * ∑ j, mm k j * aa (Sum.inr j) := by
    intro k
    have e0 : Matrix.mulVecLin W aa = 0 := by
      show Matrix.mulVecLin W (u - v) = 0
      rw [map_sub, huv, sub_self]
    have := congrFun e0 k
    rw [hφ] at this
    exact sub_eq_zero.1 this
  let acoef : Fin d → MvPolynomial (Fin n) ℂ := fun k => aa (Sum.inl k)
  let a'coef : Fin d → MvPolynomial (Fin n) ℂ := fun j => aa (Sum.inr j)
  let b : Y → ℂ := fun y => ∑ k : Fin d, eval (p y : Fin n → ℂ) (acoef k) * f y ^ (k : ℕ)
  let b' : Y → ℂ := fun y => ∑ k : Fin d, eval (p y : Fin n → ℂ) (a'coef k) * f' y ^ (k : ℕ)
  have hbB : b ∈ IntegralContinuousFunctions h p := sum_eval_mul_pow_mem_bSet hpc hf acoef
  have hb'B : b' ∈ IntegralContinuousFunctions h p := sum_eval_mul_pow_mem_bSet hpc hf' a'coef
  have hrelation : ∀ y, eval (p y : Fin n → ℂ) (D' * h ^ N1) * b y = eval (p y : Fin n → ℂ) (D * h ^ N2) * b' y := by
    intro y
    simp only [map_mul, map_pow, b, b']
    refine artinReesFibreSeparation_rel (p y).2 (fun k j => eval (p y : Fin n → ℂ) (mm k j))
      (fun k => eval (p y : Fin n → ℂ) (acoef k)) (fun j => eval (p y : Fin n → ℂ) (a'coef j))
      (fun k => f y ^ (k : ℕ)) (fun j => f' y ^ (j : ℕ)) (fun k => ?_) (fun j => hR2 j y)
    have := congrArg (eval (p y : Fin n → ℂ)) (hker k)
    simpa only [map_mul, map_pow, map_sum, acoef, a'coef] using this
  obtain ⟨γ, hγB, hbγ⟩ := h2 h hh p hp hfin b b' hbB hb'B (D * h ^ N2) (D' * h ^ N1)
    (mul_ne_zero hD0 (pow_ne_zero _ hh)) (artinReesFibreSeparation_relAway hrel N1 N2) hrelation
  let Γv : Fin d → TaylorRing (x : Fin n → ℂ) N := fun i => ⟨_, hmemB γ hγB i⟩
  have hfinal : ∀ i, π D * π h ^ N2 * τ (Γv i) = ∑ k, π (acoef k) * τ (Fv i) ^ (k : ℕ) := by
    intro i
    have key : τ (polyToTaylorRing (x : Fin n → ℂ) N D * polyToTaylorRing (x : Fin n → ℂ) N h ^ N2 * Γv i) =
        τ (∑ k, polyToTaylorRing (x : Fin n → ℂ) N (acoef k) * Fv i ^ (k : ℕ)) := by
      refine artinReesFibreSeparation_tau_congr hb _ _ r0 hr0 (fun w hw => ?_)
      change taylorRingEval (x : Fin n → ℂ) N w (polyToTaylorRing (x : Fin n → ℂ) N D * polyToTaylorRing (x : Fin n → ℂ) N h ^ N2 * Γv i) =
        taylorRingEval (x : Fin n → ℂ) N w (∑ k, polyToTaylorRing (x : Fin n → ℂ) N (acoef k) * Fv i ^ (k : ℕ))
      simp only [map_mul, map_pow, map_sum]
      have := hbγ (S i w)
      simp only [b, map_mul, map_pow] at this
      rw [hpS i w hw] at this
      exact this.symm
    simpa only [map_mul, map_pow, map_sum, hτπ] using key
  have hπa : ∀ k, π (acoef k) = α k - π (v (Sum.inl k)) := by
    intro k
    show π (u (Sum.inl k) - v (Sum.inl k)) = _
    rw [map_sub]
    simp only [u, Sum.elim_inl, hαt']
  have hVα : ∀ i, ∑ k : Fin d, τ (Fv i) ^ (k : ℕ) * α k = Vq.det ^ 2 * ε i := by
    intro i
    have := congrFun hα i
    simpa [Matrix.mulVec, dotProduct, Vq, Matrix.vandermonde_apply] using this
  have hwmem : ∀ i, D * (h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i)) ∈ m ^ (N - k1 - k2) := by
    intro i
    have hR : h ^ N1 * ∑ k : Fin d, approximatingPoly (Fv i) ^ (k : ℕ) * v (Sum.inl k) ∈ m ^ (N - k1 - k2) :=
      Ideal.mul_mem_left _ _ (Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hv' _)))
    have hzero : D * (h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i)) +
        h ^ N1 * ∑ k : Fin d, approximatingPoly (Fv i) ^ (k : ℕ) * v (Sum.inl k) ∈ m ^ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (D * (h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i)) +
        h ^ N1 * ∑ k : Fin d, approximatingPoly (Fv i) ^ (k : ℕ) * v (Sum.inl k)) = 0
      have e1 : π (approximatingPoly (Γv i)) = τ (Γv i) := rfl
      have e2 : π (approximatingPoly (Fv i)) = τ (Fv i) := rfl
      have e3 : π (C (ε0 i)) = ε i := rfl
      have hv2 : ∀ k, π (v (Sum.inl k)) = α k - π (acoef k) := fun k => by rw [hπa k]; ring
      simp only [map_add, map_mul, map_sub, map_pow, map_sum, e1, e2, e3, hv2]
      have hs : ∑ k : Fin d, τ (Fv i) ^ (k : ℕ) * (α k - π (acoef k)) =
          Vq.det ^ 2 * ε i - π D * π h ^ N2 * τ (Γv i) := by
        rw [← hVα i, hfinal i, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hs, ← h1]; ring
    have hle : m ^ N ≤ m ^ (N - k1 - k2) := Ideal.pow_le_pow_right (by omega)
    have := (m ^ (N - k1 - k2)).sub_mem (hle hzero) hR
    simpa using this
  have hw1 := hk1 (N - k1 - k2) (by omega) (fun i => h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i)) hwmem
  refine ⟨γ, hγB, fun y hy => ?_⟩
  obtain ⟨hU, himgx, -⟩ := hSf _ hxV
  have hyF : y ∈ (hfin ⟨(x : Fin n → ℂ), hU⟩).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact Subtype.ext hy
  rw [himgx] at hyF
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hyF
  have hmi : h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i) ∈ m := by
    have := hw1 i
    rwa [show N - k1 - k2 - k1 = 1 by omega, pow_one] at this
  have hev : eval (x : Fin n → ℂ) (h ^ (N1 + N2) * approximatingPoly (Γv i) - C (ε0 i)) = 0 := RingHom.mem_ker.1 hmi
  have hat : γ (S i x) = eval (x : Fin n → ℂ) (approximatingPoly (Γv i)) :=
    artinReesFibreSeparation_approx_at (by omega) (approximatingPoly_spec (Γv i))
  rw [hat]
  simp only [map_sub, map_mul, map_pow, eval_C, ε0] at hev
  have hx0 : eval (x : Fin n → ℂ) h ^ (N1 + N2) ≠ 0 := pow_ne_zero _ x.2
  exact mul_left_cancel₀ hx0 (sub_eq_zero.1 hev)

end NonPolarizableAndCovers

end
