import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.T.L (LocalGaloisTower CyclicTowerLevel₂ Km admissibility_aux levelSubgroup_succ_le d2_mem d2_eq)
open AbsoluteGrothendieck.L0 (Qb)
theorem t1h_f2p_of (f1 : F1) : F2p := by
  intro q
  obtain ⟨c, c1, mp⟩ := CurveTowers.T.K.mp_holds q
  obtain ⟨γ, γh, γ1, cγ⟩ : ∃ γ : ℝ, 1 / 2 ≤ γ ∧ γ < 1 ∧ c ≤ γ := ⟨max c (1 / 2), le_max_right _ _, max_lt c1 (by norm_num), le_max_left _ _⟩
  have γ0 : 0 < γ := by linarith
  refine ⟨γ, γ0, γ1, ?_⟩
  intro p _ Y T v D x ζ O hv hc sm dx iso inn hz pq τ T₀ e ξ ld t1 nc ram
  subst pq
  have h : Lw T v D ζ := ⟨⟨hv, hc⟩, ⟨x, sm⟩, iso, inn, hz⟩
  have hp := (Fact.out : p.Prime)
  have p3 : 3 ≤ p := by have := hp.two_le; have := Y.odd; omega
  have ct : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => Subgroup.mem_top _)
  have vp0 : 0 < v p := (val_prime_pos_and_lt_one h.1).1
  have vp3 : v p ≤ 1 / 3 := by
    rw [val_prime_eq_inv₂ h.1, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast p3)
  have p0 : (p : T.KK) ≠ 0 := v.pos_iff.1 vp0
  choose η G y w g Yt σ hσ sp ad hY gL g0 ey using f2_step (T₀ := T₀) h ct t1
  have smG : ∀ k, CurveTowers.F.IsSmoothWithCoordinate v D (fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (G k) := fun k => (sp k).2.2.2.1
  have R0 : ∀ k, 0 < v (D (G k)) := fun k => v.pos (smG k).2.2.2.1
  have y0 : ∀ k, y k ≠ 0 := fun k => by rw [ey]; exact div_ne_zero (hY k).1 (g0 k)
  have cls : ∀ k, ∃ l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d, (l d).toAdd = e k d := fun k =>
    ⟨MonoidHom.mk' (fun d => ofAdd (e k d)) fun a b => congrArg ofAdd ((nc k).1.2 a a.2 b b.2), continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 (nc k).1.1), fun _ => rfl⟩
  choose l cl al using cls
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ld.2
  have hX : ∀ k, M0 ≤ k → v ((p : T.KK) ^ (k + 1) * D (Yt k) / Yt k - ξ) < γ * v ξ := fun k hk => hM0 (k + 1) (hk.trans k.le_succ) _ (hY k)
  have vξ : 0 < v ξ := (mul_pos_iff_of_pos_left γ0).1 ((v.nonneg _).trans_lt (hX M0 le_rfl))
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, ξ₀ = (p : T.KK) ^ (M0 + 1) * D (Yt M0) / Yt M0 := ⟨_, rfl⟩
  have e0 : v (ξ₀ - ξ) < γ * v ξ := hξ₀ ▸ hX M0 le_rfl
  have vξ₀ : v ξ₀ = v ξ := d2_eq hv (e0.trans_le (mul_le_of_le_one_left vξ.le γ1.le))
  have ξ00 : ξ₀ ≠ 0 := v.pos_iff.1 (vξ₀ ▸ vξ)
  have hX' : ∀ k, M0 ≤ k → v ((p : T.KK) ^ (k + 1) * D (Yt k) / Yt k - ξ₀) < γ * v ξ := fun k hk => by
    rw [← sub_sub_sub_cancel_right _ _ ξ]
    exact CurveTowers.F.abv_sub_lt_of_lt hv (hX k hk) e0
  have ξL : ∀ k, ξ₀ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := fun k => CurveTowers.T.L.section12_lemma16 T _ (by
    have FL := kummer_generator_pow_mem_fixedField hz (hY M0)
    rw [hξ₀, ← Nat.cast_pow, ← f2_lp D (hY M0).1]
    exact div_mem (sm.2.2.2.2 _ FL).1 FL)
  have su : Function.Surjective τ := fun u => by
    have cr : IsClosed (Set.range fun d => (τ d).toAdd) := (isCompact_range (continuous_toAdd.comp ct)).isClosed
    obtain ⟨d, hd⟩ := cr.closure_subset_iff.2 (by
      rintro _ ⟨n, rfl⟩
      exact ⟨T₀ ^ n, toAdd_character_generator_pow₂ t1 n⟩) (PadicInt.denseRange_natCast u.toAdd)
    exact ⟨d, toAdd.injective hd⟩
  obtain ⟨C, hC⟩ := exists_val_derivation_div_pow_le h f1 su (leafData_mono ld (mul_le_of_le_one_left vξ.le γ1.le))
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 + γ) / 2 := ⟨_, rfl⟩
  have θ1 : θ < 1 := by linarith
  have θγ : γ < θ := by linarith
  have θ34 : 3 / 4 ≤ θ := by linarith
  have κ1 : 1 < θ / γ := (one_lt_div γ0).2 θγ
  have κ2 : θ / γ ≤ 3 / 2 := by rw [div_le_iff₀ γ0]; linarith
  have ev1 := f2_lim hp.two_le (t := fun k => v ((p : T.KK) ^ k * D (G k) / ξ)) (fun k => hC k _ (smG k)) κ1
  have rr0 : ∀ k, 0 < v (ξ₀ / (p : T.KK) ^ k) := fun k => v.pos (div_ne_zero ξ00 (pow_ne_zero _ p0))
  have good : ∀ k, M0 ≤ k → v ((p : T.KK) ^ k * D (G k) / ξ) ≤ θ / γ → v (D (G k)) ≤ θ / γ * v (ξ₀ / (p : T.KK) ^ k) ∧ v (p * D (y k) / y k - ξ₀ / (p : T.KK) ^ k) ≤ γ * v (ξ₀ / (p : T.KK) ^ k) := by
    intro k hk hκ
    have a : v (D (G k)) ≤ θ / γ * v (ξ₀ / (p : T.KK) ^ k) := by
      rw [map_div₀, map_mul, map_pow, div_le_iff₀ vξ] at hκ
      rw [map_div₀, map_pow, vξ₀, mul_div_assoc', le_div_iff₀ (pow_pos vp0 k), mul_comm]
      exact hκ
    refine ⟨a, ?_⟩
    have eY : Yt k = y k * g k := by rw [ey, div_mul_cancel₀ _ (g0 k)]
    have lm := f2_lm D (y0 k) (g0 k)
    rw [← eY] at lm
    have e1 : p * D (y k) / y k - ξ₀ / (p : T.KK) ^ k = ((p : T.KK) ^ (k + 1) * D (Yt k) / Yt k - ξ₀) / (p : T.KK) ^ k - p * D (g k) / g k := by
      rw [mul_div_assoc _ (D (Yt k)), lm, mul_div_assoc _ (D (y k)), mul_div_assoc _ (D (g k)), pow_succ, sub_div, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k p0)]
      ring
    rw [e1]
    refine CurveTowers.F.abv_sub_le_of_le hv ?_ ?_
    · rw [map_div₀, map_div₀, map_pow, vξ₀, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hX' k hk).le (pow_pos vp0 k).le
    · rw [mul_div_assoc, map_mul]
      calc v p * v (D (g k) / g k) ≤ 1 / 3 * (θ / γ * v (ξ₀ / (p : T.KK) ^ k)) := mul_le_mul vp3 ((f2_sz (smG k) (gL k) (g0 k)).trans a) (v.nonneg _) (by norm_num)
        _ = 1 / 3 * (θ / γ) * v (ξ₀ / (p : T.KK) ^ k) := by ring
        _ ≤ γ * v (ξ₀ / (p : T.KK) ^ k) := mul_le_mul_of_nonneg_right (by linarith) (rr0 k).le
  have good2 : ∀ k, M0 ≤ k → v ((p : T.KK) ^ k * D (G k) / ξ) ≤ θ / γ → v (p * D (y k) / y k) = v (ξ₀ / (p : T.KK) ^ k) ∧ v p / ‖η k‖ ^ (p - 1) ≤ 1 / 2 := by
    intro k hk hκ
    obtain ⟨a, b⟩ := good k hk hκ
    have c' : v (p * D (y k) / y k) = v (ξ₀ / (p : T.KK) ^ k) := d2_eq hv (b.trans_lt (mul_lt_of_lt_one_left (rr0 k) γ1))
    refine ⟨c', ?_⟩
    obtain ⟨-, l1, l2, -, yp, -, -⟩ := sp k
    have η0 : 0 < ‖η k‖ := (norm_nonneg _).trans_lt l1
    rw [div_le_iff₀ (pow_pos η0 _)]
    have key : 2 / 3 ≤ ‖η k‖ ^ (p - 1) := by
      rcases l2.eq_or_lt with e | lt
      · rw [e, one_pow]; norm_num
      · have vG : v (G k) ≤ 1 := (smG k).1.2.1
        have s1 : v (η k ^ p • G k) < 1 := by
          rw [Algebra.smul_def, map_mul, hc, norm_pow]
          exact (mul_le_of_le_one_right (by positivity) vG).trans_lt (pow_lt_one₀ η0.le lt hp.ne_zero)
        have vy : v (1 + η k ^ p • G k) = 1 := by
          rw [add_comm]
          exact (d2_eq hv (by rw [add_sub_cancel_right, map_one]; exact s1)).trans (map_one v)
        have eω : p * D (y k) / y k = η k ^ p • D (G k) / (1 + η k ^ p • G k) := by
          rw [← f2_lp D (y0 k) p, yp, map_add, D.map_one_eq_zero, zero_add, D.map_smul]
        have er : v (ξ₀ / (p : T.KK) ^ k) = ‖η k‖ ^ p * v (D (G k)) := by rw [← c', eω, map_div₀, vy, div_one, Algebra.smul_def, map_mul, hc, norm_pow]
        rw [er, ← mul_assoc] at a
        have o : 1 ≤ θ / γ * ‖η k‖ ^ p := le_of_mul_le_mul_right (by rwa [one_mul]) (R0 k)
        have o2 : θ / γ * ‖η k‖ ^ p ≤ 3 / 2 * ‖η k‖ ^ p := mul_le_mul_of_nonneg_right κ2 (by positivity)
        have o3 : ‖η k‖ ^ p ≤ ‖η k‖ ^ (p - 1) := pow_le_pow_of_le_one η0.le l2 (Nat.sub_le p 1)
        linarith
    linarith
  obtain ⟨k0, r0⟩ := ram
  have rup : ∀ k, k0 ≤ k → ∃ d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d := fun k hk => Nat.le_induction r0 (fun k _ ih => f2_up nc ih) k hk
  have nt : ∀ k, k0 ≤ k → ¬ hasRootPowNearOne T ζ v (l k) (‖ζ 1 - 1‖ ^ p) := fun k hk P => by
    obtain ⟨d, d1, n⟩ := rup k hk
    have := prime_dvd_toAdd_of_hasRootPowNearOne h P ⟨d, admissibility_aux.2 (by simp [d1])⟩
    rw [al] at this
    exact n this
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 ev1
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hz 1).1
  have β0 : 0 < ‖ζ 1 - 1‖ ^ p := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (z1.ne_one hp.one_lt))) _
  have ev2 : ∀ᶠ k in atTop, ¬ hasRootPowNearOne T ζ v (l k) θ := f2_ev hp.two_le (P := fun k t => hasRootPowNearOne T ζ v (l k) t) (fun k _ _ a b => hasRootPowNearOne_mono a b) (k1 := max (max k0 k1) M0) β0
    (fun k hk t t0 t1' P => hasRootPowNearOne_mono (f2_dn h t1 nc (al k) (al (k + 1)) (hσ k) (sp k) (ad k) t0 t1' P)
      (max_le_max (mul_le_mul_of_nonneg_right (good2 k ((le_max_right _ _).trans hk) (hk1 k (((le_max_right _ _).trans (le_max_left _ _)).trans hk))).2 t0) le_rfl))
    (fun k hk => nt k (((le_max_left _ _).trans (le_max_left _ _)).trans hk)) (by linarith) θ1
  choose Z hZ using fun k => exists_kummer_root_of_isOpen h (f2_op ct k) (cl k) 2
  obtain ⟨H, hH⟩ : ∃ H : ℕ → T.KK, ∀ k, H k = (p : T.KK) ^ 2 * D (Z k) / Z k := ⟨_, fun _ => rfl⟩
  have ldH : ∀ k r, v p ^ 2 * v (D (G k)) < r → CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (l k) (H k) r := fun k r hr => hH k ▸ leafData_logDeriv_kummer_root h (f2_op ct k) (cl k) (smG k) (hZ k) (by rwa [map_mul, map_pow])
  have eH : ∀ k, H k = D (Z k ^ p ^ 2) / Z k ^ p ^ 2 := fun k => by rw [hH, f2_lp D (hZ k).1, Nat.cast_pow]
  have ZL : ∀ k, Z k ^ p ^ 2 ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := fun k => kummer_generator_pow_mem_fixedField hz (hZ k)
  have HL : ∀ k, H k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := fun k => by rw [eH]; exact div_mem ((smG k).2.2.2.2 _ (ZL k)).1 (ZL k)
  refine ⟨fun k => (p : T.KK) ^ k * H k / ξ₀, ?_⟩
  filter_upwards [ev1, ev2, eventually_ge_atTop M0, eventually_ge_atTop k0] with k hκ nD hM hk0
  obtain ⟨Rr, W2⟩ := good k hM hκ
  obtain ⟨W3, -⟩ := good2 k hM hκ
  have vp9 : v p ^ 2 ≤ 1 / 9 := by
    calc v p ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ vp0.le vp3 2
      _ = 1 / 9 := by norm_num
  have sq1 : v p ^ 2 * v (D (G k)) < θ * v (D (G k)) := mul_lt_mul_of_pos_right (by linarith) (R0 k)
  have lb : θ * v (D (G k)) < v (H k) := f2_lb h (f2_op ct k) (cl k) (smG k) (vp3.trans (by linarith)) (nt k hk0) nD (ldH k _ sq1) le_rfl
  have vH0 : 0 < v (H k) := (mul_pos (by linarith) (R0 k)).trans lb
  have sq2 : v p ^ 2 * v (D (G k)) < γ * v (H k) := by
    have : γ * (θ * v (D (G k))) < γ * v (H k) := mul_lt_mul_of_pos_left lb γ0
    have : v p ^ 2 * v (D (G k)) ≤ γ * θ * v (D (G k)) := mul_le_mul_of_nonneg_right (by nlinarith) (R0 k).le
    linarith
  have base := ldH k _ sq2
  have ξk0 : ξ₀ / (p : T.KK) ^ k ≠ 0 := div_ne_zero ξ00 (pow_ne_zero _ p0)
  have eφ : ∀ j, (p : T.KK) ^ j * H j / ξ₀ = H j / (ξ₀ / (p : T.KK) ^ j) := fun j => by rw [div_div_eq_mul_div, mul_comm]
  refine ⟨div_mem (mul_mem (pow_mem (_root_.natCast_mem _ p) k) (HL k)) (ξL k), ⟨l k, al k, ?_⟩, ?_⟩
  · have e1 : (p : T.KK) ^ k * H k / ξ₀ * ξ / (p : T.KK) ^ k = H k * ξ / ξ₀ := by
      have := pow_ne_zero k p0
      field_simp
    have vH' : v (H k * ξ / ξ₀) = v (H k) := by rw [map_div₀, map_mul, vξ₀, mul_div_cancel_right₀ _ vξ.ne']
    rw [e1, vH']
    refine ⟨cl k, base.2.mono fun m a y' ky => ?_⟩
    have d : v (H k * ξ / ξ₀ - H k) < γ * v (H k) := by
      rw [show H k * ξ / ξ₀ - H k = H k * ((ξ - ξ₀) / ξ₀) by field_simp, map_mul, map_div₀, vξ₀, mul_comm γ, v.map_sub]
      exact mul_lt_mul_of_pos_left ((div_lt_iff₀ vξ).2 e0) vH0
    rw [← sub_sub_sub_cancel_right _ _ (H k)]
    exact CurveTowers.F.abv_sub_lt_of_lt hv (a y' ky) d
  · obtain ⟨W, hW'⟩ : ∃ W, W = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) (Z (k + 1)) := ⟨_, rfl⟩
    have hW : Km T ζ (l k) 2 W := hW' ▸ f2_tr t1 hz nc (al k) (al (k + 1)) (hZ (k + 1))
    obtain ⟨n, hn⟩ : ∃ n, n = ∏ i ∈ Finset.range p, (σ k ^ i) (Z (k + 1) ^ p ^ 2) := ⟨_, rfl⟩
    have en : n = W ^ p ^ 2 := by
      rw [hn, hW', ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [aut_pow_apply_eq_action_generator_pow (hσ k)]; exact map_pow _ _ _
    have nL : n ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := en ▸ kummer_generator_pow_mem_fixedField hz hW
    have n0 : n ≠ 0 := en ▸ pow_ne_zero _ hW.1
    have eN : D n / n = (p : T.KK) ^ 2 * D W / W := by rw [en, f2_lp D hW.1, Nat.cast_pow]
    have dN : v (D n / n - H k) < γ * v (H k) := by
      have := (val_sub_lt_max_of_leafData h (f2_op ct k) (leafData_logDeriv_kummer_root h (f2_op ct k) (cl k) (smG k) hW (r := γ * v (H k)) (by rwa [map_mul, map_pow])) base).2
      rwa [max_self, ← eN] at this
    have ypL : y k ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := by
      rw [(sp k).2.2.2.2.1]
      exact add_mem (one_mem _) (IntermediateField.smul_mem _ (smG k).1.1)
    have fm : Z (k + 1) ^ p ^ 2 ∈ (fx (Qb p) T.af (CyclicTowerLevel₂ τ k))⟮y k⟯ := by
      have : Z (k + 1) ^ p ^ 2 ∈ (fx (Qb p) T.af (CyclicTowerLevel₂ τ k))⟮y k⟯.restrictScalars (Qb p) := (ad k).symm ▸ ZL (k + 1)
      exact this
    have M := mp p T.KK v D _ Y.odd hv hc rfl (ζ 1) (η k) (G k) (y k) (w k) (σ k) (v (D (G k))) (sp k)
      (mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) (CurveTowers.F.g2_nz z1).1.le).trans (by exact_mod_cast hp.one_lt.le)) (by positivity)) _ fm n hn (f2_sz (smG k) nL n0)
      (by rw [← f2_lp D (y0 k) p]; exact f2_sz (smG k) ypL (pow_ne_zero _ (y0 k)))
    rw [mul_div_assoc (p : T.KK) (D (Z (k + 1) ^ p ^ 2)), ← eH (k + 1)] at M
    have M' : v ((p * H (k + 1)) ^ p - (p * D (y k) / y k) ^ (p - 1) * (D n / n)) ≤ (γ * v (D (G k))) ^ p := by
      refine M.trans ?_
      rcases le_or_gt 0 c with c0 | c0
      · exact pow_le_pow_left₀ (mul_nonneg c0 (R0 k).le) (mul_le_mul_of_nonneg_right cγ (R0 k).le) p
      · exact ((hp.odd_of_ne_two Y.odd).pow_nonpos (mul_nonpos_of_nonpos_of_nonneg c0.le (R0 k).le)).trans (by positivity)
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    have r0 := rr0 k
    have g1 : (p : T.KK) ^ (k + 1) * H (k + 1) / ξ₀ = p * H (k + 1) / (ξ₀ / (p : T.KK) ^ k) := by
      rw [div_div_eq_mul_div, pow_succ]; ring
    rw [g1, eφ k]
    generalize ξ₀ / (p : T.KK) ^ k = ξk at *
    generalize hr : v ξk = r at *
    have t1' : (γ * v (D (G k))) ^ p ≤ γ * r ^ (p - 1) * v (H k) := by
      have a1 : γ * v (D (G k)) ≤ θ * r := by
        calc γ * v (D (G k)) ≤ γ * (θ / γ * r) := mul_le_mul_of_nonneg_left Rr γ0.le
          _ = θ * r := by field_simp
      have a2 : (γ * v (D (G k))) ^ (p - 1) ≤ θ * r ^ (p - 1) := by
        calc (γ * v (D (G k))) ^ (p - 1) ≤ (θ * r) ^ (p - 1) := pow_le_pow_left₀ (mul_nonneg γ0.le (R0 k).le) a1 _
          _ = θ ^ (p - 1) * r ^ (p - 1) := mul_pow _ _ _
          _ ≤ θ * r ^ (p - 1) := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by linarith) θ1.le (by omega)) (by positivity)
      calc (γ * v (D (G k))) ^ p = (γ * v (D (G k))) ^ (p - 1) * (γ * v (D (G k))) := (pow_sub_one_mul hp.ne_zero _).symm
        _ ≤ θ * r ^ (p - 1) * (γ * v (D (G k))) := mul_le_mul_of_nonneg_right a2 (mul_nonneg γ0.le (R0 k).le)
        _ = γ * r ^ (p - 1) * (θ * v (D (G k))) := by ring
        _ ≤ γ * r ^ (p - 1) * v (H k) := mul_le_mul_of_nonneg_left lb.le (by positivity)
    have t2 : v ((p * D (y k) / y k) ^ (p - 1) * (D n / n - H k)) ≤ γ * r ^ (p - 1) * v (H k) := by
      rw [map_mul, map_pow, W3]
      calc r ^ (p - 1) * v (D n / n - H k) ≤ r ^ (p - 1) * (γ * v (H k)) := mul_le_mul_of_nonneg_left dN.le (by positivity)
        _ = γ * r ^ (p - 1) * v (H k) := by ring
    have t3 : v (((p * D (y k) / y k) ^ (p - 1) - ξk ^ (p - 1)) * H k) ≤ γ * r ^ (p - 1) * v (H k) := by
      rw [map_mul, hp1]
      exact mul_le_mul_of_nonneg_right (abs_pow_sub_pow_le_of_isNonarchimedean hv r0.le W3.le hr.le W2 (p - 2)) vH0.le
    have tot : v ((p * H (k + 1)) ^ p - ξk ^ (p - 1) * H k) ≤ γ * r ^ (p - 1) * v (H k) := by
      rw [show (p * H (k + 1)) ^ p - ξk ^ (p - 1) * H k = ((p * H (k + 1)) ^ p - (p * D (y k) / y k) ^ (p - 1) * (D n / n)) +
        ((p * D (y k) / y k) ^ (p - 1) * (D n / n - H k) + ((p * D (y k) / y k) ^ (p - 1) - ξk ^ (p - 1)) * H k) by ring]
      exact CurveTowers.F.st_le hv (M'.trans t1') (CurveTowers.F.st_le hv t2 t3)
    have e2 : (p * H (k + 1) / ξk) ^ p - H k / ξk = ((p * H (k + 1)) ^ p - ξk ^ (p - 1) * H k) / ξk ^ p := by
      rw [div_pow, sub_div, ← pow_sub_one_mul hp.ne_zero ξk, mul_div_mul_left _ _ (pow_ne_zero _ ξk0)]
    rw [e2, map_div₀, map_pow, hr, map_div₀, hr, div_le_iff₀ (pow_pos r0 p)]
    calc v ((p * H (k + 1)) ^ p - ξk ^ (p - 1) * H k) ≤ γ * r ^ (p - 1) * v (H k) := tot
      _ = γ * (v (H k) / r) * r ^ p := by
        rw [← pow_sub_one_mul hp.ne_zero r]
        field_simp
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
