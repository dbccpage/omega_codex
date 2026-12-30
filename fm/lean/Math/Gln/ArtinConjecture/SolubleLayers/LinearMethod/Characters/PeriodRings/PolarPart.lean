import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.Correspondence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.L.CharacterCase.PeriodRingComparison
open PadicHodge Blk
open P.DeRhamPeriods₂ hiding cp cob
open P (toPadicComplex₂)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Frame K) {k : ℕ} {T x : Per p ℂ_[p]} {σ : Emb p K} {δ : Kˣ →ₜ* ℂ_[p]ˣ}

theorem ell_eq (σ) : F.ell ℂ_[p] σ = F.l σ := by
  have c : Blk.cp p ℂ_[p] = .id _ := RingHom.ext (UniformSpace.Completion.ext' (isHom_scalarMap p ℂ_[p]).cont continuous_id cp_coe_eq_algebraMap)
  simp only [Frame.ell, c, Per.map_id]

theorem nw_eq_prod_recip (w : weil K) : nw w.1 = ∏ σ : Emb p K, σ (recip w) := by
  rw [← Algebra.norm_eq_prod_embeddings, algNorm_recip, mul_comm, map_mul, map_zpow₀, map_natCast]; rfl

variable (T) in
def IsT₀ : Prop := res₀ T = ev (tB p _) ∧ ∀ w : Weil p, w • T = toPadicComplex₂ (nw w) • T

def IsCyclotomicPeriod (z : P.Roots p) (T : Per p ℂ_[p]) : Prop :=
  (∀ w : Weil p, w • T = toPadicComplex₂ (nw w) • T) ∧ ∃ u, fontaineMapCircle u = 1 ∧ res₀ T = res₀ (Per.inf _ (tm (C.ExponentialPeriods.zeta z) - 1)) * u

theorem IsT₀.isT (h : IsT₀ T) (z : P.Roots p) : IsCyclotomicPeriod z (omC z • T) := by
  obtain ⟨y, e, t⟩ := (lead_iff z (j := 1) (Ω := omC z)).2 (by rw [pow_one, div_self (omC_ne_zero z)]; exact leadingTerm_tt_one _)
  have l : HasLeadingTerm₂ 1 (ai (tm (C.ExponentialPeriods.zeta z) - 1)) (omC z) := ⟨y, by
    change C.ExponentialPeriods.mu z = _ * algebraMap _ _ y
    rw [← e, Nat.cast_one]; linear_combination -C.ExponentialPeriods.mu z * tt_neg (p := p) 1, t⟩
  have v : θ p (tm (C.ExponentialPeriods.zeta z) - 1) = 0 := Subtype.ext ((Ld_zero_ai_theta _).unique (fil_succ.1 l.mem))
  rw [map_sub, map_one, sub_eq_zero, theta_teichmuller_eq_untilt₂] at v
  obtain ⟨u, (hu : _ = BreuilKisin.iB ℤ_[p] _ * u)⟩ := (t_set (A := ℤ_[p]) _ ⟨_, v, fun o => l.ne (omC_ne_zero z) (by simp [o, tm]), rfl⟩).symm.dvd
  refine ⟨fun w => by rw [smul_comm, h.2, smul_comm], omC z • ev u, ?_, by rw [map_smul, h.1, hu, map_mul, eval_ainfMap, mul_smul_comm]⟩
  rw [map_smul]
  refine (l.mul (ld_dr_fontaineMap_ev u)).unique ?_
  rw [← dr_iB_eq_ai, ← map_mul, ← hu, ← pow_one (tB p _), dr_tB_pow]; exact leadingTerm_tt_one _

variable (p2 : p ≠ 2)
include p2 F

theorem IsT₀.prod (h : IsT₀ T) : ∃ a : ℂ_[p], a ≠ 0 ∧ T = a • ∏ σ, F.l σ := by
  refine ((F.eigen_iff p2 (k := 1) T).1 fun w => by simp [h.2, nw_eq_prod_recip]).imp fun a e => ⟨fun z => ?_, by simpa [ell_eq] using e⟩
  have d := t_dvd_xi p2
  rw [← h.1, e, z, zero_smul, map_zero, zero_dvd_iff, eval_ainfMap, map_eq_zero_iff _ (Per.res_injective _), xi, map_sub, sub_eq_zero, inf_teichmuller₂] at d
  have b := norm_mon_le (J := .pure 1) (algebraMap _ (Cfl p) (pb p)) 1 (M := ‖(p : ℂ_[p])‖ ^ p) (by positivity) (by simp [-NonemptyInterval.pure_one, tiltNorm_pFlat₄])
  rw [← d, map_one, mul_one, map_natCast, map_natCast, ← map_natCast (algebraMap ℂ_[p] (Ann p ℂ_[p] _)), Ann.norm_algebraMap] at b
  exact b.not_gt (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 p_ne) norm_p hp.out.one_lt)

theorem IsT₀.reg (h : IsT₀ T) : IsRegular (res₀ T) := by
  obtain ⟨a, n, rfl⟩ := h.prod F p2
  rw [map_smul, map_prod, Algebra.smul_def]
  exact (n.isUnit.map _).isRegular.mul (.prod fun σ _ => (F.exists_retraction (R := ℂ_[p]) p2 σ (.pure 0)).elim fun q e =>
    ell_eq F σ ▸ isLeftRegular_iff_isRegular.1 (Function.LeftInverse.injective (g := q) e))

theorem exists_isT (z : P.Roots p) : ∃! T, IsCyclotomicPeriod z T := by
  obtain ⟨T, (h : IsT₀ T)⟩ := exists_t p
  refine ⟨_, h.isT z, fun T' ⟨e, v, v1, v2⟩ => ?_⟩
  obtain ⟨-, u, u1, u2⟩ := h.isT z
  obtain ⟨a, n, f⟩ := h.prod F p2
  obtain ⟨c, rfl⟩ : ∃ c : ℂ_[p], T' = c • omC z • T := ((F.eigen_iff p2 (k := 1) T').1 fun w => by simp [e, nw_eq_prod_recip]).elim fun b g =>
    ⟨b / (omC z * a), by rw [g, f, smul_smul (omC z), smul_smul, div_mul_cancel₀ _ (mul_ne_zero (omC_ne_zero z) n)]; simp [ell_eq]⟩
  have : c • omC z • u = omC z • v := (h.reg F p2).left (by
    simp only [map_smul] at u2 v2
    simp only [Algebra.smul_def] at u2 v2 ⊢; linear_combination u * v2 - v * u2)
  rw [show c = 1 by simpa [u1, v1, omC_ne_zero z] using congrArg fontaineMapCircle this, one_smul]

theorem IsT₀.factor (h : IsT₀ T) (σ) : ∃ m, fontaineMap m ≠ 0 ∧ T = F.pt σ • F.l σ * m := by
  classical
  obtain ⟨a, n, e⟩ := h.prod F p2
  have z := (map_ne_zero toPadicComplex₂).2 (nw_ne_zero (F.pt σ))
  refine ⟨(toPadicComplex₂ (nw (F.pt σ)))⁻¹ • a • ∏ τ ∈ {σ}ᶜ, F.pt σ • F.l τ, ?_, ?_⟩
  · rw [map_smul, map_smul, ← fontaineMapCircle_res, map_prod, map_prod]
    exact mul_ne_zero (inv_ne_zero z) (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun τ m =>
      (fontaineMapCircle_res _).trans_ne ((F.per_eq_zero p2 σ τ).not.2 (by simpa using m))))
  · rw [mul_smul_comm, mul_smul_comm, eq_inv_smul_iff₀ z, ← h.2, e, smul_comm, Finset.smul_prod', Fintype.prod_eq_mul_prod_compl σ]

omit p2 in
theorem polar_one (h : ∀ w : weil K, F.l σ ∣ (δ (recip w) : ℂ_[p]) • w.1 • x - x) : ∃ c, F.IsPolar (δ * emb ℂ_[p] σ) σ 1 x c := by
  choose c e using h
  refine ⟨fun w _ => c w, fun w => ?_⟩
  rw [pow_one, pow_one, ell_eq, ← e, map_inv₀, ← emb_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, mul_inv_cancel_right₀ (Units.ne_zero _)]

theorem pow_dvd (r : IsRegular (res₀ (F.pt σ • F.l σ))) {y} (n : fontaineMapCircle y ≠ 0) (d : res₀ (F.pt σ • F.l σ) ^ k ∣ res₀ (F.pt σ • x) * y)
    (h : ∀ w : weil K, F.l σ ^ k ∣ (δ (recip w) : ℂ_[p]) • w.1 • x - x) : F.l σ ^ k ∣ x := by
  induction k generalizing δ x with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ'] at d h ⊢
    obtain ⟨c, P⟩ := polar_one F fun w => dvd_of_mul_right_dvd (h w)
    have z := map_dvd fontaineMapCircle (dvd_of_mul_right_dvd d)
    rw [fontaineMapCircle_res, ← Frame.per, (F.per_eq_zero p2 σ σ).2 rfl, zero_dvd_iff, map_mul, fontaineMapCircle_res, mul_eq_zero_iff_right n] at z
    obtain ⟨x, rfl⟩ := F.ell_dvd_of_isPolar p2 P z
    have i := (F.isClosedEmbedding_mul (R := ℂ_[p]) p2 σ).injective
    rw [ell_eq] at d h i ⊢
    refine mul_dvd_mul_left _ (ih (δ := δ * emb ℂ_[p] σ) (Exists.imp (fun c e => r.left ?_) d) fun w => Exists.imp (fun c e => i ?_) (h w))
    · simpa only [smul_mul', map_mul, mul_assoc] using e
    · rw [smul_mul', F.smul_l, smul_mul_assoc, smul_smul, ← mul_smul_comm, ← mul_sub, mul_assoc] at e; exact e

set_option maxHeartbeats 800000 in
theorem IsT₀.polar (h : IsT₀ T) {m} (hm : T = F.pt σ • F.l σ * m) {μ b c Ω} (Q : Pole K.fixingSubgroup μ (gal (F.pt σ)) (-k) b c Ω)
    (hδ : ∀ w : weil K, toPadicComplex₂ (μ (gal w.1) : Qp p) = δ (recip w)) :
    ∃ S, (F.IsPolar δ σ k S fun w _ => algebraMap ℂ_[p] _ (toPadicComplex₂ (c (gal w.1)))) ∧ fontaineMap m ^ k * fontaineMap (F.pt σ • S) = Ω := by
  have f : ∀ t, P.DeRhamPeriods₂.cp t b ∈ Fil p (-k) := (mul_left_surjective (gal (F.pt σ))).forall.2 fun g => by
    by_cases m : g ∈ K.fixingSubgroup
    · rw [← fil_smul_iff (μ g).ne_zero, sub_eq_iff_eq_add.1 (Q.ex.eq g m _)]; exact add_mem (fil_le (leadingTerm_zero_al _).mem Q.neg.le) Q.ld.mem
    · exact fil_le (Q.only _ (by rwa [inv_mul_cancel_left])) Q.neg.le
  obtain ⟨x, hx⟩ := transfer Q.ex.mem f
  have nz := fun w : Weil p => pow_ne_zero k (nw_ne_zero w)
  have hx' := fun w => (hx w).smul (nw w ^ k)⁻¹
  simp only [← mul_assoc, ← map_mul al, inv_mul_cancel₀ (nz _), map_one, one_mul] at hx'
  have E : ∀ w : weil K, (δ (recip w) : ℂ_[p]) • toPadicComplex₂ (nw w.1 ^ k)⁻¹ • w.1 • x = x + toPadicComplex₂ (c (gal w.1)) • T ^ k := fun w => Per.res_injective (.pure 0) (by
    simpa only [map_add, map_smul, map_pow, one_smul, ← h.1, hδ] using
      ((hx' w.1).smul (μ (gal w.1))).eq ((hx 1).add (.pure (c (gal w.1)) (tB p _ ^ k))) fun t => by
        rw [dr_tB_pow, ← Q.ex.eq (gal w.1) w.2 t]; simp [nw, cyclotomicCharacter_map_one]; ring)
  have R := h.reg F p2
  have r : IsRegular T := isLeftRegular_iff_isRegular.1 fun a b e => Per.res_injective (.pure 0) (R.left (by simpa only [map_mul] using congrArg res₀ e))
  obtain ⟨S, hS⟩ : T ^ k ∣ F.l σ ^ k * x := by
    obtain ⟨a, n, e⟩ := h.prod F p2
    rw [e, Algebra.smul_def, mul_pow, ((n.isUnit.map _).pow k).mul_left_dvd, ← Finset.prod_pow]
    refine Fintype.prod_dvd_of_coprime (fun σ τ n => IsCoprime.pow (by simpa only [ell_eq] using F.isCoprime_ell (R := ℂ_[p]) p2 σ n)) fun τ => ?_
    obtain rfl | ne := eq_or_ne τ σ
    · exact dvd_mul_right _ _
    obtain ⟨u, ne⟩ := DFunLike.ne_iff.1 ne
    obtain ⟨y, y0, d⟩ := (hx (F.pt τ)).near (k := k) p2 ne (fun t => fil_smul _ (fil_le (fil_mul (fil_σ t (leadingTerm_tt_one k).mem) (f _)) (by omega)))
      fun t n => fil_smul _ (fil_le (fil_mul (fil_σ t (leadingTerm_tt_one k).mem) (Q.only _ fun m => n (by
        rw [← F.gal_pt, ← F.gal_pt]; exact (gal (F.pt σ)).symm_apply_eq.1 (m u)))) (by omega))
    obtain ⟨v, -, hv⟩ := h.factor F p2 τ
    rw [← h.1] at d
    rw [hv, map_mul] at R d
    refine (pow_dvd F p2 (δ := δ * ((∏ σ, emb ℂ_[p] σ) ^ k)⁻¹) R.of_mul_left y0 ((pow_dvd_pow_of_dvd (dvd_mul_right _ _) k).trans d) fun w => ?_).mul_left _
    obtain ⟨V, hV⟩ : ∃ V : (Kˣ →ₜ* ℂ_[p]ˣ) →* ℂ_[p], ∀ δ, V δ = δ (recip w) := ⟨⟨⟨fun δ => δ (recip w), rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
    rw [← hV, show V (δ * ((∏ σ, emb ℂ_[p] σ) ^ k)⁻¹) = δ (recip w) * toPadicComplex₂ (nw w.1 ^ k)⁻¹ by
      rw [map_mul, map_inv, map_pow, map_prod]; simp only [hV, nw_eq_prod_recip, emb_apply, map_inv₀, map_pow, map_prod], mul_smul, E, add_sub_cancel_left, e]
    exact dvd_smul_of_dvd _ (pow_dvd_pow_of_dvd (dvd_smul_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ τ))) k)
  have W : ∀ w : Weil p, T ^ k * w • S = (w • F.l σ) ^ k * toPadicComplex₂ (nw w ^ k)⁻¹ • w • x := fun w => by
    rw [mul_smul_comm (toPadicComplex₂ _), map_inv₀, eq_inv_smul_iff₀ ((map_ne_zero _).2 (nz w)), ← smul_pow', ← smul_mul', hS, smul_mul' w, smul_pow', h.2,
      smul_pow, map_pow, smul_mul_assoc]
  refine ⟨S, fun w => (r.pow k).left ?_, ?_⟩
  · have l := F.smul_ell (R := ℂ_[p]) σ w
    rw [ell_eq] at l
    dsimp only
    rw [mul_sub, mul_smul_comm, W, l, smul_pow, smul_mul_assoc, smul_smul, map_inv₀, map_pow, ← emb_apply,
      inv_mul_cancel_right₀ (pow_ne_zero _ (Units.ne_zero _)), ← mul_smul_comm, E, ← hS, ell_eq, Algebra.smul_def]; ring
  · have e := W (F.pt σ)
    rw [hm] at r e
    rw [mul_pow, mul_assoc] at e
    have l := (hx' (F.pt σ)).ld
    rw [← map_smul res₀, ← (r.of_mul_left.pow k).left e] at l
    simp only [map_mul, map_pow, fontaineMapCircle_res, σD_one, one_mul] at l
    exact l.unique (by simpa using (leadingTerm_tt_one k).mul Q.ld)

theorem wt_of_polar {S c} (h : F.IsPolar δ σ (k + 1) S c) (n : fontaineMap (F.pt σ • S) ≠ 0) : wt δ σ = (k + 1 : ℕ) := by
  classical
  obtain ⟨η, e⟩ : ∃ η : Kˣ →ₜ* ℂ_[p]ˣ, ∀ u, (η u : ℂ_[p]) = δ u * algebraMap (Qp p) _ (σ u ^ (k + 1))⁻¹ := ⟨δ * (emb ℂ_[p] σ ^ (k + 1))⁻¹, fun u => by
    let V : (Kˣ →ₜ* ℂ_[p]ˣ) →* ℂ_[p] := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
    change V (δ * (emb ℂ_[p] σ ^ (k + 1))⁻¹) = _
    rw [map_mul, map_inv, map_pow, map_inv₀, map_pow]; rfl⟩
  obtain ⟨c', P⟩ := polar_one F (σ := σ) (δ := η) (x := S) fun w => by rw [e, ← h w, ell_eq, pow_succ', mul_assoc]; exact dvd_mul_right _ _
  have s : Shift (Pi.single σ k) δ (η * emb ℂ_[p] σ) := fun u => by
    rw [Fintype.prod_eq_single σ fun τ n => by simp [n], Pi.single_eq_same, ContinuousMonoidHom.mul_apply, Units.val_mul, e, map_inv₀, map_pow, map_pow,
      ← emb_apply, mul_assoc, ← pow_succ', inv_mul_cancel_right₀ (pow_ne_zero _ (Units.ne_zero _))]
  rw [s.wt_eq, sub_eq_zero.1 ((mul_eq_zero_iff_right n).1 ((F.exists_isPolar_iff p2 _).1 ⟨_, _, P, rfl⟩))]
  simp [add_comm]

end ArtinSoluble.L.CharacterCase.PeriodRingComparison
