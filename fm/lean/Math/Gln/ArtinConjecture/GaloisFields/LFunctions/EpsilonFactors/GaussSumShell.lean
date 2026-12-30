import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5e_gauss
open LocalCorrespondence
variable {y : LocalCorrespondence.LF}

def ent (k : RamanujanSelberg.KO y.v 1) : y.K := k.1.val 0 0
def dt (k : RamanujanSelberg.KO y.v 1) : y.Kˣ := GeneralLinearGroup.det k.1

theorem det_val_eq_entry (k : RamanujanSelberg.KO y.v 1) : (dt k : y.K) = ent k := Matrix.det_fin_one _

theorem ent_norm (k : RamanujanSelberg.KO y.v 1) : ‖ent k‖ = 1 := by
  have h : k.1 ∈ SymplecticTransfer.IntegralGLSubgroup y.v (Fin 1) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact k.2
  have := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).2
  rwa [Matrix.det_fin_one] at this

theorem ent_mul (a b : RamanujanSelberg.KO y.v 1) : ent (a * b) = ent a * ent b := by
  simp [ent, Matrix.mul_apply]

theorem det_map_mul (a b : RamanujanSelberg.KO y.v 1) : dt (a * b) = dt a * dt b := map_mul _ _ _

theorem exists_maximalCompact_det_eq (u : y.Kˣ) (hu : ‖(u : y.K)‖ = 1) : ∃ Z : RamanujanSelberg.KO y.v 1, dt Z = u := by
  let M : Matrix (Fin 1) (Fin 1) y.K := fun _ _ => (u : y.K)
  have hM : M.det ≠ 0 := by rw [Matrix.det_fin_one]; exact u.ne_zero
  have h : GeneralLinearGroup.mkOfDetNeZero M hM ∈ RamanujanSelberg.KO y.v 1 := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGL_iff_norm_det]
    refine ⟨fun i j => ?_, ?_⟩
    · show ‖(u : y.K)‖ ≤ 1
      exact hu.le
    · show ‖M.det‖ = 1
      rw [Matrix.det_fin_one]; exact hu
  refine ⟨⟨_, h⟩, ?_⟩
  ext
  rw [det_val_eq_entry]; rfl

theorem ent_cont : Continuous (ent (y := y)) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0

section norms
variable {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ)
include h

theorem p_lt : ‖(ϖ : y.K)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem p_eq : ‖(ϖ : y.K)‖ = (y.q : ℝ)⁻¹ := by
  have h := h
  unfold RamanujanSelberg.Unif at h
  rw [NumberField.FinitePlace.norm_def, h]
  have hne : WithZero.exp (-1 : ℤ) ≠ 0 := WithZero.exp_ne_zero
  have e : Multiplicative.toAdd (WithZero.unzero hne) = -1 := by
    rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
  rw [WithZeroMulInt.toNNReal_neg_apply _ hne, e]
  simp [LocalCorrespondence.LF.q]

theorem disc {d : y.K} (n : ℕ) (hd : ‖(ϖ : y.K) ^ (n + 1)‖ < ‖d‖) : ‖(ϖ : y.K) ^ n‖ ≤ ‖d‖ := by
  have d0 : d ≠ 0 := by rintro rfl; rw [norm_zero] at hd; exact absurd hd (not_lt.2 (norm_nonneg _))
  rw [Valued.toNormedField.norm_lt_iff] at hd
  rw [Valued.toNormedField.norm_le_iff]
  obtain ⟨e, he⟩ : ∃ e, Valued.v d = WithZero.exp e :=
    ⟨_, (WithZero.exp_log ((Valued.v : Valuation y.K _).ne_zero_iff.2 d0)).symm⟩
  rw [map_pow, h, ← WithZero.exp_nsmul, he, WithZero.exp_lt_exp] at hd
  rw [map_pow, h, ← WithZero.exp_nsmul, he, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hd ⊢
  omega

end norms

def gi (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) (c : y.K) (k : RamanujanSelberg.KO y.v 1) : ℂ :=
  ((ω (dt k) : ℂ))⁻¹ * (D.ψ (c * ent k) : ℂ)

theorem gi_shift (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) (c : y.K) (Z k : RamanujanSelberg.KO y.v 1) :
    gi D ω c (Z * k) = ((ω (dt Z) : ℂ))⁻¹ * gi D ω (c * ent Z) k := by
  simp only [gi, ent_mul, det_map_mul, map_mul, Units.val_mul, mul_inv, mul_assoc]

theorem compactSpace_glOne_maximalCompact : CompactSpace (RamanujanSelberg.KO y.v 1) := by
  have : IsCompact ((RamanujanSelberg.KO y.v 1 : Subgroup (GL (Fin 1) y.K)) : Set (GL (Fin 1) y.K)) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  exact isCompact_iff_compactSpace.1 this

theorem int_shift (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) (c : y.K) (Z : RamanujanSelberg.KO y.v 1) :
    ∫ k, gi D ω c k ∂D.dk 1 = ((ω (dt Z) : ℂ))⁻¹ * ∫ k, gi D ω (c * ent Z) k ∂D.dk 1 := by
  haveI : BorelSpace (RamanujanSelberg.KO y.v 1) := ⟨rfl⟩
  haveI := D.haarK 1
  rw [← integral_mul_left_eq_self (fun k => gi D ω c k) Z, ← integral_const_mul]
  simp only [gi_shift]

theorem int_zero (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) {f : ℕ} (hψ : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ)
    (hω : ArtinGalois.EllipticWhittakerLocal.HasConductorExponent D.ϖ f ω) {c : y.K} (hc : ‖c‖ ≤ ‖(D.ϖ : y.K)‖ ^ (1 - (f : ℤ))) :
    ∫ k, gi D ω c k ∂D.dk 1 = 0 := by
  obtain ⟨hf, -, z, hz1, hz2, hz3⟩ := hω
  obtain ⟨Z, rfl⟩ := exists_maximalCompact_det_eq z hz1
  have e : ∀ k, gi D ω (c * ent Z) k = gi D ω c k := by
    intro k
    have : D.ψ (c * ent k * (ent Z - 1)) = 1 := by
      apply hψ.1
      rw [norm_mul, norm_mul, ent_norm, mul_one]
      unfold ArtinGalois.EllipticPrimeRank.Congr at hz2
      rw [det_val_eq_entry, norm_pow] at hz2
      calc _ ≤ ‖(D.ϖ : y.K)‖ ^ (1 - (f : ℤ)) * ‖(D.ϖ : y.K)‖ ^ (f - 1) :=
            mul_le_mul hc hz2 (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _)
        _ = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (norm_ne_zero_iff.2 D.ϖ.ne_zero),
              show (1 - (f : ℤ)) + ((f - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    simp only [gi]
    rw [show c * ent Z * ent k = c * ent k + c * ent k * (ent Z - 1) by ring, AddChar.map_add_eq_mul, this, mul_one]
  have h := int_shift D ω c Z
  simp only [e] at h
  have : ((ω (dt Z) : ℂ))⁻¹ ≠ 1 := fun h1 => hz3 (Units.ext (inv_eq_one.1 h1))
  by_contra hne
  exact this ((mul_eq_right₀ hne).1 h.symm)

theorem omega_cont (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) {f : ℕ} (hω : ArtinGalois.EllipticWhittakerLocal.HasConductorExponent D.ϖ f ω) :
    Continuous fun k : RamanujanSelberg.KO y.v 1 => ((ω (dt k) : ℂ))⁻¹ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 (fun k => ?_) |>.continuous
  have hr : 0 < ‖(D.ϖ : y.K) ^ f‖ := norm_pos_iff.2 (pow_ne_zero _ D.ϖ.ne_zero)
  filter_upwards [(ent_cont (y := y)).continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (ent k) hr)] with k' hk'
  have h1 : ω (dt k' * (dt k)⁻¹) = 1 := by
    apply hω.2.1
    unfold ArtinGalois.EllipticPrimeRank.Congr
    rw [Units.val_mul, Units.val_inv_eq_inv_val, det_val_eq_entry, det_val_eq_entry]
    have h0 : ent k ≠ 0 := norm_ne_zero_iff.1 (by rw [ent_norm]; exact one_ne_zero)
    rw [show ent k' * (ent k)⁻¹ - 1 = (ent k' - ent k) * (ent k)⁻¹ by field_simp, norm_mul, norm_inv, ent_norm,
      inv_one, mul_one]
    simpa [dist_eq_norm] using hk'
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [h1]

theorem gi_int (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) {f : ℕ} (hω : ArtinGalois.EllipticWhittakerLocal.HasConductorExponent D.ϖ f ω) (c : y.K) :
    Integrable (gi D ω c) (D.dk 1) := by
  haveI : BorelSpace (RamanujanSelberg.KO y.v 1) := ⟨rfl⟩
  haveI := D.haarK 1
  haveI := compactSpace_glOne_maximalCompact (y := y)
  exact ((omega_cont D ω hω).mul (continuous_subtype_val.comp
    (D.cont.comp (continuous_const.mul ent_cont)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def ball (r : ℝ) (hr : 0 ≤ r) : AddSubgroup y.K where
  carrier := {a | ‖a‖ ≤ r}
  zero_mem' := by simpa using hr
  add_mem' := fun {a b} ha hb => le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  neg_mem' := by simp

theorem ball_open (r : ℝ) (hr : 0 < r) : IsOpen ((ball (y := y) r hr.le : Set y.K)) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  exact Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 hr) fun a ha => by
    show ‖a‖ ≤ r
    simpa using ha

theorem ball_compact : CompactSpace (ball (y := y) 1 zero_le_one) :=
  isCompact_iff_compactSpace.1 (by simpa [ball, Metric.closedBall] using isCompact_closedBall (0 : y.K) 1)

theorem gauss_ne (D : LocalCorrespondence.Ms y) (ω : y.Kˣ →* ℂˣ) {f : ℕ} (hψ : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ)
    (hω : ArtinGalois.EllipticWhittakerLocal.HasConductorExponent D.ϖ f ω) :
    ∫ k, gi D ω ((D.ϖ : y.K) ^ (-(f : ℤ))) k ∂D.dk 1 ≠ 0 := by
  intro hG
  haveI : BorelSpace (RamanujanSelberg.KO y.v 1) := ⟨rfl⟩
  haveI := D.haarK 1
  haveI := compactSpace_glOne_maximalCompact (y := y)
  have hϖ0 : (D.ϖ : y.K) ≠ 0 := D.ϖ.ne_zero
  set c0 : y.K := (D.ϖ : y.K) ^ (-(f : ℤ)) with hc0
  have hcp : c0 * (D.ϖ : y.K) ^ f = 1 := by
    rw [hc0, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hϖ0)]
  have hr : 0 < ‖(D.ϖ : y.K) ^ f‖ := norm_pos_iff.2 (pow_ne_zero _ hϖ0)
  have hall : ∀ a : y.K, ‖a‖ ≤ 1 → ∫ k, gi D ω (c0 * a) k ∂D.dk 1 = 0 := by
    intro a ha
    rcases eq_or_lt_of_le ha with ha | ha
    · have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
      obtain ⟨Z, hZ⟩ := exists_maximalCompact_det_eq (Units.mk0 a ha0) ha
      have h := int_shift D ω c0 Z
      rw [hG, eq_comm, mul_eq_zero, ← det_val_eq_entry, hZ] at h
      exact h.resolve_left (inv_ne_zero (Units.ne_zero _))
    · refine int_zero D ω hψ hω ?_
      have hap : ‖a‖ ≤ ‖(D.ϖ : y.K)‖ := by
        by_contra hh
        have := disc D.unif (d := a) 0 (by simpa using not_le.1 hh)
        simp only [pow_zero, norm_one] at this
        exact absurd ha (not_lt.2 this)
      rw [norm_mul, hc0, norm_zpow, show (1 : ℤ) - f = -(f : ℤ) + 1 by ring,
        zpow_add₀ (norm_ne_zero_iff.2 hϖ0), zpow_one]
      exact mul_le_mul_of_nonneg_left hap (zpow_nonneg (norm_nonneg _) _)
  let A := ball (y := y) 1 zero_le_one
  let H : AddSubgroup A := (ball (y := y) ‖(D.ϖ : y.K) ^ f‖ hr.le).comap A.subtype
  haveI : CompactSpace A := ball_compact
  haveI : Finite (A ⧸ H) := AddSubgroup.quotient_finite_of_isOpen H ((ball_open _ hr).preimage continuous_subtype_val)
  letI : Fintype (A ⧸ H) := Fintype.ofFinite _
  let r : A ⧸ H → y.K := fun t => c0 * ((Quotient.out t : A) : y.K)
  have hsum : ∀ k, (∑ t, (D.ψ (-r t) : ℂ) * gi D ω (r t) k) =
      Set.indicator {k | ‖ent k - 1‖ ≤ ‖(D.ϖ : y.K) ^ f‖} (fun _ => (Fintype.card (A ⧸ H) : ℂ)) k := by
    intro k
    have e : ∀ t, (D.ψ (-r t) : ℂ) * gi D ω (r t) k = ((ω (dt k) : ℂ))⁻¹ * (D.ψ (r t * (ent k - 1)) : ℂ) := by
      intro t
      rw [show r t * (ent k - 1) = -r t + r t * ent k by ring, AddChar.map_add_eq_mul, Circle.coe_mul]
      simp only [gi]; ring
    simp only [e, ← Finset.mul_sum]
    have hd1 : ‖ent k - 1‖ ≤ 1 := by
      refine le_trans (IsUltrametricDist.norm_add_le_max (ent k) (-1)) ?_ |>.trans' (le_of_eq (by rw [sub_eq_add_neg]))
      simp [ent_norm]
    by_cases hk : ‖ent k - 1‖ ≤ ‖(D.ϖ : y.K) ^ f‖
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_pos hk]
      have h1 : ω (dt k) = 1 := hω.2.1 _ (by unfold ArtinGalois.EllipticPrimeRank.Congr; rw [det_val_eq_entry]; exact hk)
      have h2 : ∀ t, D.ψ (r t * (ent k - 1)) = 1 := fun t => hψ.1 _ (by
        rw [norm_mul, norm_mul]
        have : ‖c0‖ * ‖(D.ϖ : y.K) ^ f‖ = 1 := by rw [← norm_mul, hcp, norm_one]
        calc _ ≤ ‖c0‖ * 1 * ‖(D.ϖ : y.K) ^ f‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Quotient.out t : A).2 (norm_nonneg _)) hk (norm_nonneg _)
                (by positivity)
          _ = 1 := by rw [mul_one, this])
      simp [h1, h2]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_neg hk]
      refine mul_eq_zero_of_right _ ?_
      set d := ent k - 1 with hd
      obtain ⟨b, hb, hb1⟩ := hψ.2
      have d0 : d ≠ 0 := fun h0 => hk (by rw [h0, norm_zero]; exact hr.le)
      have hdl : ‖(D.ϖ : y.K) ^ (f - 1)‖ ≤ ‖d‖ := disc D.unif _ (by rw [Nat.sub_add_cancel hω.1]; exact not_le.1 hk)
      have ha : ‖b * (D.ϖ : y.K) ^ f / d‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.2 d0), norm_mul]
        refine le_trans ?_ hdl
        have hq : 0 < ‖(D.ϖ : y.K)‖ := norm_pos_iff.2 hϖ0
        calc ‖b‖ * ‖(D.ϖ : y.K) ^ f‖ ≤ ‖(D.ϖ : y.K)‖⁻¹ * ‖(D.ϖ : y.K) ^ f‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [p_eq D.unif, inv_inv]; exact hb
          _ = _ := by
              rw [norm_pow, norm_pow, ← Nat.sub_add_cancel hω.1, pow_succ, Nat.add_sub_cancel]
              field_simp
      let a0 : A := ⟨_, ha⟩
      let F : A → ℂ := fun a => (D.ψ (c0 * (a : y.K) * d) : ℂ)
      have Fadd : ∀ a a', F (a + a') = F a * F a' := fun a a' => by
        simp only [F, AddSubgroup.coe_add, mul_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
      have FH : ∀ a ∈ H, F a = 1 := by
        intro a haH
        have : D.ψ (c0 * (a : y.K) * d) = 1 := hψ.1 _ (by
          rw [norm_mul, norm_mul]
          calc _ ≤ ‖c0‖ * ‖(D.ϖ : y.K) ^ f‖ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left haH (norm_nonneg _)) hd1 (norm_nonneg _) (by positivity)
            _ = 1 := by rw [mul_one, ← norm_mul, hcp, norm_one])
        simp [F, this]
      have Fout : ∀ a : A, F (Quotient.out (a : A ⧸ H)) = F a := by
        intro a
        have hm : -a + Quotient.out (a : A ⧸ H) ∈ H := QuotientAddGroup.eq.1 (Quotient.out_eq _).symm
        rw [← add_neg_cancel_left a (Quotient.out (a : A ⧸ H)), Fadd, FH _ hm, mul_one]
      have hF0 : F a0 ≠ 1 := by
        have : c0 * (a0 : y.K) * d = b := by
          show c0 * (b * (D.ϖ : y.K) ^ f / d) * d = b
          rw [mul_assoc, div_mul_cancel₀ _ d0, mul_left_comm, hcp, mul_one]
        simp only [F, this]
        exact fun h1 => hb1 (Subtype.ext (h1.trans Circle.coe_one.symm))
      show ∑ t : A ⧸ H, F (Quotient.out t) = 0
      have hs : ∑ t : A ⧸ H, F (Quotient.out t) = F a0 * ∑ t : A ⧸ H, F (Quotient.out t) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft (a0 : A ⧸ H))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        induction t using QuotientAddGroup.induction_on with
        | _ a =>
          show F (Quotient.out ((a0 + a : A) : A ⧸ H)) = F a0 * F (Quotient.out (a : A ⧸ H))
          rw [Fout, Fadd, Fout]
      by_contra hne
      exact hF0 ((mul_eq_right₀ hne).1 hs.symm)
  have h0 : ∫ k, ∑ t, (D.ψ (-r t) : ℂ) * gi D ω (r t) k ∂D.dk 1 = 0 := by
    rw [integral_finsetSum _ fun t _ => (gi_int D ω hω _).const_mul _]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [integral_const_mul, hall _ (Quotient.out t : A).2, mul_zero]
  simp only [hsum] at h0
  have hcl : Continuous fun k : RamanujanSelberg.KO y.v 1 => ent k - 1 := ent_cont.sub continuous_const
  have hopen : IsOpen {k : RamanujanSelberg.KO y.v 1 | ‖ent k - 1‖ ≤ ‖(D.ϖ : y.K) ^ f‖} :=
    (ball_open _ hr).preimage hcl
  rw [integral_indicator_const _ hopen.measurableSet, smul_eq_zero] at h0
  refine h0.elim (ne_of_gt ?_) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ENNReal.toReal_pos (hopen.measure_pos _ ⟨1, ?_⟩).ne' (measure_ne_top _ _)
  show ‖ent (1 : RamanujanSelberg.KO y.v 1) - 1‖ ≤ _
  simp [ent]

theorem gauss_shell : ArtinGalois.EllipticWhittakerLocal.GaussShellSt := by
  intro y D ω f hψ hω
  have e : ∀ m : ℤ, (∫ k : RamanujanSelberg.KO y.v 1, ((ω (D.ϖ ^ m * Matrix.GeneralLinearGroup.det k.1) : ℂ))⁻¹ *
      (D.ψ (((D.ϖ ^ m : y.Kˣ) : y.K) * k.1.val 0 0) : ℂ) ∂D.dk 1) =
      ((ω (D.ϖ ^ m) : ℂ))⁻¹ * ∫ k, gi D ω ((D.ϖ : y.K) ^ m) k ∂D.dk 1 := by
    intro m
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [gi, dt, ent, map_mul, Units.val_mul, mul_inv, Units.val_zpow_eq_zpow_val, mul_assoc]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [e, int_zero D ω hψ hω, mul_zero]
    rw [norm_zpow]
    exact zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 D.ϖ.ne_zero) (p_lt D.unif).le hm
  · rw [e]
    exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (gauss_ne D ω hψ hω)

end ArtinGaloisProofs.a5e_gauss

theorem ArtinGalois.EllipticWhittakerLocal.e6Gauss_holds : ArtinGalois.EllipticWhittakerLocal.E6Gauss := by
  unfold ArtinGalois.EllipticWhittakerLocal.E6Gauss
  exact ArtinGaloisProofs.a5e_gauss.gauss_shell
