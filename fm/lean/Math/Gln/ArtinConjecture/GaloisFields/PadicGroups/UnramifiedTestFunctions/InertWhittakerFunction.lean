import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularEntries
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Matrix
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n : ℕ}

theorem conjMatrix_inv (h : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit h.det) : Q.entrywiseConjugate h⁻¹ = (Q.entrywiseConjugate h)⁻¹ :=
  (inv_eq_left_inv (by rw [← conjMatrix_mul₄, nonsing_inv_mul _ hu, conjMatrix_one₄])).symm

theorem isUnit_det_conjMatrix (h : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit h.det) : IsUnit (Q.entrywiseConjugate h).det := by
  refine (isUnit_iff_isUnit_det _).1 ?_
  exact ((isUnit_iff_isUnit_det _).2 hu).map (Q.σ.toRingHom.mapMatrix)

theorem act_mem_symmetricSpace₅ (s h : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit h.det) (hs : Q.InLocalSymmetricSpace s) :
    Q.InLocalSymmetricSpace (Q.act s h) := by
  change s * Q.entrywiseConjugate s = 1 at hs
  change h⁻¹ * s * Q.entrywiseConjugate h * Q.entrywiseConjugate (h⁻¹ * s * Q.entrywiseConjugate h) = 1
  rw [conjMatrix_mul₄, conjMatrix_mul₄, conjMatrix_conjMatrix, conjMatrix_inv Q h hu, Matrix.mul_assoc (h⁻¹ * s),
    ← Matrix.mul_assoc (Q.entrywiseConjugate h), ← Matrix.mul_assoc (Q.entrywiseConjugate h), mul_nonsing_inv _ (isUnit_det_conjMatrix Q h hu), Matrix.one_mul,
    Matrix.mul_assoc h⁻¹, ← Matrix.mul_assoc s, hs, Matrix.one_mul, nonsing_inv_mul _ hu]

theorem int_mul (A B : Matrix (Fin n) (Fin n) Q.x.K) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (i j : Fin n) : ‖(A * B) i j‖ ≤ 1 := by
  rw [Matrix.mul_apply]
  exact SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun t _ => by rw [norm_mul]; exact mul_le_one₀ (hA i t) (norm_nonneg _) (hB t j)

theorem act_int (s h : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit h.det) (h1 : ∀ i j, ‖h i j‖ ≤ 1)
    (h2 : ∀ i j, ‖h⁻¹ i j‖ ≤ 1) (hs : Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1) :
    Q.InLocalSymmetricSpace (Q.act s h) ∧ ∀ i j, ‖Q.act s h i j‖ ≤ 1 :=
  ⟨act_mem_symmetricSpace₅ Q s h hu hs.1, int_mul Q _ _ (int_mul Q _ _ h2 hs.2) fun i j => by rw [conjMatrix_apply, norm_σ]; exact h1 i j⟩

theorem act_mul (s A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (A * B) = Q.act (Q.act s A) B := by
  change (A * B)⁻¹ * s * Q.entrywiseConjugate (A * B) = B⁻¹ * (A⁻¹ * s * Q.entrywiseConjugate A) * Q.entrywiseConjugate B
  rw [conjMatrix_mul₄, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem act_iff (s : Matrix (Fin n) (Fin n) Q.x.K) (h : Q.x.G n) (h1 : ∀ i j, ‖h.val i j‖ ≤ 1)
    (h2 : ∀ i j, ‖(h⁻¹).val i j‖ ≤ 1) :
    (Q.InLocalSymmetricSpace (Q.act s h.val) ∧ ∀ i j, ‖Q.act s h.val i j‖ ≤ 1) ↔ Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1 := by
  have hu : IsUnit h.val.det := (isUnit_iff_isUnit_det _).1 h.isUnit
  have hu' : IsUnit (h⁻¹).val.det := (isUnit_iff_isUnit_det _).1 (h⁻¹).isUnit
  have e : (h⁻¹).val = h.val⁻¹ := coe_units_inv h
  refine ⟨fun H => ?_, act_int Q s _ hu h1 (e ▸ h2)⟩
  have := act_int Q _ (h⁻¹).val hu' h2 (by rw [← coe_units_inv, inv_inv]; exact h1) H
  have e1 : Q.act s (1 : Matrix (Fin n) (Fin n) Q.x.K) = s := by
    change (1 : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ * s * Q.entrywiseConjugate 1 = s
    rw [inv_one, conjMatrix_one₄, Matrix.one_mul, Matrix.mul_one]
  rwa [← act_mul, Units.mul_inv, e1] at this

def wt (μ : Fin n → ℤ) (p : Tri n) : ℤ := μ p.1.2 - μ p.1.1

theorem key (hd : ‖(2 : Q.x.K) * Q.δv‖ = 1) (μ : Fin n → ℤ) (b : Tri n → Q.y.K) (p : Tri n)
    (h : ∀ q, len q < len p → ‖X Q b q.1.1 q.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ q) :
    ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p ↔ ‖b p - c Q b p‖ ≤ SymplecticTransfer.qv Q.y.v ^ wt μ p := by
  set r := SymplecticTransfer.qv Q.x.v ^ wt μ p with hr
  have r0 : 0 ≤ r := (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le
  have hT : ‖θ Q * (P Q b p + Q.σ (P Q b p))‖ ≤ r := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (θ_le Q)).trans ?_
    rw [trace_rec, norm_neg]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ r0 fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 ht
    have a1 := h ⟨(p.1.1, t), h1⟩ (by simp only [len]; have := p.2; omega)
    have a2 := h ⟨(t, p.1.2), h2⟩ (by simp only [len]; have := p.2; omega)
    rw [norm_mul, norm_σ]
    refine (mul_le_mul a1 a2 (norm_nonneg _) (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le).trans_eq ?_
    rw [← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ _), hr]
    congr 1
    simp [wt]
  have e2 : ‖-(2 * Q.δv * Q.e.f (b p - c Q b p))‖ = ‖b p - c Q b p‖ ^ 2 := by
    rw [norm_neg, norm_mul, hd, one_mul, norm_e]
  have e3 : r = (SymplecticTransfer.qv Q.y.v ^ wt μ p) ^ 2 := by
    rw [hr, residueCard_eq_sq]
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  conv_rhs => rw [← sq_le_sq₀ (norm_nonneg _) (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le, ← e3, ← e2]
  rw [X_eq]
  constructor
  · intro l
    have := SymplecticTransfer.norm_sub_le_of_le_local l hT
    rwa [add_sub_cancel_right] at this
  · exact fun l => SymplecticTransfer.norm_add_le_of_le_local l hT

theorem int_iff (hd : ‖(2 : Q.x.K) * Q.δv‖ = 1) (μ : Fin n → ℤ) (b : Tri n → Q.y.K) :
    (∀ p : Tri n, ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p) ↔
      ∀ p, ‖b p - c Q b p‖ ≤ SymplecticTransfer.qv Q.y.v ^ wt μ p := by
  refine ⟨fun H p => (key Q hd μ b p fun q _ => H q).1 (H p), fun H => ?_⟩
  suffices ∀ (L : ℕ) (p : Tri n), len p = L → ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p from
    fun p => this _ p rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih => exact fun p hp => (key Q hd μ b p fun q hq => ih _ (hp ▸ hq) q rfl).2 (H p)

theorem act_diag (μ : Fin n → ℤ) (b : Tri n → Q.y.K) (g : Matrix (Fin n) (Fin n) Q.x.K)
    (hg : g = diagonal (fun i => ((Q.Dx.ϖ ^ μ i : Q.x.Kˣ) : Q.x.K))) :
    (Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1) ↔
      ∀ p : Tri n, ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p := by
  set a : Fin n → Q.x.Kˣ := fun i => Q.Dx.ϖ ^ μ i with ha
  have hn : ∀ i, ‖(a i : Q.x.K)‖ = SymplecticTransfer.qv Q.x.v ^ (-μ i) := fun i => by
    rw [ha, Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_of_val _ Q.Dx.unif, ← neg_one_mul (μ i)]
    exact (_root_.zpow_mul _ _ _).symm
  have hgi : g⁻¹ = diagonal (fun i => ((a i)⁻¹ : Q.x.Kˣ).val) :=
    inv_eq_left_inv (by rw [hg, diagonal_mul_diagonal]; simp only [ha, Units.inv_mul, diagonal_one])
  have hbar : Q.entrywiseConjugate g = diagonal (fun i => Q.σ (a i : Q.x.K)) := by
    rw [hg]; exact Matrix.diagonal_map (map_zero Q.σ)
  have hM : Q.act 1 (Q.unipotentQuotientRepresentative b * g) = g⁻¹ * X Q b * Q.entrywiseConjugate g := by
    change (Q.unipotentQuotientRepresentative b * g)⁻¹ * 1 * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b * g) = _
    rw [Matrix.mul_one, Matrix.mul_inv_rev, conjMatrix_mul₄, X_inv]
    simp only [Matrix.mul_assoc]
  have ent : ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 ↔ ‖X Q b i j‖ ≤ SymplecticTransfer.qv Q.x.v ^ (μ j - μ i) := by
    intro i j
    rw [hM, hgi, hbar, mul_diagonal, diagonal_mul, norm_mul, norm_mul, norm_σ, Units.val_inv_eq_inv_val,
      norm_inv, hn, hn, ← _root_.zpow_neg, neg_neg]
    have q0 := SymplecticTransfer.residueCard_pos₃ Q.x.v
    rw [show SymplecticTransfer.qv Q.x.v ^ μ i * ‖X Q b i j‖ * SymplecticTransfer.qv Q.x.v ^ (-μ j) = ‖X Q b i j‖ / SymplecticTransfer.qv Q.x.v ^ (μ j - μ i) by
      rw [zpow_sub₀ q0.ne', _root_.zpow_neg, div_div_eq_mul_div]; ring, div_le_one (zpow_pos q0 _)]
  have hu : IsUnit (Q.unipotentQuotientRepresentative b * g).det := by
    rw [det_mul, det_deltaUnitriangular, one_mul, hg, det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _)
  have h1 : Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) := act_mem_symmetricSpace₅ Q 1 _ hu (by
    change (1 : Matrix (Fin n) (Fin n) Q.x.K) * Q.entrywiseConjugate 1 = 1
    rw [conjMatrix_one₄, Matrix.one_mul])
  refine ⟨fun H p => (ent _ _).1 (H.2 _ _), fun H => ⟨h1, fun i j => (ent i j).2 ?_⟩⟩
  rcases lt_trichotomy i j with l | rfl | l
  · exact H ⟨(i, j), l⟩
  · simp [X_diag]
  · rw [X_tri Q b l, norm_zero]; exact (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le

theorem prod_zpow {ι : Type} (s : Finset ι) (z : ℂ) (hz : z ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, z ^ e i = z ^ ∑ i ∈ s, e i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

theorem sum_wt {m : ℕ} (μ : Fin (m + 1) → ℤ) :
    ∑ p : Tri (m + 1), wt μ p = ∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i) := by
  have h := Finset.sum_subtype ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p => p.1 < p.2)
    (p := fun p => p.1 < p.2) (F := inferInstance) (fun p => by simp) (fun p => μ p.2 - μ p.1)
  change ∑ p : Tri (m + 1), (μ p.1.2 - μ p.1.1) = _
  rw [← h, Finset.sum_filter, Fintype.sum_prod_type]
  have e : ∀ i j : Fin (m + 1), (if i < j then μ j - μ i else 0) =
      (if i < j then μ j else 0) - (if i < j then μ i else 0) := fun i j => by split_ifs <;> simp
  simp only [e, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.filter_lt_eq_Ioi,
    Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul, nsmul_eq_mul]
  have := i.isLt
  rw [show m + 1 - 1 - i.val = m - i.val by omega, Nat.cast_sub (by omega)]
  ring

theorem map_sum {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) {ι : Type} (s : Finset ι) (h : ι → x.K) :
    ψ (∑ i ∈ s, h i) = ∏ i ∈ s, ψ (h i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem sqrt_term (a : ℝ) (ha : 0 ≤ a) : (((a ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = (a : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (sq_nonneg a),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ha]

theorem value (hU : Unr G Q) {m : ℕ} (μ : Fin (m + 1) → ℤ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K)
    (hg : g = diagonal (fun i => ((Q.Dx.ϖ ^ μ i : Q.x.Kˣ) : Q.x.K))) :
    (∫ b : Tri (m + 1) → Q.y.K,
        (if Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 then (1 : ℂ) else 0) *
          conj (Q.inertBaseUnipotentCharacter b) ∂Measure.pi fun _ => Q.Dy.dx) =
      if Antitone μ then ∏ i : Fin (m + 1),
        ((Q.x.q : ℂ) ^ (-(((m : ℤ) - 2 * i.val) * μ i : ℤ) : ℂ)) ^ (1 / 2 : ℂ) else 0 := by
  have hd := norm_two_δ Q hU
  have _ : BorelSpace Q.y.K := ⟨rfl⟩
  have _ : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  let adj : Tri (m + 1) → Prop := fun p => p.1.1.val + 1 = p.1.2.val
  let f : Tri (m + 1) → Q.y.K → ℂ := fun p a =>
    if ‖a‖ ≤ (Q.y.q : ℝ) ^ wt μ p then if adj p then conj (Q.Dy.ψ a : ℂ) else 1 else 0
  have hint : ∀ b : Tri (m + 1) → Q.y.K,
      (if Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 then (1 : ℂ) else 0) *
          conj (Q.inertBaseUnipotentCharacter b) = ∏ p, f p (b p - c Q b p) := by
    intro b
    by_cases H : ∀ p, ‖b p - c Q b p‖ ≤ (Q.y.q : ℝ) ^ wt μ p
    · rw [if_pos ((act_diag Q μ b g hg).2 ((int_iff Q hd μ b).2 H)), one_mul]
      change conj (Circle.coeHom (Q.Dy.ψ (∑ p : Tri (m + 1), if adj p then b p else 0))) = _
      rw [map_sum, map_prod, map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [f, if_pos (H p)]
      by_cases hp : adj p
      · rw [if_pos hp, if_pos hp, c_adj Q b p hp, sub_zero]
        rfl
      · rw [if_neg hp, if_neg hp]; simp
    · rw [if_neg fun l => H ((int_iff Q hd μ b).1 ((act_diag Q μ b g hg).1 l)), zero_mul]
      push Not at H
      obtain ⟨p, hp⟩ := H
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (if_neg (not_le.2 hp))).symm
  have mp : MeasurePreserving (fun (b : Tri (m + 1) → Q.y.K) p => b p - c Q b p)
      (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.Dy.dx) :=
    shear Q.Dy.dx len (c Q) (cont_c Q) (c_loc Q)
  have hm : ∀ p, Measurable (f p) := fun p => by
    refine Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet ?_ measurable_const
    by_cases hp : adj p
    · simp only [if_pos hp]
      exact (Complex.continuous_conj.comp (continuous_subtype_val.comp Q.Dy.cont)).measurable
    · simp only [if_neg hp]; exact measurable_const
  have hmH : Measurable fun t : Tri (m + 1) → Q.y.K => ∏ p, f p (t p) :=
    Finset.measurable_prod _ fun p _ => (hm p).comp (measurable_pi_apply p)
  rw [integral_congr_ae (Eventually.of_forall hint)]
  have t := integral_map (μ := Measure.pi fun _ : Tri (m + 1) => Q.Dy.dx) mp.measurable.aemeasurable
    (f := fun t : Tri (m + 1) → Q.y.K => ∏ p, f p (t p)) hmH.aestronglyMeasurable
  rw [mp.map_eq, integral_fintype_prod_eq_prod] at t
  rw [← t]
  have hb : ∀ p, ∫ a, f p a ∂Q.Dy.dx = if adj p ∧ 0 < wt μ p then 0 else (Q.y.q : ℂ) ^ wt μ p := fun p => by
    convert ball_int Q.Dy hU.2 (wt μ p) (adj p) using 4
    split_ifs <;> rfl
  simp only [hb]
  by_cases hA : Antitone μ
  · rw [if_pos hA]
    have hq : (Q.y.q : ℂ) ≠ 0 := by
      have := SymplecticTransfer.residueCard_ne_zero₄ Q.y.v
      simpa [SymplecticTransfer.qv, LocalCorrespondence.LF.q] using this
    rw [Finset.prod_congr rfl fun p _ => if_neg fun l => by
      have := hA p.2.le
      simp only [wt] at l
      omega, prod_zpow _ _ hq, sum_wt, ← prod_zpow _ _ hq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Int.cast_neg, Complex.cpow_intCast, show Q.x.q = Q.y.q ^ 2 from Q.inert]
    generalize -(((m : ℤ) - 2 * i.val) * μ i) = e
    have := sqrt_term ((Q.y.q : ℝ) ^ e) (zpow_nonneg (Nat.cast_nonneg _) _)
    push_cast at this ⊢
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, this]
  · rw [if_neg hA]
    rw [Fin.antitone_iff_succ_le] at hA
    push Not at hA
    obtain ⟨i, hi⟩ := hA
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩ : Tri (m + 1))) ?_
    exact if_pos ⟨by simp [adj], by simp [wt]; omega⟩

end ArtinGaloisProofs.InertUnramifiedVector

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL ArtinGaloisProofs.InertUnramifiedVector

theorem inertUnramifiedWhittakerClaim_holds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    InertUnramifiedWhittakerClaim (F := F) (k := k) := by
  intro G Q m _ _ _ hU Φ₀
  refine ⟨fun g h h1 h2 => ?_, fun μ g hg => value Q hU μ g.val hg⟩
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  congr 1
  simp only [Φ₀]
  rw [Units.val_mul, ← Matrix.mul_assoc, act_mul]
  exact if_congr (act_iff Q _ h h1 h2) rfl rfl

end ArtinGalois.EllipticWhittakerLocal
