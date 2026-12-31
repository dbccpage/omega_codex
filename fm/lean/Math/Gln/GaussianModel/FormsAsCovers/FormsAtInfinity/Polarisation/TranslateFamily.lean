import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ChainLabels

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Filter Topology
open Grand (Chain BlurredBall BallForms Test 𝔸f Euc)
open Grand.𝔸 Patch
open Grand.Limit hiding Tame
open Matrix hiding vec

variable {n k M : ℕ} (K : Complexify n k) {P : Type} [Divisors P]

theorem exists_equivalent {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[ℝ] F) (h : ∀ v, A v = 0 → v = 0) : ∀ᶠ C in atTop, ∀ v, ‖A v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖A v‖ := by
  obtain ⟨B, -, b⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 h)
  filter_upwards [eventually_ge_atTop ‖A.toContinuousLinearMap‖, eventually_ge_atTop (B : ℝ)] with C p q v
  exact ⟨A.toContinuousLinearMap.le_of_opNorm_le p v, (b.le_mul_norm (map_zero A) v).trans (by gcongr)⟩

theorem norm_invar [NeZero k] (x : Point k) : ‖(invar x).2‖ = (‖x.2.2‖ * ‖x.2.1‖) ^ 2 := by
  obtain ⟨i, a⟩ := exists_norm_eq x.2.1
  obtain ⟨j, b⟩ := exists_norm_eq x.2.2
  have u (a) : ‖outerProductEntry x a‖ ≤ ‖x.2.1‖ * ‖x.2.2‖ := norm_mul_le_of_le (norm_le_pi_norm ..) (norm_le_pi_norm ..)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun b =>
    (norm_mul_le_of_le (u a) ((Complex.norm_conj _).trans_le (u b))).trans_eq (by ring)) ?_
  grw [← norm_le_pi_norm (invar x).2 (i, j), ← norm_le_pi_norm ((invar x).2 (i, j)) (i, j), ← Complex.re_le_norm, invar_self, outerProductEntry, norm_mul, a, b, mul_comm]

theorem close_iff [NeZero k] {ε} {x : Point k} : Close ε x ↔ ‖fun a : Fin k × Fin k => (of x.1 - 1) a.1 a.2‖ ≤ ε ∧ (‖x.2.2‖ * ‖x.2.1‖) ^ 2 ≤ ε := by
  rw [Close, norm_prod_le_iff, ← norm_invar]; congr! 3; ext; simp [invar, outerProductEntry]

theorem exists_compare [NeZero k] {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ {c : Chain n} {b x}, c.IsSmoothedChain b → Represents K b.toBallForms x →
    (InPatch c δ b → Close ε x) ∧ (Close δ x → InPatch c ε b) := by
  let N : (Fin k × Fin k → ℂ) →ₗ[ℝ] Fin n → Euc (Fin n) := .pi fun i => (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    (mulVecBilin ℝ ℝ).flip (Pi.single i 1) ∘ₗ (toReal K).toLinearMap ∘ₗ ⟨⟨fun w => of fun a b => w (a, b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let A : Vec k →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := ⟨⟨fun v => .toLp 2 fun i => v ⬝ᵥ K.e (Pi.single i 1), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  let B : Vec k →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := ⟨⟨fun v => .toLp 2 fun i => ⟨K.e.symm v i, K.e.symm (Complex.I • v) i⟩,
    fun _ _ => by ext; simp [Complex.ext_iff]⟩, fun r _ => by ext; simp [Complex.ext_iff, ← smul_comm r]⟩
  obtain ⟨C, C1, hN, hA, hB⟩ := ((eventually_ge_atTop 1).and ((exists_equivalent N fun w z => by
    have : toReal K (of fun a b => w (a, b)) = 0 := ext_of_mulVec_single fun i => (congrArg WithLp.ofLp (congrFun z i)).trans (zero_mulVec _).symm
    ext a; simpa [this] using (congrFun (e_toReal K (of fun a b => w (a, b)) (K.e.symm (Pi.single a.2 1))) a.1).symm).and ((exists_equivalent A fun v z => by
    have : dotProductBilin ℝ ℝ v ∘ₗ K.e.toLinearMap = 0 := by ext i; exact congrArg (· i) z
    ext a; simpa using LinearMap.congr_fun this (K.e.symm (Pi.single a 1))).and (exists_equivalent B fun v z =>
    K.e.symm.map_eq_zero_iff.1 (funext fun i => congrArg (fun w : EuclideanSpace ℂ (Fin n) => (w i).re) z))))).exists
  obtain ⟨δ, ⟨d₁, d₂, d₃⟩, δ0⟩ : ∃ δ : ℝ, (C * δ < ε ∧ (C ^ 2 * δ) ^ 2 < ε ∧ C ^ 2 * √δ < ε) ∧ 0 < δ := by
    refine ((Eventually.filter_mono (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := .Ioi 0)) (.and ?_ (.and ?_ ?_))).and self_mem_nhdsWithin).exists <;>
      exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const p
  refine ⟨δ, δ0, fun {c b x} hb r => ?_⟩
  have eN (i) : b.pos (Pi.single i 1) - EuclideanSpace.single i 1 = N (fun a => (of x.1 - 1) a.1 a.2) i := by
    show _ = WithLp.toLp 2 (toReal K (of x.1 - 1) *ᵥ Pi.single i 1)
    rw [map_sub, map_one, ← ext_real K fun v => (r.pos v).trans (e_toReal ..).symm, sub_mulVec, one_mulVec]; rfl
  have eρ : rho b = ‖A x.2.2‖ * ‖B x.2.1‖ := by
    simp only [rho, EuclideanSpace.norm_eq, trace]; congr! 3 with i _ i
    · exact .trans (by simp [BallForms.quad]) (r.quad (Pi.single i 1))
    · simpa [B, Complex.sq_norm, ← sq] using r.blur (Pi.single i 1)
  simp only [close_iff]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨hb, fun i => ?_, ?_⟩⟩
  · grw [(hN _).2, (pi_norm_le_iff_of_nonneg δ0.le).2 fun i => eN i ▸ h.near i, d₁.le]
  · grw [(hA x.2.2).2, (hB x.2.1).2, mul_mul_mul_comm, ← sq, eρ.ge.trans h.small, d₂.le]
  · grw [eN, norm_le_pi_norm, (hN _).1, h.1, d₁.le]
  · grw [eρ, (hA _).1, (hB _).1, mul_mul_mul_comm, ← sq, Real.le_sqrt_of_sq_le h.2, d₃.le]

variable (k) in
theorem exists_det : ∃ δ > 0, ∀ x : Point k, Close δ x → 4 / 5 < ‖detAt x‖ ^ 2 := by
  have c : Continuous fun v : Invariants k => ‖(of fun i j => v.1 (i, j)).det‖ ^ 2 :=
    (continuous_matrix fun _ _ => by simp only [of_apply]; fun_prop).matrix_det.norm.pow 2
  have e (x : Point k) : (of fun i j => (invar x).1 (i, j)) = of x.1 := rfl
  obtain ⟨δ, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((c.tendsto (invar (((1 : Matrix (Fin k) (Fin k) ℂ), 0, 0) : Point k))).eventually_const_lt
    (u := 4 / 5) (by rw [(e _).trans (show _ = (1 : Matrix (Fin k) (Fin k) ℂ) from rfl)]; norm_num))
  exact ⟨δ, p, fun x c => by rw [detAt, ← e]; exact @h (invar x) (mem_closedBall_iff_norm.2 c)⟩

theorem hasCells_iff {b : BlurredBall n n} : HasCells b M (fun i => Pi.single i 1) ↔ Cong M b.gf 1 := by
  have s (i) : ratToFinite (Pi.single i 1) = (Pi.single i 1 : Fin n → 𝔸f) := funext fun j => by by_cases e : j = i <;> simp [ratToFinite, e]
  rw [cong_iff, forall_comm]
  refine forall_congr' fun i => mem_lattice.trans (forall_congr' fun j => ?_)
  obtain rfl | e := eq_or_ne j i <;> simp [b.fin_apply, *]

theorem single_mem (i : Fin n) : Pi.single i 1 ∈ lattice (Fin n) 1 := mem_lattice_one.2 fun j => by by_cases e : j = i <;> simp [e]

theorem exists_divisor_cutoff_on_base [NeZero k] {c : P → Chain n} (hc : HasUnits c) (cx : ∀ p, IsComplex K (c p)) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ > 0, ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∀ M : ℕ,
    M ≠ 0 → M ≤ R → ∃ D, DominatedSizeLE D (R ^ C) ∧ 0 ≤ D ∧ (∀ p κ x, HasLabel K (c p) κ x → Cong M κ 1 → Close δ x → (c p).z ≤ D p) ∧
      ∀ p, 0 < D p → ∃ κ x, HasLabel K (c p) κ x ∧ Cong M κ 1 ∧ Close ε x := by
  obtain ⟨ε₁, p₁, there⟩ := exists_compare K ε0
  obtain ⟨ε₂, p₂, leaf⟩ := exists_leaf K
  obtain ⟨δ₁, q₁, A, B, j, tent⟩ := exists_divisor_detecting_patch hc (lt_min p₁ p₂)
  obtain ⟨δ₂, q₂, back⟩ := exists_compare K (lt_min q₁ (Real.exp_pos (-(A + 1))))
  obtain ⟨δ₃, q₃, det⟩ := exists_det k
  have cz : IsConvex fun p => (c p).mirror.z := (((IsConvex.of_unit (neg_mem (hc.unit _))).max .zero).const_mul (inv_pos.2 (Real.log_pos one_lt_two)).le).congr
    fun p => by rw [Chain.z, Chain.anomaly, Chain.mirror_G, div_eq_inv_mul]; rfl
  obtain ⟨S, s⟩ := hc.convex_z.exists_size
  obtain ⟨S', s'⟩ := cz.exists_size
  have dz := hc.convex_z.dominatedSizeLE_of_sizeLE s
  have dz' := (dz.const_mul 6).sub ((cz.dominatedSizeLE_of_sizeLE s').const_mul 4)
  generalize |6| * S + |4| * S' = S' at dz'
  obtain ⟨C, hC⟩ := pol fun R => 5 * (5 * (5 * (B * R ^ j + S + S')))
  have mono {c : Chain n} {b ε ε'} (h : InPatch c ε b) (l : ε ≤ ε') : InPatch c ε' b := ⟨h.1, fun i => (h.2 i).trans l, h.3.trans l⟩
  refine ⟨_, lt_min q₂ q₃, C, fun R R2 M z MR => ?_⟩
  have : NeZero M := ⟨z⟩
  obtain ⟨D, H, dom, sD, sH, low, far⟩ := tent M _ single_mem
  have l : B * M ^ j ≤ B * R ^ j := by gcongr; exact nonneg_of_mul_nonneg_left sD.nonneg (by positivity)
  have a := s.nonneg; have b := dz'.1.nonneg; have d := sD.nonneg
  refine ⟨_, (domLE_max (.zero (by linarith)) (domLE_min (domLE_min (DominatedSizeLE.mono ⟨sD, H, sH, dom⟩ (by linarith)) (dz.mono (by linarith)))
    (dz'.mono (by linarith)))).mono (hC R R2), fun p => le_max_left .., fun p κ x ⟨b, hb, e, r⟩ cong cl => ?_, fun p pos => ?_⟩
  · have i := (back hb r).2 (cl.trans (min_le_left ..))
    have d := det x (cl.trans (min_le_right ..))
    have z0 := hb.z_pos
    have z' : (c p).mirror.z ≤ (c p).z / (4 / 5 * 1) := by rw [r.mirror_z hb fun z => by norm_num [z] at d]; gcongr; simp
    rw [le_div_iff₀ (by norm_num)] at z'
    exact le_max_of_le_right (le_min (le_min (by
      nlinarith only [low p b (mono i (min_le_left ..)) (hasCells_iff.2 (e ▸ cong)), z0,
        (Real.log_le_iff_le_exp (rho_pos hb)).2 (i.small.trans (min_le_right ..))]) le_rfl) (by linarith))
  simp only [lt_max_iff, lt_irrefl, false_or, lt_min_iff] at pos
  obtain ⟨b, i, cells, -⟩ := far p pos.1.2 (by linarith [pos.2]) pos.1.1.le
  obtain ⟨x, r⟩ := leaf (cx p) (mono i (min_le_right ..))
  exact ⟨_, x, ⟨b, i.1, rfl, r⟩, hasCells_iff.1 cells, (there i.1 r).1 (mono i (min_le_left ..))⟩

def Cell := {κ : GL (Fin n) Zhat // Commute κ.1 (intOver K Zhat ((⟨0, 1⟩ : GaussianInt) • 1))}

instance : Inhabited (Cell K) := ⟨1, .one_left _⟩

namespace Frame

variable (F : Frame k) (κ : Cell K)

def rat : GL (Fin n) ℚ := .mkOfMulEqOne (intOver K ℚ F.γ) ((F.d : ℚ)⁻¹ • intOver K ℚ F.γ') (by
  rw [Matrix.mul_smul, ← map_mul, F.right, map_natCast, inv_smul_eq_iff₀ (by simpa using F.ne), Nat.cast_smul_eq_nsmul, nsmul_one])

def fin : GL (Fin n) 𝔸f := GeneralLinearGroup.map (algebraMap ℚ 𝔸f) (F.rat K)

theorem fin_val : (F.fin K).1 = intOver K 𝔸f F.γ := map_over K _ _

theorem fin_inv : F.d • (F.fin K)⁻¹.1 = intOver K 𝔸f F.γ' := by
  rw [← (F.fin K).mul_right_inj, mul_smul_comm, Units.mul_inv, fin_val, ← map_mul, F.right, map_natCast, nsmul_one]

def adelic : GL (Fin n) Grand.𝔸 := joinGL (.mkOfMulEqOne (toReal K F.h) (toReal K F.h') (by rw [← map_mul, mul_eq_one_comm.1 F.left, map_one]))
  (GeneralLinearGroup.map Zhat.subtype κ.1 * F.fin K)⁻¹

variable {K} {c : Chain n} {κ' : Matrix (Fin n) (Fin n) Zhat} {x : Point k}

theorem forward (lab : HasLabel K c κ' x) (cong : Cong (M * F.d) κ' κ.1) : ∃ ν, Cong M ν 1 ∧ HasLabel K (F.adelic K κ • c) ν
    (rescale (Real.exp (c.G ((F.adelic K κ)⁻¹ • Chain.origin n) / c.z)) (Real.exp (-(c.G ((F.adelic K κ)⁻¹ • Chain.origin n) / c.z))) (F.map x)) := by
  obtain ⟨X, rfl⟩ : ∃ X, κ' = κ.1.1 * (1 + (M * F.d) • X) :=
    cong.elim fun X e => ⟨κ.1⁻¹.1 * X, by rw [e, mul_add, mul_one, mul_smul_comm, κ.1.mul_inv_cancel_left]⟩
  refine ⟨_, ⟨intOver K Zhat F.γ' * (X * intOver K Zhat F.γ), rfl⟩, lab.smul _ (F.rat K) ?_ rfl ((map_over K _ _).trans (over_real K _)) ?_⟩
  · rw [isUnit_iff_isUnit_det, ← mul_smul_comm, det_one_add_mul_comm, smul_mul_assoc, mul_assoc, ← map_mul, F.right, map_natCast, ← nsmul_eq_mul', smul_smul,
      ← isUnit_iff_isUnit_det]
    exact (Units.isUnit_units_mul ..).1 lab.isUnit
  show _ = (GeneralLinearGroup.map Zhat.subtype κ.1 * F.fin K)⁻¹.1 * _ * (F.fin K).1
  simp only [map_add, map_one, map_nsmul, map_mul, map_over, ← F.fin_val, ← F.fin_inv, _root_.mul_inv_rev, Units.val_mul]
  rw [show Zhat.subtype.mapMatrix κ.1.1 = (GeneralLinearGroup.map Zhat.subtype κ.1).1 from rfl]
  simp only [mul_assoc, Units.inv_mul_cancel_left, mul_add, add_mul, one_mul, Units.inv_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem backward (lab : HasLabel K (F.adelic K κ • c) κ' x) (cong : Cong (M * F.d) κ' 1) :
    ∃ ν y, Cong M ν κ.1 ∧ HasLabel K c ν y ∧ invar (F.map y) = invar x := by
  obtain ⟨X, rfl⟩ := cong
  have := lab.smul (κ' := κ.1.1 * (1 + M • (intOver K Zhat F.γ * (X * intOver K Zhat F.γ')))) (h := F.h') (γ := (F.d : ℂ)⁻¹ • complex F.γ')
    (F.adelic K κ)⁻¹ (F.rat K)⁻¹ (κ.1.isUnit.mul ?_) rfl ?_ ?_
  · rw [inv_smul_smul] at this
    refine ⟨_, _, ⟨_, by rw [mul_add, mul_one, mul_smul_comm]⟩, this, ?_⟩
    rw [map, move_rescale, phase_invariant_invar _ _ (by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp)]; exact congrArg invar (F.map_back x)
  · have e : intOver K Zhat F.γ' * intOver K Zhat F.γ = F.d := Matrix.map_injective Zhat.subtype_injective (show Zhat.subtype.mapMatrix _ = Zhat.subtype.mapMatrix _ by
      rw [map_mul, map_over, map_over, ← F.fin_val, ← F.fin_inv, smul_mul_assoc, Units.inv_mul, map_natCast, nsmul_one])
    rw [isUnit_iff_isUnit_det, ← mul_smul_comm, det_one_add_mul_comm, smul_mul_assoc, mul_assoc, e, ← nsmul_eq_mul', smul_smul, ← isUnit_iff_isUnit_det]
    exact lab.isUnit
  · refine Units.inv_eq_of_mul_eq_one_right (u := GeneralLinearGroup.map (Rat.castHom ℝ) (F.rat K)) ?_
    rw [show (GeneralLinearGroup.map (Rat.castHom ℝ) (F.rat K)).1 = _ from (map_over K _ _).trans (over_real K _), ← map_mul, F.mul_inv, map_one]
  show _ = (GeneralLinearGroup.map Zhat.subtype κ.1 * F.fin K).1 * _ * (F.fin K)⁻¹.1
  simp only [map_add, map_one, map_nsmul, map_mul, map_over, ← F.fin_val, ← F.fin_inv, Units.val_mul, mul_assoc]
  congr 1
  simp only [mul_add, add_mul, one_mul, Units.mul_inv, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem commute : Commute (F.adelic K κ).1 (K.rot.map Int.cast) := by
  have a : Commute (toReal K F.h) K.J := ext_real K fun v => by simp [← mulVec_mulVec, mulVec_smul]
  have b : Commute (GeneralLinearGroup.map Zhat.subtype κ.1 * F.fin K)⁻¹.1 (K.rot.map Int.cast) := by
    rw [rot_eq]
    exact .units_inv_left (.mul_left (show Commute _ (intOver K 𝔸f _) from map_over K Zhat.subtype _ ▸ κ.2.map Zhat.subtype.mapMatrix)
      (F.fin_val K ▸ ((Commute.one_right F.γ).smul_right _).map (intOver K 𝔸f)))
  have key {R : Type} [Ring R] (f : Grand.𝔸 →+* R) (A B : Matrix (Fin n) (Fin n) Grand.𝔸) (h : Commute (f.mapMatrix A) (f.mapMatrix B)) (i j) :
      f ((A * B) i j) = f ((B * A) i j) := by rw [commute_iff_eq, ← map_mul, ← map_mul] at h; exact congrFun₂ h i j
  exact Matrix.ext fun i j => Prod.ext (key (.fst ℝ 𝔸f) _ _ a i j) (key (.snd ℝ 𝔸f) _ _ b i j)

variable (K) in
theorem exists_gauge : ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame k) κ, F.EntriesBoundedBy₄ R → ∀ (φ : Test (Fin n) ℝ) j, ((F.adelic K κ)⁻¹ • φ).gauge j ≤ (R ^ C) ^ j * φ.gauge j := by
  obtain ⟨a, ha⟩ := pol fun R => ‖K.euc.symm.toContinuousLinearMap‖ * (k * (R * ‖K.euc.toContinuousLinearMap‖))
  refine ⟨1 + (a + a), fun R R2 F κ le φ j => ?_⟩
  have R1 : 1 ≤ R ^ a := one_le_pow₀ (by linarith)
  have real {h : Matrix (Fin k) (Fin k) ℂ} (l : ∀ i j, ‖h i j‖ ≤ R) (u : Euc (Fin n)) : ‖(.toLp 2 (toReal K h *ᵥ u) : Euc (Fin n))‖ ≤ R ^ a * ‖u‖ := by
    rw [K.euc.eq_symm_apply.2 (show K.euc (.toLp 2 (toReal K h *ᵥ u)) = h *ᵥ K.euc u from e_toReal ..)]
    refine (K.euc.symm.toContinuousLinearMap.le_opNorm_of_le (c := k * (R * (‖K.euc.toContinuousLinearMap‖ * ‖u‖)))
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_dot_le ..).trans ?_)).trans (by grw [← ha R R2]; linarith)
    gcongr; exacts [(pi_norm_le_iff_of_nonneg (by positivity)).2 (l i), K.euc.toContinuousLinearMap.le_opNorm u]
  have int {A : Matrix (Fin n) (Fin n) 𝔸f} (B) (e : F.d • A = Zhat.subtype.mapMatrix B) (i j) : A i j ∈ multiples (F.d : ℚ)⁻¹ := by
    rw [mem_multiples_inv F.ne, ← nsmul_eq_mul, ← Matrix.smul_apply, e]; exact (B i j).2
  have d := Test.LevelSeminormBound.of_matrix (P := (F.adelic K κ).1) (Q := (F.adelic K κ)⁻¹.1) (fun x => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]) F.ne
    (int (A := (F.fin K)⁻¹.1 * Zhat.subtype.mapMatrix κ.1⁻¹.1) (intOver K Zhat F.γ' * κ.1⁻¹.1) (by rw [map_mul, map_over, ← F.fin_inv, smul_mul_assoc]))
    (int (A := Zhat.subtype.mapMatrix κ.1.1 * (F.fin K).1) (F.d • (κ.1.1 * intOver K Zhat F.γ)) (by rw [map_nsmul, map_mul, map_over, F.fin_val]))
    R1 R1 (real le.h) (real le.h')
  have := φ.gauge_nonneg j
  grw [d.gauge_le (φ := φ) (ψ := (F.adelic K κ)⁻¹ • φ) (fun _ => rfl), le.d, pow_add, pow_add, pow_one]

end Frame

@[instance_reducible] def copies (P V : Type) [Divisors P] [Nonempty V] (B : V → ℝ) (pos : ∀ v, 0 < B v) : Divisors (V × P) :=
  have add {u w : V × P → ℝ} : (∃ M, ∀ v, SizeLE (u ⟨v, ·⟩) (M * B v)) → (∃ M, ∀ v, SizeLE (w ⟨v, ·⟩) (M * B v)) → ∃ M, ∀ v, SizeLE ((u + w) ⟨v, ·⟩) (M * B v) :=
    fun ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, fun v => ((a v).add (b v)).mono (add_mul ..).ge⟩
  have mul {u : V × P → ℝ} (c : ℝ) : (∃ M, ∀ v, SizeLE (u ⟨v, ·⟩) (M * B v)) → ∃ M, ∀ v, SizeLE ((c • u) ⟨v, ·⟩) (M * B v) :=
    fun ⟨M, a⟩ => ⟨‖c‖ * M, fun v => ((a v).mul_left c).mono (mul_assoc ..).ge⟩
  { majorant q := B q.1 * majorant q.2
    units := ⟨⟨⟨{u | (∀ v, (u ⟨v, ·⟩) ∈ units P) ∧ ∃ M, ∀ v, SizeLE (u ⟨v, ·⟩) (M * B v)}, fun a b => ⟨fun v => add_mem (a.1 v) (b.1 v), add a.2 b.2⟩⟩,
      fun _ => zero_mem _, 0, fun _ => .zero (by simp)⟩, fun c _ a => ⟨fun v => Submodule.smul_mem _ c (a.1 v), mul c a.2⟩⟩
    cone := {u | (∀ v, IsConvex (u ⟨v, ·⟩)) ∧ ∃ M, ∀ v, SizeLE (u ⟨v, ·⟩) (M * B v)}
    nonempty := have := Divisors.nonempty P; inferInstance
    majorant_pos q := mul_pos (pos _) (Divisors.majorant_pos _)
    majorant_mem := ⟨fun v => IsConvex.const_mul Divisors.majorant_mem (pos v).le, 1, fun v => (sizeLE_majorant.const_mul (pos v).le).mono (by simp)⟩
    unit_mem a := ⟨fun v => .of_unit (a.1 v), a.2⟩
    exists_le a := a.2.imp fun _ h q => (h q.1 q.2).trans_eq (mul_assoc ..)
    add_mem a b := ⟨fun v => (a.1 v).add (b.1 v), add a.2 b.2⟩
    smul_mem p a := ⟨fun v => (a.1 v).const_mul p, mul _ a.2⟩
    sup_mem := fun ⟨a, M, s⟩ ⟨b, N, t⟩ => ⟨fun v => (a v).max (b v), max M N, fun v =>
      ((s v).mono (by have := pos v; gcongr; simp)).max ((t v).mono (by have := pos v; gcongr; simp))⟩
    limit_mem h := ⟨fun v => .of_limit fun ε p => let ⟨_, a, b⟩ := h _ (div_pos p (pos v))
        ⟨_, a.1 v, fun p => (b (v, p)).trans_eq (by have := pos v; field_simp)⟩,
      let ⟨w, a, b⟩ := h 1 one_pos; by simpa using add (u := _ - w) ⟨1, fun v p => (b (v, p)).trans_eq (mul_assoc ..).symm⟩ a.2⟩ }

structure View where
  F : Frame k
  κ : Cell K
  R : ℝ
  two : 2 ≤ R
  le : F.EntriesBoundedBy₄ R

def Frame.one (k : ℕ) : Frame k := ⟨1, 1, 1, 1, 1, one_ne_zero, by simp, by simp⟩

theorem Frame.one_le : (Frame.one k).EntriesBoundedBy₄ 2 := by
  have one (a b) : ‖(1 : Matrix (Fin k) (Fin k) ℂ) a b‖ ≤ 2 := by rw [one_apply]; split_ifs <;> simp
  constructor <;> simp only [Frame.one, map_one, one, implies_true]; simp

@[simp] theorem Frame.one_map (x : Point k) : (Frame.one k).map x = x := by simp only [Frame.map, Frame.one, map_one, move_one]

theorem exists_views {c : P → Chain n} (hc : HasUnits c) : ∃ (_ : Divisors (View K × P)) (C : ℕ), HasUnits (fun q : View K × P => q.1.F.adelic K q.1.κ • c q.2) ∧
    (∀ (u : View K × P → ℝ) v, (IsConvex u → IsConvex (u ⟨v, ·⟩)) ∧ ∀ S, SizeLE u S → SizeLE (u ⟨v, ·⟩) (S * v.R ^ C)) ∧
    ∃ S, ∀ v : View K, SizeLE (fun p => (c p).G ((v.F.adelic K v.κ)⁻¹ • Chain.origin n)) (S * v.R ^ C) := by
  have : Nonempty (View K) := ⟨_, default, 2, le_rfl, Frame.one_le⟩
  obtain ⟨C, gauge⟩ := Frame.exists_gauge K
  obtain ⟨j, A, bound⟩ := hc.bound
  obtain ⟨B, B0, int⟩ := Test.norm_integral_le (ι := Fin n) (E := ℝ)
  have key (v : View K) (φ p) : |(c p).G ((v.F.adelic K v.κ)⁻¹ • φ)| ≤ |A| * φ.gauge j * (v.R ^ (C * j) * majorant p) := by
    have := Divisors.majorant_pos p; have := ((v.F.adelic K v.κ)⁻¹ • φ).gauge_nonneg j
    grw [bound, mul_le_mul_of_nonneg_right (le_abs_self A) this, gauge _ v.two _ _ v.le, pow_mul]; linarith
  have all (v : View K) (φ : Test (Fin n) ℝ) (p) : |(v.F.adelic K v.κ • c p).G φ| ≤
      |A| * (1 + (Chain.origin n).gauge j + B * (Test.mirror (Chain.origin n)).gauge j) * φ.gauge (j + n + 1) * (v.R ^ (C * j) * majorant p) := by
    have := Divisors.majorant_pos p; have := v.two; have := φ.gauge_nonneg (j + n + 1)
    have a : |φ 0| ≤ _ := φ.norm_le_gauge (j + n + 1) 0
    have b : |∫ x, φ x| ≤ B * φ.gauge (j + n + 1) := (int φ).trans (by gcongr; exact φ.gauge_mono (by simp))
    grw [Chain.smul_G, abs_sub, abs_sub, abs_mul, abs_mul, a, b, key, key, key, φ.gauge_mono (show j ≤ j + n + 1 by omega)]; linarith
  let i := copies P (View K) (·.R ^ (C * j)) fun v => by have := v.two; positivity
  exact ⟨i, C * j, ⟨fun φ => ⟨fun v => by
      simp only [Chain.smul_G]
      exact sub_mem (sub_mem (hc.unit _) (Submodule.smul_mem _ _ (hc.unit _))) (Submodule.smul_mem _ _ (hc.unit _)),
    _, fun v p => (all v φ p).trans_eq (mul_assoc ..).symm⟩, _, _, fun φ q => all q.1 φ q.2⟩,
    fun u v => ⟨fun h => h.1 v, fun S h p => (h (v, p)).trans_eq (mul_assoc ..).symm⟩, _, fun v p => (key v _ p).trans_eq (mul_assoc ..).symm⟩

end FormsAsCovers.Infinity.Polar
