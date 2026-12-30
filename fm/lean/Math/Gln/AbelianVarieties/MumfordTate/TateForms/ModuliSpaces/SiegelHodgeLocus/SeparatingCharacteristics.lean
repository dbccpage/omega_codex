import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.SectionSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosCongruence

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem ratToReal_intToRat_eq_map_intCast (β : Mat ℤ (g + g)) : qr (zq β) = β.map (Int.castRingHom ℝ) := by
  ext; simp [qr, zq]
theorem isSymplectic_intCast (hβ : IsSymplecticMatrix β) : IsSymplecticMatrix (qr (zq β)) := ratToReal_intToRat_eq_map_intCast β ▸ hβ.map _
theorem Act.period_mul_eq_of_action (h : Act β Ω u A) : NormalizedPeriodMatrix Ω * cx (qr (zq β)) = A * NormalizedPeriodMatrix u := by
  rw [ratToReal_intToRat_eq_map_intCast]; exact h.2.2.2
theorem symplectic_inv_mul_self (hk : IsSymplecticMatrix k) : k⁻¹ * k = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hk.isUnit)
theorem symplectic_mul_inv₂ (hk : IsSymplecticMatrix k) : k * k⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hk.isUnit)

theorem period_eq_of_periodMatrix_mul_eq {T} (hA : IsUnit A) (e : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = A * NormalizedPeriodMatrix u) : per T = u := by
  rw [per, e, submatrix_mul_periodMatrix_castAdd, submatrix_mul_periodMatrix_natAdd, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), Matrix.one_mul]

theorem Act.period_mul_eq_of_act (hk : IsSymplecticMatrix k) (h : Act β (per (cx k)) u A) : per (cx (k * qr (zq β))) = u := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hk
  refine period_eq_of_periodMatrix_mul_eq (hB.mul h.2.2.1) ?_
  rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, e, Matrix.mul_assoc, h.period_mul_eq_of_action, Matrix.mul_assoc]

theorem Act.period_mul_inv_eq_of_act (hβ : IsSymplecticMatrix β) (hk : IsSymplecticMatrix k) (h : Act β Ω (per (cx k)) A) :
    per (cx (k * (qr (zq β))⁻¹)) = Ω := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hk
  refine period_eq_of_periodMatrix_mul_eq (hB.mul (isUnit_nonsing_inv_iff.2 h.2.2.1)) ?_
  rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, e, ← Matrix.mul_one (NormalizedPeriodMatrix Ω), ← complexify_one_eq, ← symplectic_mul_inv₂ (isSymplectic_intCast hβ),
    complexifyMatrix_mul₂, ← Matrix.mul_assoc (NormalizedPeriodMatrix Ω), h.period_mul_eq_of_action, Matrix.mul_assoc B A⁻¹, Matrix.mul_assoc A,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h.2.2.1), Matrix.mul_assoc]

theorem exists_act (hβ : IsSymplecticMatrix β) (h : Sieg u) : ∃ Ω A, Act β Ω u A := by
  obtain ⟨k, hk, rfl⟩ := h.exists_frame
  have s := hk.mul (isSymplectic_intCast hβ).inv
  obtain ⟨A, hA, e⟩ := symplectic_frame_period_factorisation s
  obtain ⟨A', hA', e'⟩ := symplectic_frame_period_factorisation hk
  refine ⟨_, A⁻¹ * A', (isUnit_submatrix_and_siegel_period_of_isSp s).2, h, (isUnit_nonsing_inv_iff.2 hA).mul hA', ?_⟩
  have c := congrArg (fun X : Matrix (Fin g) _ ℂ => X * cx (qr (zq β))) e
  simp only [Matrix.mul_assoc, ← complexifyMatrix_mul₂, symplectic_inv_mul_self (isSymplectic_intCast hβ), Matrix.mul_one] at c
  rw [Matrix.mul_assoc, ← e', c, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hA)]
  congr 1

theorem lower_property {H : ℝ} (h : Bd H u) (x : Fin (g + g) → ℝ) :
    ‖x‖ ≤ (1 + H * g + H * (H * g)) * ‖NormalizedPeriodMatrix u *ᵥ rc x‖ := by
  have H0 : 0 ≤ H := (matrixNorm_nonneg₅ _).trans h.2
  set z := NormalizedPeriodMatrix u *ᵥ rc x with hz
  have z0 := norm_nonneg z
  have e : ∀ i, z i = (u *ᵥ rc (fs x)) i + sn x i := fun i => by
    simp [hz, mulVec, dotProduct, Fin.sum_univ_add, rc, fs, sn, one_apply, -Fin.natAdd_eq_addNat]
  have y : ∀ i, |(u.map im *ᵥ fs x) i| ≤ ‖z‖ := fun i => by
    refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (norm_le_pi_norm z i))
    simp [e, mulVec, dotProduct, rc]
  have a : ‖fs x‖ ≤ H * g * ‖z‖ := by
    have q : fs x ⬝ᵥ u.map im *ᵥ fs x ≤ g * (‖fs x‖ * ‖z‖) := by
      refine (Finset.sum_le_card_nsmul _ _ (‖fs x‖ * ‖z‖) fun i _ => (le_abs_self _).trans ?_).trans
        (by simp)
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (fs x) i) (y i) (abs_nonneg _) (norm_nonneg _)
    have n : ‖fs x‖ ≤ √(H * g * ‖z‖ * ‖fs x‖) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
      have : fs x i * fs x i ≤ fs x ⬝ᵥ fs x := Finset.single_le_sum
        (f := fun i => fs x i * fs x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      nlinarith [h.1 (fs x), mul_le_mul_of_nonneg_left q H0]
    have := (Real.le_sqrt (norm_nonneg _) (by positivity)).1 n
    rcases (norm_nonneg (fs x)).eq_or_lt with o | o
    · rw [← o]; positivity
    · nlinarith
  have r : ‖rc (fs x)‖ ≤ ‖fs x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa [rc] using norm_le_pi_norm (fs x) i
  have p : 0 ≤ H * g * ‖z‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have : ‖x (Fin.castAdd g i)‖ ≤ _ := norm_le_pi_norm (fs x) i
    nlinarith [mul_nonneg H0 p]
  · have : ‖x (Fin.natAdd g i)‖ = ‖z i - (u *ᵥ rc (fs x)) i‖ := by simp [e, sn]
    have t := ((norm_le_pi_norm _ i).trans (norm_mulVec_le u (rc (fs x)))).trans
      (mul_le_mul h.2 (r.trans a) (norm_nonneg _) H0)
    nlinarith [norm_sub_le (z i) ((u *ᵥ rc (fs x)) i), norm_le_pi_norm z i]

theorem exists_symplectic_size_le (g : ℕ) (H : ℝ) : ∃ C, ∀ k : Mat ℝ (g + g), IsSymplecticMatrix k → Bd H (per (cx k)) → nm k ≤ C := by
  set C := nm (StandardAlternatingMatrix₂ ℝ g) * ((1 + H * g + H * (H * g)) * (H + 1))
  refine ⟨∑ _i : Fin (g + g), ∑ _j : Fin (g + g), √C, fun k hk h => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Real.abs_le_sqrt ?_⟩
  have H0 : 0 ≤ H := (matrixNorm_nonneg₅ _).trans h.2
  have a : ‖NormalizedPeriodMatrix (per (cx k)) *ᵥ rc fun i => FrameComplexStructure₅ k i j‖ ≤ H + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have : (NormalizedPeriodMatrix (per (cx k)) *ᵥ rc fun i => FrameComplexStructure₅ k i j) a = _ := congrFun (congrFun (periodMatrix_mul_complexStructure hk) a) j
    rw [this, Matrix.smul_apply, norm_smul, norm_I, one_mul]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [periodMatrix_castAdd]; linarith [norm_entry_le_matrixNorm₂ (per (cx k)) a j, h.2]
    · rw [periodMatrix_natAdd, one_apply]; split_ifs <;> simp [H0]; linarith
  have b : (StandardAlternatingMatrix₂ ℝ g *ᵥ fun i => FrameComplexStructure₅ k i j) j = -∑ i, k i j ^ 2 := by
    change (StandardAlternatingMatrix₂ ℝ g * FrameComplexStructure₅ k) j j = _
    rw [complexStructure_eq_mul_transpose_mul hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, symplecticForm_mul_self, neg_one_mul]
    simp [mul_apply, sq]
  have c := ((norm_le_pi_norm _ j).trans (norm_mulVec_le (StandardAlternatingMatrix₂ ℝ g) _)).trans (mul_le_mul_of_nonneg_left
    ((lower_property h _).trans (mul_le_mul_of_nonneg_left a (by positivity))) (matrixNorm_nonneg₅ _))
  rw [b, norm_neg] at c
  exact (Finset.single_le_sum (f := fun i => k i j ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans ((le_abs_self _).trans c)

theorem act_bd (hβ : IsSymplecticMatrix β) (H : ℝ) : ∃ H' : ℝ, ∀ Ω u A, Act β Ω u A → Bd H u → Bd H' Ω := by
  obtain ⟨C, hC⟩ := exists_symplectic_size_le g H
  obtain ⟨D, D1, hD⟩ := per_bound g
  set t := C * nm (qr (zq β))⁻¹
  refine ⟨D * t ^ 4 + D * t ^ 2, fun Ω u A a b => ?_⟩
  obtain ⟨k, hk, rfl⟩ := a.2.1.exists_frame
  obtain ⟨n, r⟩ := hD _ (hk.mul (isSymplectic_intCast hβ).inv)
  rw [a.period_mul_inv_eq_of_act hβ hk] at n r
  have l : nm (k * (qr (zq β))⁻¹) ≤ t :=
    (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (hC k hk b) (matrixNorm_nonneg₅ _))
  have := matrixNorm_nonneg₅ (k * (qr (zq β))⁻¹)
  refine ⟨fun v => (r v).trans (mul_le_mul_of_nonneg_right ?_ ?_), n.trans ?_⟩
  · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  · simpa using a.1.2.posSemidef.dotProduct_mulVec_nonneg v
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)

theorem periodMatrix_hermitian_form (h : Sieg Ω) : NormalizedPeriodMatrix Ω * StandardAlternatingMatrix₂ ℂ g * (NormalizedPeriodMatrix Ω)ᴴ = (2 * I) • cx (Ω.map im) := by
  rw [mul_symplecticMatrix_mul_conjTranspose, ← Matrix.one_mul (NormalizedPeriodMatrix Ω), submatrix_mul_periodMatrix_castAdd,
    submatrix_mul_periodMatrix_natAdd]
  ext i j
  apply Complex.ext <;> simp [cx, h.1.apply i j, ← two_mul]

theorem act_det (hβ : IsSymplecticMatrix β) (h : Act β Ω u A) :
    √((Ω.map im).det) = ‖A.det‖ * √((u.map im).det) := by
  have s : cx (qr (zq β)) * StandardAlternatingMatrix₂ ℂ g * (cx (qr (zq β)))ᴴ = StandardAlternatingMatrix₂ ℂ g := by
    rw [complexify_conjTranspose, ← complexify_symplecticMatrix_eq, ← complexifyMatrix_mul₂, ← complexifyMatrix_mul₂]
    exact congrArg cx (isSymplectic_intCast hβ).transpose
  have y : cx (Ω.map im) = A * cx (u.map im) * Aᴴ := by
    apply smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    simp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← periodMatrix_hermitian_form h.1, ← periodMatrix_hermitian_form h.2.1]
    conv_lhs => rw [← s]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (NormalizedPeriodMatrix Ω)ᴴ, ← conjTranspose_mul, h.period_mul_eq_of_action, conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
  have e := congrArg det y
  have c : ∀ Y : Mat ℝ g, (cx Y).det = Y.det := fun Y => (ofRealHom.map_det Y).symm
  rw [det_mul, det_mul, det_conjTranspose, c, c] at e
  rw [norm_def, ← Real.sqrt_mul (normSq_nonneg _)]
  congr 1
  apply ofReal_injective
  rw [e, ofReal_mul, ← mul_conj, mul_right_comm]
  rfl

theorem translate_comp_symplectic_mulVec (hk : IsSymplecticMatrix k) (y F) : tr y (fun x => F (k *ᵥ x)) = fun x => tr (k *ᵥ y) F (k *ᵥ x) := by
  funext x; simp [tr, realSymplecticForm_mulVec hk, mulVec_add]
theorem translate_translate_comm (a b : Fin (g + g) → ℝ) (F) : tr a (tr b F) = ee (RealAlternatingForm b a) • tr b (tr a F) := by
  rw [tr_tr, tr_tr, smul_smul, ← expTwoPiI_add₂, add_comm b, symplecticForm_antisymm₃ a b]
  congr 2; ring
theorem intCast_mulVec_divVector (M : ℕ) (m) : qr (zq β) *ᵥ rr M m = rr M (β *ᵥ m) := by
  ext; simp [qr, zq, rr, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem intCast_mulVec_intVector (m) : qr (zq β) *ᵥ zr m = zr (β *ᵥ m) := by
  ext; simp [qr, zq, zr, mulVec, dotProduct]
theorem mo_norm (x : ℝ) : ‖ee x‖ = 1 := by simp [ee, norm_exp]
theorem exp_symplecticForm_div_two_pow_eq_one {M : ℕ} (hM : M ≠ 0) (m m' : Fin (g + g) → ℤ) :
    ee (RealAlternatingForm (rr M m) (rr M m') / 2) ^ (2 * M ^ 2) = 1 := by
  have e : ∀ m : Fin (g + g) → ℤ, rr M m = (M : ℝ)⁻¹ • zr m := fun m => by
    ext; simp [rr, zr, div_eq_inv_mul]
  rw [← expTwoPiI_natCast_mul, ← expTwoPiI_intCast₂, ← symplecticForm_intCast m m', e, e]
  simp only [RealAlternatingForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 1; push_cast; field_simp

theorem theta_symplectic_eq_smul_half_translate (hF : Facts g) (hβ : IsSymplecticMatrix β) : ∃ h, ∀ Ω u A, Act β Ω u A → ∃ c : ℂ, c ≠ 0 ∧
    (fun x => thetaConstantWithChar Ω (qr (zq β) *ᵥ x)) = c • tr (rr 2 h) (thetaConstantWithChar u) := by
  have s := isSymplectic_intCast hβ
  have G : ∀ Ω u A, Act β Ω u A → ∀ F, (fun x => thetaConstantWithChar Ω (qr (zq β) *ᵥ x)) = F → F ≠ 0 ∧ IsSec u F ∧
      ∀ l, tr (zr l) F = (-1 : ℂ) ^ (fs (β *ᵥ l) ⬝ᵥ sn (β *ᵥ l)) • F := by
    rintro Ω u A a _ rfl
    refine ⟨fun z => ?_, ?_, fun l => by rw [translate_comp_symplectic_mulVec s, intCast_mulVec_intVector, hF.per _ a.1]; rfl⟩
    · obtain ⟨x, hx⟩ := hF.big _ a.1
      have := congrFun z ((qr (zq β))⁻¹ *ᵥ x)
      simp only [mulVec_mulVec, symplectic_mul_inv₂ s, one_mulVec] at this
      norm_num [this] at hx
    · obtain ⟨k, hk, rfl⟩ := a.1.exists_frame
      exact a.period_mul_eq_of_act hk ▸ hF.act k _ _ hk s (hF.sec _ a.1)
  obtain ⟨Ω₀, A₀, a₀⟩ := exists_act hβ (isUnit_submatrix_and_siegel_period_of_isSp isSymplectic_one).2
  obtain ⟨n₀, s₀, p₀⟩ := G _ _ _ a₀ _ rfl
  obtain ⟨c₀, h, e₀⟩ := hF.sign _ _ a₀.2.1 ⟨s₀, fun l => ⟨_, by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp, p₀ l⟩⟩
  have χ : ∀ l, (-1 : ℂ) ^ (fs (β *ᵥ l) ⬝ᵥ sn (β *ᵥ l))
      = ee (RealAlternatingForm (rr 2 h) (zr l)) * (-1) ^ (fs l ⬝ᵥ sn l) := fun l => by
    apply smul_left_injective ℂ n₀
    simp only
    rw [← p₀, e₀, translate_smul₂, translate_translate_comm, hF.per _ a₀.2.1, translate_smul₂]
    simp only [smul_smul]
    rw [mul_comm]
  refine ⟨h, fun Ω u A a => ?_⟩
  obtain ⟨n, s₁, p⟩ := G _ _ _ a _ rfl
  obtain ⟨c, e⟩ := hF.uniq u _ a.2.1 (hF.trans u _ (-rr 2 h) a.2.1 s₁) fun l => by
    rw [translate_translate_comm, p, translate_smul₂, smul_smul, χ, ← mul_assoc, ← expTwoPiI_add₂, ← symplecticForm_add_left₂]
    simp [RealAlternatingForm, expTwoPiI_zero]
  have e' := congrArg (tr (rr 2 h)) e
  rw [tr_tr, symplecticForm_antisymm₃, symplecticForm_neg_right, symplecticForm_self₄, add_neg_cancel, translate_zero₂,
    translate_smul₂] at e'
  simp only [neg_zero, zero_div, expTwoPiI_zero, one_smul] at e'
  exact ⟨c, fun z => n (by rw [e', z, zero_smul]), e'⟩

theorem exists_moves (hF : Facts g) {ι : Type} [Finite ι] {M : ℕ} (hM : M ≠ 0) (he : Even M)
    {p : ι → FactorCharacteristic g} (hp : ∀ i, Lev M (p i)) : ∃ T : Set (ι → FactorCharacteristic g), T.Finite ∧
    ∀ β : Mat ℤ (g + g), IsSymplecticMatrix β → ∃ p' ∈ T, Move β p p' ∧ (∀ i, Lev M (p' i)) ∧
      ∃ β' : Mat ℤ (g + g), IsSymplecticMatrix β' ∧ ∀ i a, ∃ m : ℤ,
        2 * (p' i).2 a = 2 * (qr (zq β') *ᵥ (p i).2) a + m := by
  have M0 : (0 : ℤ) < M := by positivity
  have Mr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have fin : {ζ : ℂ | ζ ^ (2 * M ^ 2) = 1}.Finite :=
    (Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).finite_toSet.subset fun _ h =>
      (Polynomial.mem_nthRoots (by positivity)).2 h
  refine ⟨_, Set.Finite.pi' fun i => (fin.image ((p i).1 * ·)).prod
    ((Set.finite_Icc (0 : Fin (g + g) → ℤ) fun _ => M).image (rr M)), fun β hβ => ?_⟩
  obtain ⟨h, hh⟩ := theta_symplectic_eq_smul_half_translate hF hβ
  obtain ⟨N, hN⟩ := he
  choose n m hm using hp
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e₂ : rr 2 h = rr M (N • h) := by
    ext; simp [rr, hN, ← two_mul]; field_simp
  have K : ∀ y : Fin (g + g) → ℤ, ∃ (ζ : ℂ) (r l : Fin (g + g) → ℤ), ζ ^ (2 * M ^ 2) = 1 ∧
      r ∈ Set.Icc (0 : Fin (g + g) → ℤ) (fun _ => M) ∧ rr M y + rr 2 h = rr M r + zr l ∧
      ∀ u, Sieg u → tr (rr M y) (tr (rr 2 h) (thetaConstantWithChar u)) = ζ • tr (rr M r) (thetaConstantWithChar u) := fun y => by
    set r := fun a => (y + N • h) a % M
    set l := fun a => (y + N • h) a / M
    have z : zr l = rr M (M • l) := by ext; simp [zr, rr, mul_div_cancel_left₀ _ Mr]
    have e : rr M y + rr 2 h = rr M r + zr l := by
      rw [e₂, z]
      ext a
      simp only [rr, Pi.add_apply, ← add_div, ← Int.cast_add]
      congr 2
      exact (Int.emod_add_mul_ediv _ _).symm
    refine ⟨ee (RealAlternatingForm (rr 2 h) (rr M y) / 2) * (ee (RealAlternatingForm (rr M r) (zr l) / 2) * (-1) ^ (fs l ⬝ᵥ sn l)), r, l,
      ?_, ⟨fun a => Int.emod_nonneg _ M0.ne', fun a => (Int.emod_lt_of_pos _ M0).le⟩, e, fun u s => ?_⟩
    · rw [mul_pow, mul_pow, e₂, z, exp_symplecticForm_div_two_pow_eq_one hM, exp_symplecticForm_div_two_pow_eq_one hM, ← zpow_natCast, ← _root_.zpow_mul,
        mul_comm (fs l ⬝ᵥ sn l), _root_.zpow_mul, zpow_natCast, pow_mul]
      simp
    · rw [tr_tr, e, mul_smul, mul_smul, ← translate_smul₂ _ (_ ^ _), ← hF.per _ s, tr_tr,
        smul_smul (ee (RealAlternatingForm (rr M r) _ / 2)), ← expTwoPiI_add₂, symplecticForm_antisymm₃ (zr l), neg_div, add_neg_cancel,
        expTwoPiI_zero, one_smul]
  choose ζ r l h₁ h₂ h₃ h₄ using K
  have s := isSymplectic_intCast hβ
  refine ⟨fun i => ((p i).1 * ζ (β⁻¹ *ᵥ m i), rr M (r (β⁻¹ *ᵥ m i))),
    fun i => ⟨⟨_, h₁ _, rfl⟩, _, h₂ _, rfl⟩, fun Ω u A a => ?_, fun i => ⟨?_, _, rfl⟩, β⁻¹, hβ.inv,
    fun i a => ⟨h a - 2 * l (β⁻¹ *ᵥ m i) a, ?_⟩⟩
  · obtain ⟨c, c0, e⟩ := hh _ _ _ a
    refine ⟨c, c0, ?_, fun i x => ?_⟩
    · have o : Function.Surjective (qr (zq β) *ᵥ ·) := fun x =>
        ⟨(qr (zq β))⁻¹ *ᵥ x, by simp [symplectic_mul_inv₂ s]⟩
      rw [sup, sup, ← o.iSup_comp, ← (add_right_surjective (rr 2 h)).iSup_comp (‖thetaConstantWithChar u ·‖),
        Real.mul_iSup_of_nonneg (norm_nonneg _)]
      exact iSup_congr fun x => by simp [congrFun e x, tr, mo_norm]
    · have t := translate_comp_symplectic_mulVec s (rr M (β⁻¹ *ᵥ m i)) (thetaConstantWithChar Ω)
      rw [e, translate_smul₂, h₄ _ _ a.2.1, intCast_mulVec_divVector, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hβ.isUnit), one_mulVec, ← hm] at t
      simp only [sec, Pi.smul_apply, ← congrFun t x, smul_eq_mul]
      ring
  · rw [norm_mul, n, one_mul]
    exact norm_eq_one_of_pow_eq_one (h₁ _) (by positivity)
  · have := congrFun (h₃ (β⁻¹ *ᵥ m i)) a
    rw [hm, intCast_mulVec_divVector]
    simp only [Pi.add_apply, zr, show rr 2 h a = h a / 2 by simp [rr]] at this
    push_cast
    linarith

theorem exists_sep (hF : Facts g) (h : Sieg Ω) : ∃ q : Fin (g + g) → FactorCharacteristic g,
    (∀ a, Lev 12 (q a) ∧ jt Ω (q a) [] ≠ 0) ∧ Sep q := by
  choose b hb using fun a : Fin (g + g) => hF.nz Ω h (Pi.single a (1 / 3))
  refine ⟨fun a => (1, rr 12 (th a (b a))), fun a => ⟨⟨norm_one, _, rfl⟩, ?_⟩, fun β hβ i => ?_⟩
  · rw [jet_nil, one_mul]
    convert hb a using 2
    ext j
    simp only [rr, th, ch, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  by_contra! c
  have d : ∀ a, 3 ∣ β i a := fun a => by
    obtain ⟨m, e⟩ := c a
    have e' : (β *ᵥ th a (b a)) i = 6 * m := by
      simp only [intCast_mulVec_divVector, rr] at e
      exact_mod_cast (by push_cast at e; linarith : (((β *ᵥ th a (b a)) i : ℤ) : ℝ) = 6 * m)
    have : (β *ᵥ th a (b a)) i = β i a * 4 + 3 * ∑ j, β i j * (b a j : ℕ) := by
      simp [mulVec, dotProduct, th, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    omega
  have : (3 : ℤ) ∣ (β * β⁻¹) i i := by
    rw [mul_apply]; exact Finset.dvd_sum fun a _ => (d a).mul_right _
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hβ.isUnit), one_apply_eq] at this
  omega

end MumfordTateTateForms.AH
