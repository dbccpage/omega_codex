import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FixedPoints
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {g : ℕ} {Ω u : Mat ℂ g} {c d : ℝ} {F : Vr g → ℂ}
abbrev Vz (g : ℕ) := Fin (g + g) → ℤ
def sg (l : Vz g) : ℂ := (-1) ^ (fs l ⬝ᵥ sn l)

theorem intToRealVec_nsmul {n} (k : ℕ) (l : Fin n → ℤ) : zr (k • l) = (k : ℝ) • zr l := by funext i; simp [zr]
theorem intCastVector_add₂ {n} (l m : Fin n → ℤ) : zr (l + m) = zr l + zr m := by funext i; simp [zr]
theorem scaledIntVector_eq_inv_smul {n} (k : ℕ) (l : Fin n → ℤ) : rr k l = (k : ℝ)⁻¹ • zr l := by funext i; simp [zr, rr, div_eq_inv_mul]
theorem realSymplectic_smul_smul (x y : Vr g) : RealAlternatingForm (c • x) (d • y) = c * d * RealAlternatingForm x y := by simp [RealAlternatingForm, mulVec_smul]; ring
theorem tcomm (t : ℤ) (h : c * d = t) (a b : Vz g) : tr (c • zr a) (tr (d • zr b) F) = tr (d • zr b) (tr (c • zr a) F) :=
  translate_comm_of_symplecticForm_int _ (by rw [realSymplectic_smul_smul, h, symplecticForm_intCast, ← Int.cast_mul]) F
theorem translate_translate_eq_translate_add (t : ℤ) (h : d * c = 2 * t) (a b : Vz g) : tr (c • zr a) (tr (d • zr b) F) = tr (c • zr a + d • zr b) F := by
  rw [tr_tr, realSymplectic_smul_smul, h, symplecticForm_intCast, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, ← Int.cast_mul, expTwoPiI_intCast₂, one_smul]
theorem sign_eq_of_congr_mod_two {l m : Vz g} (w : Vz g) (h : l = m + 2 • w) : sg l = sg m := by
  have a : fs l = fs m + 2 • fs w := h ▸ rfl
  have b : sn l = sn m + 2 • sn w := h ▸ rfl
  refine neg_one_zpow_eq_of_even_sub ⟨fs m ⬝ᵥ sn w + fs w ⬝ᵥ sn m + 2 * (fs w ⬝ᵥ sn w), ?_⟩
  simp only [a, b, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]; ring
theorem sign_even_smul (k : ℕ) (w : Vz g) : sg ((2 * k) • w) = 1 := (sign_eq_of_congr_mod_two (m := 0) (k • w) (by rw [zero_add, mul_smul])).trans (by
  rw [sg, show fs (0 : Vz g) = 0 from rfl, zero_dotProduct, zpow_zero])
theorem shift8 (hF : Facts g) (h : Sieg Ω) (a l : Vz g) : tr ((4 : ℝ)⁻¹ • zr a + (8 : ℝ) • zr l) (thetaConstantWithChar Ω) = tr ((4 : ℝ)⁻¹ • zr a) (thetaConstantWithChar Ω) := by
  have := hF.per Ω h ((2 * 4) • l)
  rw [← sg, sign_even_smul, one_smul, intToRealVec_nsmul] at this
  rw [← translate_translate_eq_translate_add 1 (by norm_num)]
  exact congrArg _ (by exact_mod_cast this)
theorem thetaCharacteristic_eq_quarter_smul (β : CharacteristicVector₂ (g + g)) : ch β = (4 : ℝ)⁻¹ • zr (iz β) := by rw [ch_eq, scaledIntVector_eq_inv_smul]; rfl
theorem sum_shift {M : Type} [AddCommMonoid M] {N : ℕ} (hN : N ≠ 0) (f : Vz g → M) (p : ∀ m v, f (m + N • v) = f m) (w : Vz g) :
    ∑ m : Fin (g + g) → Fin N, f (w + iz m) = ∑ m : Fin (g + g) → Fin N, f (iz m) := by
  haveI : NeZero N := ⟨hN⟩
  have N0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  let w' : Fin (g + g) → Fin N := fun i => ⟨(w i % N).toNat, by have := Int.emod_lt_of_pos (w i) (b := N) (by omega); omega⟩
  refine Fintype.sum_equiv (Equiv.addLeft w') _ _ fun m => .trans (congrArg f ?_) (p _ fun i => (w i + iz m i) / N)
  funext i
  have := Int.emod_add_mul_ediv (w i + iz m i) N
  simpa [iz, w', Fin.val_add, Int.toNat_of_nonneg (Int.emod_nonneg _ N0)] using this.symm

variable {χ : Mx g ℚ} {ε : Mx g ℤ} {l a : ℕ}
theorem sec_act (hF : Facts g) (s : IsSymplecticMatrix χ) (h : ActQ χ Ω u) : IsSec u fun x => thetaConstantWithChar Ω (qr χ *ᵥ x) := by
  obtain ⟨s1, -, A, e⟩ := h
  have sp : IsSymplecticMatrix (qr χ) := s.map (Rat.castHom ℝ)
  have e' : NormalizedPeriodMatrix Ω * cx (qr χ) = A * NormalizedPeriodMatrix u := e
  have e1 : (1 : Mat ℂ g) * NormalizedPeriodMatrix Ω = A * (NormalizedPeriodMatrix u * cx (qr χ)⁻¹) := by
    rw [← Matrix.mul_assoc, ← e', Matrix.mul_assoc, ← complexifyMatrix_mul₂, AH.symplectic_mul_inv₂ sp, complexify_one_eq, Matrix.mul_one, Matrix.one_mul]
  have un : IsUnit A := .of_mul_eq_one ((NormalizedPeriodMatrix u * cx (qr χ)⁻¹).submatrix id (Fin.natAdd g)) (by rw [← submatrix_mul_periodMatrix_natAdd 1 Ω, e1]; rfl)
  obtain ⟨k, hk, rfl⟩ := s1.exists_frame
  obtain ⟨B, hB, f⟩ := symplectic_frame_period_factorisation hk
  have : per (cx (k * qr χ)) = u := AH.period_eq_of_periodMatrix_mul_eq (hB.mul un) (by rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, f, Matrix.mul_assoc, e', Matrix.mul_assoc])
  exact this ▸ hF.act k _ _ hk sp (hF.sec _ s1)

theorem exists_int_matrix_of_level_of_denominator (o : Odd l) (h : Lv l χ ε) (d : Den (l ^ a) χ) : ∃ W : Mx g ℤ, ∀ v, qr χ *ᵥ ((l ^ a : ℕ) : ℝ) • zr v = zr (l ^ a • ε *ᵥ v + 32 • W *ᵥ v) := by
  obtain ⟨-, b, M, hM⟩ := h
  obtain ⟨-, M₀, h0⟩ := d
  have : ∀ i j, (32 : ℤ) ∣ M₀ i j - (l ^ a : ℕ) * ε i j := fun i j => by
    refine IsCoprime.dvd_of_dvd_mul_left (y := (l : ℤ) ^ b) ?_ ⟨l ^ a * M i j, ?_⟩
    · exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow 5 b (Nat.coprime_two_left.2 o))
    · have a1 := congrFun (congrFun hM i) j
      have a2 := congrFun (congrFun h0 i) j
      simp only [zq, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at a1 a2
      rw [nsmul_eq_mul] at a1
      apply Int.cast_injective (α := ℚ)
      push_cast at a1 a2 ⊢
      linear_combination l ^ b * a2 + l ^ a * a1
  choose W hW using this
  refine ⟨of W, fun v => ?_⟩
  have e : M₀ = l ^ a • ε + 32 • of W := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.1 (hW i j)
  rw [← smul_mulVec, ← smul_mulVec, ← add_mulVec, ← e, ← AH.intCast_mulVec_intVector, h0, mulVec_smul, ← smul_mulVec]
  congr 1
  ext i j; simp [qr]

theorem laws (hF : Facts g) (s : Sieg Ω) (o : Odd l) (h : Lv l χ ε) (d : Den (l ^ a) χ) (q : ∀ v, sg (ε *ᵥ v) = sg v) :
    (∀ v, tr (((l ^ a : ℕ) : ℝ) • zr v) (fun x => thetaConstantWithChar Ω (qr χ *ᵥ x)) = sg v • fun x => thetaConstantWithChar Ω (qr χ *ᵥ x)) ∧ ∀ (r t : ℕ) β, l ^ a * r = 32 * t + 1 →
      tr (((l ^ a * r : ℕ) / 4 : ℝ) • zr (iz β)) (fun x => thetaConstantWithChar Ω (qr χ *ᵥ x)) = fun x => tr (qr (zq ε) *ᵥ ch β) (thetaConstantWithChar Ω) (qr χ *ᵥ x) := by
  obtain ⟨W, hW⟩ := exists_int_matrix_of_level_of_denominator o h d
  have sp : IsSymplecticMatrix (qr χ) := h.1.map (Rat.castHom ℝ)
  obtain ⟨n, hn⟩ := o.pow (n := a)
  refine ⟨fun v => ?_, fun r t β e => ?_⟩
  · rw [AH.translate_comp_symplectic_mulVec sp, hW, hF.per Ω s, ← sg, sign_eq_of_congr_mod_two (m := ε *ᵥ v) (n • ε *ᵥ v + 16 • W *ᵥ v) (by rw [hn]; module), q]; rfl
  · have e' : ((l ^ a : ℕ) : ℝ) * r = 32 * t + 1 := by exact_mod_cast e
    rw [AH.translate_comp_symplectic_mulVec sp, thetaCharacteristic_eq_quarter_smul, mulVec_smul (qr (zq ε)), AH.intCast_mulVec_intVector, ← shift8 hF s _ (t • ε *ᵥ iz β + r • W *ᵥ iz β), Nat.cast_mul, mul_div_assoc, mul_comm, mul_smul,
      mulVec_smul, hW]
    simp only [intCastVector_add₂, intToRealVec_nsmul]
    congr! 2
    match_scalars
    · push_cast at e'; linarith
    · ring
theorem back8 (hF : Facts g) (s : Sieg u) {n t : ℕ} (e : n = 32 * t + 1) (β) : tr ((n / 4 : ℝ) • zr (iz β)) (thetaConstantWithChar u) = X0 u β := by
  rw [X0, thetaCharacteristic_eq_quarter_smul, ← shift8 hF s _ (t • iz β), intToRealVec_nsmul, e]
  congr 1
  match_scalars
  ring
end B
open B

theorem shB_of (hS : Stk) : ShB := by
  intro g l a e χ Ω u o he hL hD hA X b
  have hF := (hS.facts g).toFacts
  have sp : IsSymplecticMatrix (qr χ) := hL.1.map (Rat.castHom ℝ)
  obtain ⟨L1, L2⟩ := laws hF hA.1 o hL hD fun v => by
    have a1 : fs (AH.blk e 0 0 e *ᵥ v) = e *ᵥ fs v := by
      funext i; simp [-Fin.natAdd_eq_addNat, AH.blk, fs, mulVec, dotProduct, Fin.sum_univ_add]
    have a2 : sn (AH.blk e 0 0 e *ᵥ v) = e *ᵥ sn v := by
      funext i; simp [-Fin.natAdd_eq_addNat, AH.blk, sn, mulVec, dotProduct, Fin.sum_univ_add]
    rw [sg, a1, a2, dotProduct_mulVec, vecMul_mulVec, he, vecMul_one, sg]
  have sc := sec_act hF hL.1 hA
  have oN := o.pow (n := a)
  obtain ⟨t, ht⟩ : ∃ t, l ^ a * (l ^ a) ^ 7 = 32 * t + 1 := by
    have : ∀ x : Fin 16, (2 * x.1 + 1) ^ 8 % 32 = 1 := by decide
    obtain ⟨n, hn⟩ := oN
    have k := this ⟨n % 16, Nat.mod_lt _ (by norm_num)⟩
    rw [show 2 * (n % 16) + 1 = (2 * n + 1) % 32 by omega, ← Nat.pow_mod, ← hn, pow_succ'] at k
    exact ⟨_, by rw [← k]; exact (Nat.div_add_mod _ 32).symm⟩
  have L3 := fun β => L2 _ t β ht
  rw [← Nat.cast_pow]
  have b8 : ∀ s, b s = (8 / (l ^ a : ℕ) : ℝ) • zr (iz s) := fun s => by simp only [b, scaledIntVector_eq_inv_smul, intToRealVec_nsmul, smul_smul, div_eq_inv_mul]; rfl
  simp only [b8, ← neg_smul, intToRealVec_nsmul, Nat.cast_ofNat]
  generalize l ^ a = N at L1 L3 oN ht
  generalize (fun x => thetaConstantWithChar Ω (qr χ *ᵥ x)) = F at L1 L3 sc
  have N0 := oN.pos.ne'
  have Nr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N0
  have A : ∀ s : Vz g, ∃ κ : ℂ, ∑ m : Fin (g + g) → Fin N, tr ((8 : ℝ) • zr (iz m)) (tr (-(8 / N : ℝ) • zr s) F) = κ • thetaConstantWithChar u := fun s => by
    have p1 : ∀ v, tr ((N : ℝ) • zr v) (tr (-(8 / N : ℝ) • zr s) F) = sg v • tr (-(8 / N : ℝ) • zr s) F := fun v => by
      rw [tcomm (-8) (by push_cast; field_simp), L1, translate_smul₂]
    have s1 := hF.trans u _ (-(8 / N : ℝ) • zr s) hA.2.1 sc
    generalize tr (-(8 / N : ℝ) • zr s) F = H at p1 s1
    refine hF.uniq u _ hA.2.1 (Finset.sum_induction _ (IsSec u) (fun _ _ => isSection_add₂) (isSection_zero u) fun m _ => hF.trans u _ _ hA.2.1 s1) fun w => ?_
    have ht' : (N : ℝ) * N ^ 7 = 32 * t + 1 := by exact_mod_cast ht
    have z : zr w = (8 : ℝ) • zr (-((4 * t) • w)) + (N : ℝ) • zr (N ^ 7 • w) := by
      funext i; simp only [zr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; simp only [nsmul_eq_mul]; push_cast; linear_combination -(w i) * ht'
    obtain ⟨n, hn⟩ := oN.pow (n := 7)
    rw [z, ← translate_translate_eq_translate_add (4 * N) (by push_cast; ring), translate_sum, translate_sum, ← sg]
    simp only [tcomm (c := N) (d := 8) (N * 8) (by push_cast; ring), p1, translate_smul₂, translate_translate_eq_translate_add (c := 8) (d := 8) 32 (by norm_num), ← smul_add, ← intCastVector_add₂, ← Finset.smul_sum]
    rw [sign_eq_of_congr_mod_two (m := w) (n • w) (by rw [hn]; module), sum_shift N0 (fun m => tr ((8 : ℝ) • zr m) H) fun m v => ?_]
    have := p1 ((2 * 4) • v)
    rw [sign_even_smul, one_smul] at this
    conv_rhs => rw [← this, translate_translate_eq_translate_add (4 * N) (by push_cast; ring)]
    simp only [intCastVector_add₂, intToRealVec_nsmul]
    congr 1
    module
  choose κ hκ using A
  have C : ∀ s β, κ s • X0 u β = ∑ m : Fin (g + g) → Fin N, tr ((8 : ℝ) • zr (iz m)) (tr (-(8 / N : ℝ) • zr s) fun x => X β (qr χ *ᵥ x)) := fun s β => by
    rw [← back8 hF hA.2.1 ht, ← translate_smul₂, ← hκ, translate_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tcomm (2 * (N * N ^ 7)) (by push_cast; ring), tcomm (d := -(8 / N : ℝ)) (-2 * N ^ 7) (by push_cast; field_simp; ring), L3]
  refine ⟨fun s => κ (iz s), fun β x => ⟨fun s => ?_, ?_⟩⟩
  · simpa only [AH.translate_comp_symplectic_mulVec sp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (C (iz s) β) x
  have D : ∀ s, κ s * tr ((8 / N : ℝ) • zr s) (X0 u β) x = ∑ m : Fin (g + g) → Fin N, ee (RealAlternatingForm ((64 / N : ℝ) • zr (iz m)) (zr s)) *
      tr ((8 : ℝ) • zr (iz m)) (fun x => X β (qr χ *ᵥ x)) x := fun s => by
    refine (congrFun ((translate_smul₂ _ _ _).symm.trans ((congrArg _ (C s β)).trans (translate_sum _ _ _))) x).trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_))
    have := tr_neg (-((8 / N : ℝ) • zr s)) fun x => X β (qr χ *ᵥ x)
    rw [neg_neg] at this
    rw [AH.translate_translate_comm, neg_smul, this, ← one_smul ℝ (zr s), realSymplectic_smul_smul, realSymplectic_smul_smul, one_smul]
    exact congrArg (ee · * _) (by ring)
  haveI : NeZero N := ⟨N0⟩
  simp only [D]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun m _ m0 => ?_) (by simp)]
  · have : zr (iz (0 : Fin (g + g) → Fin N)) = 0 := by funext i; simp [zr, iz]
    simp [this, translate_zero₂, RealAlternatingForm, expTwoPiI_zero]
  rw [← Finset.sum_mul]
  refine mul_eq_zero_of_left (by_contra fun n0 => m0 (funext fun i => ?_)) _
  have ad : ∀ x y z : Vr g, RealAlternatingForm x (y + z) = RealAlternatingForm x y + RealAlternatingForm x z := fun x y z => by simp [RealAlternatingForm, mulVec_add]
  obtain ⟨w, hw⟩ := int_of ((64 / N : ℝ) • zr (iz m)) fun w => by
    have := sum_shift N0 (fun s => ee (RealAlternatingForm ((64 / N : ℝ) • zr (iz m)) (zr s))) (fun s v => by
      rw [intCastVector_add₂, ad, intToRealVec_nsmul, realSymplectic_smul_smul, div_mul_cancel₀ _ Nr, symplecticForm_intCast]; exact expTwoPiI_congr (64 * _) (by rw [Int.cast_mul]; rfl)) w
    simp only [intCastVector_add₂, ad, expTwoPiI_add₂, ← Finset.mul_sum] at this
    exact (mul_eq_right₀ n0).1 this
  have k : ((64 * (m i : ℕ) : ℕ) : ℤ) = N * w i := by
    have := congrFun hw i
    simp only [zr, iz, Pi.smul_apply, smul_eq_mul] at this
    apply Int.cast_injective (α := ℝ)
    push_cast at this ⊢
    rw [← this]; field_simp
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right 6 (Nat.coprime_two_right.2 oN)).dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.1 ⟨_, k⟩)) (m i).2)

end MumfordTateTateForms.LG.LevelRing
