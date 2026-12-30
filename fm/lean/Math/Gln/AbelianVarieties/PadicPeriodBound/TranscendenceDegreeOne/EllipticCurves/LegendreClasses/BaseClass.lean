import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreClasses.SheetTransport
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.ThetaClass

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
variable {g : M2 ℤ} {π : Equiv.Perm (Fin 4)} {h k : ℕ} {τ : Pt} {t t' μ κ : ℂ} {w : ℕ → Fin 4 → ℂ}
def vv (h : ℕ) (t μ : ℂ) (w : ℕ → Fin 4 → ℂ) (i : Fin 4) (v : Fin 4 → ℂ) : ℂ :=
  ![μ, 1, 1, 1] i * v i * ∏ k ∈ Finset.range h, fiT t v (w k) i i / fiT t ![0, 1, 1, 1] (w k) i i
theorem velu_coordinates_smul (c : ℂ) (i v) : vv h t μ w i (fun a => c * v a) = c ^ (2 * h + 1) * vv h t μ w i v := by
  have : ∀ k, fiT t (fun a => c * v a) (w k) i i / fiT t ![0, 1, 1, 1] (w k) i i = c ^ 2 * (fiT t v (w k) i i / fiT t ![0, 1, 1, 1] (w k) i i) := fun k => by
    rw [← mul_div_assoc]; congr 1; simp only [fiT, sigmaMonomial]; ring
  simp only [vv, this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; ring
theorem velu_coordinates_map (σ : ℂ →+* ℂ) (a : σ t = t) (b : σ μ = μ) (c : ∀ k < h, ∀ i, σ (w k i) = w k i) (i v) : σ (vv h t μ w i v) = vv h t μ w i fun a => σ (v a) := by
  have e : ∀ i, σ (![0, 1, 1, 1] i) = ![0, 1, 1, 1] i := fun i => by fin_cases i <;> simp
  simp only [vv, map_mul, map_prod]
  congr 1
  · congr 1; fin_cases i <;> simp [b]
  · exact Finset.prod_congr rfl fun k hk => by simp only [map_div₀, fiT, sigmaMonomial, map_add, map_mul, map_sigmaCoefficientMatrix, a, e, c k (Finset.mem_range.1 hk)]
theorem automorphy_mul_period_row (hτ : τ ∈ Φ₃.T) (z : PeriodChangeMatrix g τ 0 1 = 0) (a : Fin 2) : PeriodChangeMatrix g τ 0 0 * thP (τ 0) a = thP (moebiusAction₄ g τ 0) 0 * g 0 a + thP (moebiusAction₄ g τ 0) 1 * g 1 a := by
  have : PeriodChangeMatrix g τ * Φ₃.per τ = Φ₃.per (moebiusAction₄ g τ) * g.map (↑) := by rw [PeriodChangeMatrix, nonsing_inv_mul_cancel_right _ _ (fam₃.per_unit hτ)]
  have := congrFun (congrFun this 0) a
  have this : PeriodChangeMatrix g τ 0 0 * Φ₃.per τ 0 a + PeriodChangeMatrix g τ 0 1 * Φ₃.per τ 1 a = Φ₃.per (moebiusAction₄ g τ) 0 0 * g 0 a + Φ₃.per (moebiusAction₄ g τ) 0 1 * g 1 a := by
    rw [mul_apply, mul_apply, th_sum, th_sum] at this; exact this
  have x : ∀ y b, Φ₃.per y 0 b = (2 * Real.pi * I)⁻¹ * thP (y 0) b := fun y b => (thFam.per_eq y b).1
  rw [z, x τ, x (moebiusAction₄ g τ) 0, x (moebiusAction₄ g τ) 1] at this
  refine mul_left_cancel₀ (inv_ne_zero two_pi_I_ne_zero) ?_
  linear_combination this
theorem Vel.Y (V : Vel g π h τ t t' (PeriodChangeMatrix g τ 0 0) κ w) (hτ : τ ∈ Φ₃.T) (z : PeriodChangeMatrix g τ 0 1 = 0) (N m) : ∃ c ≠ 0, ∀ i,
    Φ₃.Y N (g *ᵥ m) (π i) (moebiusAction₄ g τ) = c * vv h t (PeriodChangeMatrix g τ 0 0) w i fun a => Φ₃.Y N m a τ := by
  obtain ⟨c, c0, e⟩ := exists_raw_Y_eq_mul_sigma thFam 3 N m τ
  obtain ⟨c', c0', e'⟩ := exists_raw_Y_eq_mul_sigma thFam 3 N (g *ᵥ m) (moebiusAction₄ g τ)
  generalize hx : 8 * m 0 / N * thFam.P τ 0 + 8 * m 1 / N * thFam.P τ 1 = x at e
  have y : 8 * (g *ᵥ m) 0 / N * thFam.P (moebiusAction₄ g τ) 0 + 8 * (g *ᵥ m) 1 / N * thFam.P (moebiusAction₄ g τ) 1 = PeriodChangeMatrix g τ 0 0 * x := by
    simp only [← hx, thFam, mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]; push_cast
    linear_combination -(8 * m 0 / N) * automorphy_mul_period_row hτ z 0 - (8 * m 1 / N) * automorphy_mul_period_row hτ z 1
  refine ⟨c' * exp (κ * PeriodChangeMatrix g τ 0 0 / 2 * x ^ 2) / c ^ (2 * h + 1), div_ne_zero (mul_ne_zero c0' (exp_ne_zero _)) (pow_ne_zero _ c0), fun i => ?_⟩
  have n : ∏ k ∈ Finset.range h, fiT t ![0, 1, 1, 1] (w k) i i ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => by
    have := V.ne k (Finset.mem_range.1 hk) i
    fin_cases i <;> simpa [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] using this
  have q := V.map i x
  rw [e', y, funext e, velu_coordinates_smul, vv, Finset.prod_div_distrib, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ c0), ← mul_div_assoc, ← mul_div_assoc, eq_div_iff n]
  simp only [thFam]
  linear_combination c' * q
theorem Vel.comm (V : Vel g π h τ t t' (PeriodChangeMatrix g τ 0 0) κ w) (hτ : τ ∈ Φ₃.T) (hτ' : moebiusAction₄ g τ ∈ Φ₃.T) (z : PeriodChangeMatrix g τ 0 1 = 0) (σ : ℂ →+* ℂ) (a : σ t = t)
    (b : σ (PeriodChangeMatrix g τ 0 0) = PeriodChangeMatrix g τ 0 0) (c : ∀ k < h, ∀ i, σ (w k i) = w k i) {γ γ' : M2 ℤ_[3]} (S : Φ₃.Sends (fun F => σ (F τ)) (fun F => F τ) γ)
    (S' : Φ₃.Sends (fun F => σ (F (moebiusAction₄ g τ))) (fun F => F (moebiusAction₄ g τ)) γ') : γ' * g.map (↑) = g.map (↑) * γ := by
  ext i i'
  refine PadicInt.ext_of_toZModPow.1 fun ν => congrFun (congrFun (zmod_matrix_eq_of_mulVec_imp (g := 1) ((γ' * g.map ((↑) : ℤ → ℤ_[3])).map (PadicInt.toZModPow ν))
    ((g.map ((↑) : ℤ → ℤ_[3]) * γ).map (PadicInt.toZModPow ν)) fun m m' e => ?_) i) i'
  have G : ∀ m, cz (g := 1) (3 ^ ν) (g *ᵥ m) = (g.map ((↑) : ℤ → ℤ_[3])).map (PadicInt.toZModPow ν) *ᵥ cz (g := 1) _ m := fun m => funext fun i => by
    simp [cz, mulVec, dotProduct]
  obtain ⟨m₁, e₁⟩ := intCast_zmod_vector_surjective (g := 1) (γ.map (PadicInt.toZModPow ν) *ᵥ cz (g := 1) _ m)
  rw [Matrix.map_mul, ← mulVec_mulVec] at e ⊢
  obtain ⟨c₁, h₁⟩ := S ν m m₁ e₁
  obtain ⟨c₂, h₂⟩ := S' ν (g *ᵥ m) m' (e.trans (congrArg _ (G m).symm))
  obtain ⟨c₃, -, h₃⟩ := V.Y hτ z (3 ^ ν) m
  obtain ⟨c₄, n₄, h₄⟩ := V.Y hτ z (3 ^ ν) m₁
  have n₂ : c₂ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n⟩ := Y_nz hτ' ν (g *ᵥ m)
    exact n (by simpa using h₂ i)
  have := (torsionRelated_self (.id _) hτ' ν m' (g *ᵥ m₁)).1 ⟨σ c₃ * c₁ ^ (2 * h + 1) / (c₂ * c₄), fun i => by
    obtain ⟨i, rfl⟩ := π.surjective i
    have q := h₂ (π i)
    simp only [h₃, map_mul, velu_coordinates_map σ a b c] at q
    replace q := (congrArg (σ c₃ * ·) ((congrArg (vv h t _ w i) (funext h₁)).trans (velu_coordinates_smul c₁ i fun a => Φ₃.Y (3 ^ ν) m₁ a τ))).symm.trans q
    simp only [RingHom.id_apply, h₄]
    field_simp
    linear_combination -q⟩
  rw [one_mulVec, G, e₁] at this
  exact this.symm
theorem sim_iff (γ : M2 ℤ_[3]) (c) : γᵀ * Φ₃.E.map (↑) * γ = c • Φ₃.E.map (↑) ↔ γ.det = c := by
  rw [det_fin_two]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := congrFun (congrFun e 1) 0
    simp [SigFam.raw, Matrix.mul_apply, Fin.sum_univ_succ] at this
    linear_combination this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [SigFam.raw, Matrix.mul_apply, Fin.sum_univ_succ, ← e] <;> ring
theorem tensor_action_matrix_mul {S : Type} [CommRing S] (a b : M2 S) (c : TensorCoordinates₂ 1 k S) : tp (a * b) c = tp a (tp b c) := tensorPower_mul₃ a b c
theorem tensor_action_scalar_smul {S : Type} [CommRing S] (a : M2 S) (r : S) (c : TensorCoordinates₂ 1 k S) : tp a (r • c) = r • tp a c := funext fun x => by
  simp only [tp, slotwiseTensorAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
theorem three_adic_action_tensor_action (γ : M2 ℤ_[3]) (c : TensorCoordinates₂ 1 k ℤ) : act γ (tp g c) = act (γ * g.map (↑)) c := by
  rw [act, act, tensorPower_mul₃]; congr 1; funext x; simp [tp, slotwiseTensorAction]
theorem tensor_action_mem_intermediateField {K : IntermediateField ℚ ℂ} {a : M2 ℂ} {c : TensorCoordinates₂ 1 k ℂ} (u : ∀ i j, a i j ∈ K) (v : ∀ s, c s ∈ K) (s) : tp a c s ∈ K :=
  sum_mem fun _ _ => mul_mem (prod_mem fun _ _ => u _ _) (v _)
theorem fld_le {K : IntermediateField ℚ ℂ} : Φ₃.fld τ ≤ K ↔ BaseSubfield₂ ≤ K ∧ thT (τ 0) ∈ K := by
  refine sup_le_iff.trans (and_congr_right fun _ => IntermediateField.adjoin_le_iff.trans ⟨fun e => e (.inr ⟨0, rfl⟩), ?_⟩)
  rintro e _ (rfl | ⟨i, rfl⟩)
  exacts [K.zero_mem, e]
theorem Y_int {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (hτ : τ ∈ Φ₃.T) (q : BaseSubfield₂ ≤ K) (e : thT (τ 0) ∈ K) (m i) : IsIntegral ℚ (Φ₃.Y 3 m i τ) := by
  let φ := Pi.evalRingHom (fun _ : Φ₃.T => ℂ) ⟨τ, hτ⟩
  let A := K.toSubfield.toSubring.comap φ
  have P : Pol Φ₃ BaseSubfield₂ ≤ A := pol_ind (fun c k => q (mem_localizedIntegers_one_iff.1 k).1) fun _ => e
  have R : RegK Φ₃ BaseSubfield₂ ≤ A := reg_le P A.zero_mem (K.inv_mem (P (bd_mem std₃))) (K.inv_mem (natCast_mem K _))
  obtain ⟨B, b, c⟩ := (tw 1).int _ ((tw 1).fibreDerivative_mem m i 0)
  refine isIntegral_trans (A := K) _ ⟨B.map ((φ.comp (Subring.subtype _)).codRestrict K fun f => R f.2), b.map _, ?_⟩
  have := congrArg φ c
  rw [Polynomial.hom_eval₂, map_zero, derivZero_eq_raw_Y] at this
  rwa [Polynomial.eval₂_map]
theorem weightZero_pow_baseClass : W0 (pow e₀ k) := fun S _ a b => funext fun x => by
  have k4 : ∀ i j : Fin 2, !![a, -b; b, a] i 0 * !![a, -b; b, a] j 0 + !![a, -b; b, a] i 1 * !![a, -b; b, a] j 1 = (a ^ 2 + b ^ 2) * ((if i = j then 1 else 0 : ℤ) : S) := by
    simp only [Fin.forall_fin_two]
    simp; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  refine (tensorPower_pow_eq_prod _ e₀ x).trans ((Finset.prod_congr rfl fun t _ => (tensorPower_identityTensor_apply _ _).trans (k4 _ _)).trans ?_)
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply, smul_eq_mul, pow, eq_thetaClassIndexEquiv, Int.cast_prod, e₀]
theorem z0_mem : z₀ ∈ Φ₃.T := by simp [SigFam.raw, thFam, z₀]
theorem cls_base (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) {c : TensorCoordinates₂ 1 k ℤ} (W : W0 c) (K) (q : BaseSubfield₂ ≤ K) : Φ₃.Class 3 K z₀ c := by
  have hI : I ∈ K := q (IntermediateField.subset_adjoin _ _ rfl)
  have t0 : thT (z₀ 0) = -1 := th_I.1
  refine ⟨z0_mem, fld_le.2 ⟨q, t0 ▸ neg_mem K.one_mem⟩, fun s => ?_, fun σ γ r S E => ?_⟩
  · have n := thetaPeriod_ne_zero (τ := I) (by simp)
    have n' := two_pi_I_ne_zero
    obtain ⟨a, b, e, e'⟩ : ∃ a b : ℂ, a + b * I = (2 * Real.pi * I)⁻¹ * thW I ∧ a - b * I = (2 * Real.pi * I)⁻¹ * (Real.pi / thW I) := by
      generalize (2 * Real.pi * I)⁻¹ * thW I = u, (2 * Real.pi * I)⁻¹ * (Real.pi / thW I) = v
      exact ⟨(u + v) / 2, -I * (u - v) / 2, by linear_combination -(u - v) / 2 * I_sq, by linear_combination (u - v) / 2 * I_sq⟩
    have p : Φ₃.per z₀ = !![1, I; 1, -I] * !![a, -b; b, a] := by
      have x : ∀ j, Φ₃.per z₀ 0 j = (2 * Real.pi * I)⁻¹ * thP I j ∧ Φ₃.per z₀ 1 j = (2 * Real.pi * I)⁻¹ * thE I j := thFam.per_eq (l := 3) z₀
      simp only [thP, thE, th_I.2] at x
      generalize (2 * Real.pi * I : ℂ)⁻¹ = w at x e e'
      ext i j
      fin_cases i <;> fin_cases j <;> first | refine (x _).1.trans ?_ | refine (x _).2.trans ?_
      all_goals simp only [mul_apply, Fin.sum_univ_succ]; simp
      · linear_combination -e
      · linear_combination -I * e + b * I_sq
      · linear_combination -e'
      · linear_combination I * e' + b * I_sq
    have u : 2 * Real.pi * I * (a ^ 2 + b ^ 2) = (2 * I)⁻¹ := by
      rw [show a ^ 2 + b ^ 2 = (a + b * I) * (a - b * I) by linear_combination b ^ 2 * I_sq, e, e']
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    change _ * tp _ _ s ∈ K
    rw [p, tensor_action_matrix_mul, W, tensor_action_scalar_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, u]
    refine mul_mem (pow_mem (inv_mem (mul_mem (ofNat_mem K 2) hI)) _) (tensor_action_mem_intermediateField (fun i j => ?_) (fun _ => intCast_mem K _) s)
    fin_cases i <;> fin_cases j <;> simp [hI]
  obtain ⟨m, A⟩ := M.2.1 0 1 (by norm_num)
  have d : (!![0, -1; 1, 0] : M2 ℤ).det = 1 := by rw [det_fin_two]; simp
  obtain ⟨π, -, hπ⟩ := M.2.2.2.1 _ (d ▸ odd_one)
  have := (V 0 _ 0 π _ z0_mem (.inl rfl) ⟨d, fun _ => one_dvd _⟩ hπ).comm z0_mem (m.symm ▸ z0_mem) (by rw [A]; rfl) σ (by rw [t0]; simp)
    (by rw [A]; simpa using σ.commutes ⟨I, hI⟩) (fun _ l => absurd l (Nat.not_lt_zero _)) S (m.symm ▸ S)
  have e : γ = !![γ 0 0, -γ 1 0; γ 1 0, γ 0 0] := by
    have x := congrFun (congrFun this 0) 0
    have y := congrFun (congrFun this 1) 0
    simp [mul_apply, Fin.sum_univ_succ] at x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, y]
  have o := W ℤ_[3] 1 0
  rw [neg_zero, ← one_fin_two] at o
  obtain rfl : γ 0 0 ^ 2 + γ 1 0 ^ 2 = r := ((congrArg det e).trans ((det_fin_two _).trans (by simp [sq]))).symm.trans ((sim_iff _ _).1 E)
  exact (congrArg (act · c) e).trans ((W _ _ _).trans (congrArg _ (o.trans (by simp)).symm))

theorem classStatement_of_moebius_of_velu (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) : LegendreClassesLemma := fun k => ⟨weightZero_pow_baseClass, fun c => ⟨fun W => ⟨BaseSubfield₂, le_rfl, finiteDimensional_gaussianRationals, cls_base M V W⟩, by
  rintro τ g d ⟨K, q, fin, C⟩
  obtain ⟨hτ, f, r, -⟩ := C K le_rfl
  have tK := (fld_le.1 f).2
  obtain ⟨hτ', -, -, z, dt, dr, -⟩ := M.2.2.1 g (by omega) τ hτ
  obtain ⟨π, π0, hπ⟩ := M.2.2.2.1 g (by rcases d with d | d <;> rw [d] <;> decide)
  obtain ⟨h, w, v, U, wv⟩ : ∃ h w, ∃ v : Fin 4 → ℂ, Vel g π h τ (thT (τ 0)) (thT (moebiusAction₄ g τ 0)) (PeriodChangeMatrix g τ 0 0) (PeriodChangeMatrix g τ 1 0) w ∧ (∀ k < h, w k = v) ∧ ∀ i, IsIntegral ℚ (v i) := by
    rcases d with d | d
    · exact ⟨0, _, 0, V 0 g 0 π τ hτ (.inl rfl) ⟨d, fun _ => one_dvd _⟩ hπ, fun _ l => absurd l (Nat.not_lt_zero _), fun _ => isIntegral_zero⟩
    · obtain ⟨m, a, b⟩ := M.2.2.2.2.1 3 g Nat.prime_three d
      exact ⟨1, _, _, V 1 g m π τ hτ (.inr ⟨Nat.prime_three, a⟩) b hπ, fun _ l => by rw [Nat.lt_one_iff.1 l], fun i => Y_int hτ q tK _ i⟩
  have g0 : g.det ≠ 0 := by omega
  have μ0 : PeriodChangeMatrix g τ 0 0 ≠ 0 := left_ne_zero_of_mul (dt ▸ Int.cast_ne_zero.2 g0)
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range v) (by rintro _ ⟨i, rfl⟩; exact wv.2 i)
  let L := K ⊔ IntermediateField.adjoin ℚ (Set.range v)
  have wL : ∀ k < h, ∀ i, w k i ∈ L := fun k l i => wv.1 k l ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have tL : thT (τ 0) ∈ L := le_sup_left (a := K) tK
  have s : ∀ i ≠ 0, PeriodChangeMatrix g τ 0 0 ^ 2 * rt (thT (moebiusAction₄ g τ 0)) i + PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 ∈ L := fun i n => by
    obtain ⟨i, rfl⟩ := π.surjective i
    have := U.sum i fun e => n (e ▸ π0)
    rw [neg_mul, neg_eq_iff_eq_neg] at this
    rw [this, sub_add, neg_sub, sub_add_cancel]
    refine sub_mem ?_ (mul_mem (ofNat_mem L 2) (sum_mem fun k l => div_mem (add_mem (mul_mem ?_ (pow_mem (wL k (Finset.mem_range.1 l) _) _))
      (mul_mem ?_ (pow_mem (wL k (Finset.mem_range.1 l) _) _))) (pow_mem (wL k (Finset.mem_range.1 l) _) _))) <;> fin_cases i <;> simp [rt, tL]
  have s1 : PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 ∈ L := by simpa [rt] using s 1 (by decide)
  have s2 : PeriodChangeMatrix g τ 0 0 ^ 2 ∈ L := by simpa [rt] using sub_mem (s 2 (by decide)) s1
  have s3 : thT (moebiusAction₄ g τ 0) ∈ L := by simpa [rt, μ0] using div_mem (sub_mem (s 3 (by decide)) s1) s2
  have := IntermediateField.adjoin.finiteDimensional (IsIntegral.of_pow two_pos ((IsIntegral.of_finite ℚ (⟨_, s2⟩ : L)).map L.val))
  refine ⟨L ⊔ IntermediateField.adjoin ℚ {PeriodChangeMatrix g τ 0 0}, (q.le.trans le_sup_left).trans le_sup_left, inferInstance, fun K' le => ?_⟩
  have l1 : L ≤ K' := le_sup_left.trans le
  have l0 : K ≤ K' := le_sup_left.trans l1
  have μK : PeriodChangeMatrix g τ 0 0 ∈ K' := le (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ _))
  refine ⟨hτ', fld_le.2 ⟨q.le.trans l0, l1 s3⟩, fun x => ?_, fun σ γ' u S' E => ?_⟩
  · refine congrFun (dr k c) x ▸ tensor_action_mem_intermediateField (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨μK, z.symm ▸ K'.zero_mem⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) (fun s => l0 (r s)) x
    · simpa [μ0] using div_mem (l1 s1) μK
    · simpa [← dt, μ0] using div_mem (intCast_mem K' g.det) μK
  have fx : ∀ x ∈ K', σ x = x := fun x e => σ.commutes ⟨x, e⟩
  obtain ⟨γ, S⟩ := gal_ex hτ σ (fx _ (l0 tK))
  have e := U.comm hτ hτ' z σ (fx _ (l0 tK)) (fx _ μK) (fun k l i => fx _ (l1 (wL k l i))) S S'
  have e' : γ.det = u := by
    have := congrArg det e
    rw [det_mul, det_mul, (sim_iff _ _).1 E, mul_comm, ← Int.cast_det] at this
    exact (mul_left_cancel₀ (Int.cast_ne_zero.2 g0) this).symm
  have := (C K' l0).2.2.2 σ γ u S ((sim_iff _ _).2 e')
  rw [three_adic_action_tensor_action, three_adic_action_tensor_action, e, one_mul, ← mul_one (g.map _), mul_assoc, one_mul]
  exact (tensor_action_matrix_mul _ _ _).trans ((congrArg _ this).trans ((tensor_action_scalar_smul _ _ _).trans (congrArg _ (tensor_action_matrix_mul _ _ _).symm)))⟩⟩

end MumfordTateTateForms.LG.Sd
