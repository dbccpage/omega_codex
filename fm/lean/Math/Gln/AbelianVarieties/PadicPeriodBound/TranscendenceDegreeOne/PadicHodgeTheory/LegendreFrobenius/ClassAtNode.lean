import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.Adjugate

open Complex Matrix Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd.R
open Raw
theorem z_mem : z₀ ∈ Φ₃.T := show 0 < I.im by simp
theorem m00 (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : A 0 1 = 0) : (A * B) 0 0 = A 0 0 * B 0 0 := by simp [Matrix.mul_apply, h]
theorem conj {a b q : ℤ} (g : Matrix (Fin 2) (Fin 2) ℤ) (d : g.det ≠ 0) (e : a ^ 2 + b ^ 2 = q) (o : Odd q) (hb : 2 * g.det ∣ b) :
    ∃ g' : M2 ℤ, g'.det = q ∧ Prm g' 1 ∧ g' * g = g * !![a, -b; b, a] := by
  obtain ⟨b, rfl⟩ := hb
  have k : (a • 1 + (2 * b) • (g * !![0, -1; 1, 0] * ad g)) * g = g * !![a, -(2 * g.det * b); 2 * g.det * b, a] := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, (ad_mul g).1, mul_smul_comm, one_mul, mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j <;> simp <;> ring
  refine ⟨_, mul_right_cancel₀ d ?_, fun i => ?_, k⟩
  · have := congrArg det k
    rw [det_mul, det_mul, det_fin_two_of] at this
    exact this.trans (by rw [← e]; ring)
  · have a1 : (a : ZMod 2) = 1 := by
      rw [ZMod.intCast_eq_one_iff_odd]
      rw [← e, Int.odd_add, mul_assoc] at o
      simpa [Int.odd_pow, Int.even_pow] using o
    have t : (2 : ZMod 2) = 0 := rfl
    have : (a • 1 + (2 * b) • (g * !![0, -1; 1, 0] * ad g)).map ((↑) : ℤ → ZMod 2) = 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; simp [a1, t]
    exact (congrArg (· *ᵥ hv i) this).trans (one_mulVec _)
theorem deRham_class_int_smul {k : ℕ} (r : ℤ) (c : TensorCoordinates₂ 1 k ℤ) (τ) : (Φ₃.deRhamFormOfTensor (r • c) · τ) = (r : ℂ) • (Φ₃.deRhamFormOfTensor c · τ) := funext fun s => by
  have : (fun t => ((r • c) t : ℂ)) = (r : ℂ) • fun t => (c t : ℂ) := funext fun t => by simp
  simp only [deRhamFormOfTensor]; rw [this, tensorProdAction_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem node (M : LegendreMoebiusStatement) (Cn : CanonicalIsogenyLiftsFrobenius) {T : TransportType} (Is : Isog T) {q k : ℕ} [hq : Fact q.Prime] (j : ℂ →+* ℂ_[q]) {g : M2 ℤ} {c : TensorCoordinates₂ 1 k ℤ} {a b : ℤ} (h2 : q ≠ 2)
    (d : 0 < g.det) (w : W0 c) (e : a ^ 2 + b ^ 2 = q) (hb : 2 * g.det ∣ b) (s : ‖j (a + b * I)‖ < 1) {y} (hy : tj j (moebiusAction₄ g z₀) = y) (G : Gd y) :
    ‖y - y ^ q‖ < 1 ∧ (T q y y).det = q ∧
      tp (T q y y) (fun s => j (Φ₃.deRhamFormOfTensor (tp g c) s (moebiusAction₄ g z₀))) = (q : ℂ_[q]) ^ k • fun s => j (Φ₃.deRhamFormOfTensor (tp g c) s (moebiusAction₄ g z₀)) := by
  obtain ⟨g', d', pr, k'⟩ := conj g d.ne' e (by exact_mod_cast hq.out.odd_of_ne_two h2) hb
  have q0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  obtain ⟨-, m1, m2, -⟩ := M
  obtain ⟨z1, z2⟩ := m1 a b (e ▸ q0.ne')
  obtain ⟨t1, -, -, t2, t3, -, t4⟩ := m2 g d z₀ z_mem
  obtain ⟨u1, u2⟩ := t4 g' (d' ▸ q0)
  obtain ⟨v1, v2⟩ := (m2 !![a, -b; b, a] (by rw [det_fin_two_of]; linarith) z₀ z_mem).2.2.2.2.2.2 g d
  obtain ⟨-, -, -, s2, s3, s4, -⟩ := m2 g' (d' ▸ q0) _ t1
  rw [k'] at u1 u2
  rw [u1, z1] at v1
  rw [u2, z1, z2] at v2
  have μ : PeriodChangeMatrix g' (moebiusAction₄ g z₀) 0 0 = a + b * I := by
    have := congrFun (congrFun v2 0) 0
    rw [m00 _ _ s2, m00 _ _ t2, mul_comm] at this
    exact mul_left_cancel₀ (left_ne_zero_of_mul (t3.trans_ne (by exact_mod_cast d.ne'))) this
  obtain ⟨n1, ⟨ε, A, B, C, fb⟩, -⟩ := Cn q j g' _ t1 h2 d' pr (hy ▸ G) (μ ▸ s)
  rw [v1, hy] at n1 fb
  have s3' := congrArg j s3
  rw [_root_.map_mul, d', _root_.map_intCast, Int.cast_natCast] at s3'
  have μ0 := left_ne_zero_of_mul (s3' ▸ (by exact_mod_cast hq.out.ne_zero : (q : ℂ_[q]) ≠ 0))
  have ε2 : ((ε : ℤ) : ℂ_[q]) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have ε0 : ((ε : ℤ) : ℂ_[q]) ≠ 0 := fun z => by simp [z] at ε2
  simp only [Units.smul_def, zsmul_eq_mul] at fb
  have t := Is q y y _ _ A B C h2 G n1 (mul_ne_zero ε0 μ0) fb
  have t' : T q y y = ((ε : ℤ) : ℂ_[q]) • (PeriodChangeMatrix g' (moebiusAction₄ g z₀)).map j := by
    rw [t]; ext i i'; fin_cases i <;> fin_cases i'
    · rfl
    · exact (show _ * j (PeriodChangeMatrix g' (moebiusAction₄ g z₀) 0 1) = 0 by rw [s2]; simp).symm
    · rfl
    · change (q : ℂ_[q]) / _ = _ * j (PeriodChangeMatrix g' (moebiusAction₄ g z₀) 1 1)
      rw [div_eq_iff (mul_ne_zero ε0 μ0)]; linear_combination -s3' - j (PeriodChangeMatrix g' (moebiusAction₄ g z₀) 0 0) * j (PeriodChangeMatrix g' (moebiusAction₄ g z₀) 1 1) * ε2
  refine ⟨n1, by rw [t, det_fin_two_of]; field_simp; simp, ?_⟩
  have c1 : tp g' (tp g c) = (q : ℤ) ^ k • tp g c := by
    have := w ℤ a b
    simp only [Int.cast_id, e] at this
    rw [← tensor_power_action_mul₂, k', tensor_power_action_mul₂, this, tensor_power_action_smul]
  have c2 := congrArg (j ∘ ·) (s4 k (tp g c))
  simp only [c1, v1, tensor_power_action_map] at c2
  rw [deRham_class_int_smul] at c2
  rw [t', tensorPower_smul_matrix₂, pow_mul, ε2, one_pow, one_smul]
  exact c2.symm.trans (funext fun s => by simp)
theorem deg_le (P : ℤ[X]) : (aeval (MvPolynomial.X (some 0) : MvPolynomial (Option (Fin 1)) ℤ) P).totalDegree ≤ P.natDegree := by
  rw [aeval_eq_sum_range]
  exact MvPolynomial.totalDegree_finsetSum_le fun i l => (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_X_pow _ _).trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 l)))

theorem _root_.MumfordTateTateForms.LG.Sd.frobenius_class_at_node_of (M : LegendreMoebiusStatement) (hJ : TransportMatrixLemma) (V : ValStmt) (Ke : Sd.KedlayaProposition) (Cn : CanonicalIsogenyLiftsFrobenius) (En : DegreeOnePrimeIsNorm) : LegendreFrobeniusLemma := fun k J _ g c h => by
  obtain ⟨T, Fl, Ra, Is⟩ := Ke
  choose n hn using fun i => (h i).1
  have d : ∀ i, 0 < (g i).det := fun i => by rw [hn]; positivity
  have mem := fun i => (M.2.2.1 _ (d i) z₀ z_mem).1
  choose C₁ h₁ using fun i => good_parameter_of_isAlgebraic_large_prime (h i).2.2 (th_sig (mem i)).ne
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  obtain ⟨C₂, h₂⟩ := (Set.finite_range C₁).bddAbove
  obtain ⟨K, K1, K2, K3⟩ := En N
  refine ⟨K, K1, K2, fun K' l => ⟨8, fun m => ?_⟩⟩
  obtain ⟨C₃, h₃⟩ := K3 K' l
  obtain ⟨C₄, h₄⟩ := Ra (m + 2)
  refine ⟨C₂ + C₃ + C₄ + 3, fun q _ j l r => ?_⟩
  have h2 : q ≠ 2 := by omega
  have G : ∀ i, Gd (tj j (moebiusAction₄ (g i) z₀)) := fun i => h₁ i q j ((h₂ ⟨i, rfl⟩).trans (by omega))
  obtain ⟨a, b, e, hb, s⟩ := h₃ q j (by omega) r
  obtain ⟨φ, δ, d1, d2, ap⟩ := h₄ q (by omega)
  have up : C₄ * q ≤ (C₂ + C₃ + C₄ + 3) * q := Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun i => (V q j _ (mem i) h2 (G i)).1, (ad φ).map (aeval (.X (some 0))), aeval (.X (some 0)) δ, (deg_le δ).trans (d1.trans up),
    fun s t => (deg_le _).trans (le_trans ?_ up), fun i x nx => ?_⟩
  · fin_cases s <;> fin_cases t
    exacts [d2 1 1, (natDegree_neg _).trans_le (d2 0 1), (natDegree_neg _).trans_le (d2 1 0), d2 0 0]
  intro ev f
  obtain ⟨n1, n2, n3⟩ := node M Cn Is j h2 (d i) (h i).2.1 e
    (.trans (by rw [hn]; exact mul_dvd_mul_left _ (pow_dvd_pow _ (hN ⟨i, rfl⟩))) hb) s rfl (G i)
  have x1 : ‖x 0 - tj j (moebiusAction₄ (g i) z₀)‖ < 1 := nx 0
  have gx := good_point_of_norm_sub_lt_one (G i) x1
  have x2 : ‖x 0 ^ q - tj j (moebiusAction₄ (g i) z₀)‖ < 1 := by
    have := (norm_sub_le_max_padicComplex₅ _ _).trans_lt (max_lt ((pow_near gx.1.le (G i).1.le q).trans_lt x1) n1)
    rwa [sub_sub_sub_cancel_right] at this
  have fl := Fl q _ _ _ _ h2 (G i) n1 x1 x2
  have j1 := (hJ q _ h2 (G i)).2.2
  have f1 : f x = _ := ((V q j _ (mem i) h2 (G i)).2 x nx).2 k (tp (g i) (c i))
  have f2 : f (x ^ q) = _ := ((V q j _ (mem i) h2 (G i)).2 (x ^ q) fun s => Subsingleton.elim 0 s ▸ x2).2 k (tp (g i) (c i))
  have ee : ∀ P : ℤ[X], ev (aeval (.X (some 0)) P) = aeval (x 0) P := fun P => by rw [← aeval_algHom_apply, MvPolynomial.aeval_X]; rfl
  have e2 : ((ad φ).map (aeval (.X (some 0)))).map ev = ad (φ.map (aeval (x 0))) := by
    ext s t; rw [Matrix.map_apply, Matrix.map_apply, ee]; fin_cases s <;> fin_cases t <;> simp [ad]
  rw [ee, e2]
  exact ⟨(ap _ gx).1, R.flip (T q (x 0) (x 0 ^ q)) _ _ (f x) (f (x ^ q)) (by simpa [(j1 _ x1).1, (j1 _ x2).1, n2] using congrArg det fl)
    (by rw [f1, f2, ← tensor_power_action_mul₂, fl, tensor_power_action_mul₂, n3, tensor_power_action_smul]; rfl) (ap _ gx).1 fun a b => ⟨ev_le gx.1.le _, (ap _ gx).2 a b⟩⟩

end MumfordTateTateForms.LG.Sd.R
