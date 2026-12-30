import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.BlockShape
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K} {π : K}

theorem slopeBasis_const [IsUltrametricDist K] (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hp : si π = π)
    {D : ℕ} {m β : ℕ} (hm : β + 1 ≤ m) {G : Matrix (Fin D) (Fin D) K} {P U : GL (Fin D) K} {s : Fin D → ℤ}
    (hU : ∀ i j, ‖U.val i j‖ ≤ 1 ∧ ‖U⁻¹.val i j‖ ≤ 1 ∧ (s i ≠ s j → U.val i j = 0))
    (hG : G * P.val.map si = P.val * (diagonal (fun i => π ^ s i) * U.val)) {C : ℝ} (C1 : 1 ≤ C) :
    ∃ (c : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (h n : ℕ) (Q1 : Matrix (Fin h) (Fin D) K) (Q2 : Matrix (Fin h) (Fin n) K)
      (R1 : Matrix (Fin D) (Fin h) K) (R2 : Matrix (Fin n) (Fin h) K) (F : Matrix (Fin h) (Fin h) K),
      (∀ i j, ‖(π ^ m • F) i j‖ ≤ 1) → fromCols Q1 Q2 * fromRows R1 R2 = 1 → fromRows R1 R2 * fromCols Q1 Q2 = 1 →
      (∀ i j, ‖Q1 i j‖ ≤ C) → (∀ i j, ‖Q2 i j‖ ≤ C) → (∀ i j, ‖R1 i j‖ ≤ C) → (∀ i j, ‖R2 i j‖ ≤ C) →
      (∀ i j, ‖(R1 * F - G * R1.map si) i j‖ ≤ ε) → (∀ i j, ‖(R2 * F * Q2.map si) i j‖ ≤ 1) →
      ∃ (T : Matrix (Fin h) (Fin D ⊕ Fin n) K) (T' : Matrix (Fin D ⊕ Fin n) (Fin h) K), T * T' = 1 ∧
        (∀ i j, ‖π ^ c * T i j‖ ≤ 1 ∧ ‖π ^ c * T' j i‖ ≤ 1) ∧ hasDiagonalSlopeShape π β (T' * π ^ m • F * T.map si) := by
  have q0 := norm_pos_iff.2 h0
  obtain ⟨p', hp'⟩ := (Set.finite_range fun x : Fin D × Fin D =>
    max ‖P.val x.1 x.2‖ ‖P⁻¹.val x.1 x.2‖).bddAbove
  obtain ⟨p, p1, pa, pb⟩ : ∃ p : ℝ, 1 ≤ p ∧ (∀ i j, ‖P.val i j‖ ≤ p) ∧ ∀ i j, ‖P⁻¹.val i j‖ ≤ p :=
    ⟨max 1 p', le_max_left _ _, fun i j => le_max_of_le_right ((le_max_left _ _).trans (hp' ⟨(i, j), rfl⟩)),
      fun i j => le_max_of_le_right ((le_max_right _ _).trans (hp' ⟨(i, j), rfl⟩))⟩
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (show 0 < ‖π‖ ^ (β + 2) / (C * (C * p)) by positivity) h1
  rw [lt_div_iff₀ (by positivity), ← norm_pow] at ha
  set t := π ^ a with ht
  have t0 : t ≠ 0 := pow_ne_zero _ h0
  have t1 := norm_pos_iff.2 t0
  have t2 : 1 ≤ ‖t‖⁻¹ := one_le_inv₀ t1 |>.2 (by rw [ht, norm_pow]; exact pow_le_one₀ q0.le h1.le)
  have st : si t = t := by rw [ht, map_pow, hp]
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖t‖⁻¹ * (p * C)) by positivity) h1
  rw [lt_div_iff₀ (by positivity), ← norm_pow] at hc
  have big : ∀ x : K, ‖x‖ ≤ ‖t‖⁻¹ * (p * C) → ‖π ^ c * x‖ ≤ 1 := fun x hx => by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hc.le
  have CM : C ≤ ‖t‖⁻¹ * (p * C) :=
    (le_mul_of_one_le_left (by positivity) p1).trans (le_mul_of_one_le_left (by positivity) t2)
  have τC : ‖t‖ * (C * p) ≤ C := by
    have : ‖π‖ ^ (β + 2) ≤ 1 := pow_le_one₀ q0.le h1.le
    have : 0 < ‖t‖ * (C * p) := by positivity
    nlinarith
  refine ⟨c, ‖π‖ ^ (β + 2) * ‖t‖ / (p * C), by positivity, ?_⟩
  intro h n Q1 Q2 R1 R2 F hF q1 q2 b1 b2 b3 b4 hE hZ
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at q2
  have bQ : ∀ i j, ‖(t • (Q1 * P.val)) i j‖ ≤ ‖t‖ * (C * p) := fun i j => by
    rw [Matrix.smul_apply, norm_smul]; gcongr
    exact ultrametric_norm_matrix_mul_apply_le _ _ (by positivity) (by positivity) i j (b1 i) fun k => pa k j
  refine ⟨fromCols (t • (Q1 * P.val)) Q2, fromRows (t⁻¹ • (P⁻¹.val * R1)) R2, ?_, ?_, ?_⟩
  · rw [← q1, fromCols_mul_fromRows, fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ t0,
      Matrix.mul_assoc, ← Matrix.mul_assoc P.val, Units.mul_inv, Matrix.one_mul]
  · rintro i (j | j)
    · refine ⟨big _ ((bQ i j).trans (τC.trans CM)), big _ ?_⟩
      rw [fromRows_apply_inl, Matrix.smul_apply, norm_smul, norm_inv]; gcongr
      exact ultrametric_norm_matrix_mul_apply_le _ _ (by positivity) (by positivity) j i (pb j) fun k => b3 k i
    · exact ⟨big _ ((b2 i j).trans CM), big _ ((b4 j i).trans CM)⟩
  refine block_shape_of_approx_diagonal hs h0 h1 β (s := fun i => s i + m) U.mul_inv
    (fun i j => ⟨(hU i j).1, (hU i j).2.1, fun h => (hU i j).2.2 fun e => h (by rw [e])⟩) ?_ ?_ hF
    (ε := ‖π‖ ^ (β + 2) / C) (by positivity) (by positivity) τC (by field_simp; rfl) (by nlinarith) bQ b2 b4
    (fun i j => ?_) fun i j => ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ t0, Matrix.mul_assoc, ← Matrix.mul_assoc R1, q2.1,
      Matrix.one_mul, Units.inv_mul]
  · rw [Matrix.smul_mul, Matrix.mul_assoc, q2.2.1]; simp
  · have d : diagonal (fun i => π ^ (s i + m)) = π ^ m • diagonal fun i => π ^ s i := by
      rw [← diagonal_smul]; congr 1; funext i; simp [zpow_add₀ h0, mul_comm]
    have g : diagonal (fun i => π ^ s i) * U.val * P⁻¹.val.map si = P⁻¹.val * G := by
      rw [← Units.inv_mul_cancel_left P (_ * U.val), ← hG, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_map_mul_si,
        Units.mul_inv, Matrix.map_one _ (map_zero si) (map_one si), Matrix.mul_one]
    have ms : (t⁻¹ • (P⁻¹.val * R1)).map si = t⁻¹ • (P⁻¹.val.map si * R1.map si) := by
      rw [← matrix_map_mul_si]; ext; simp [st, -Matrix.map_mul]
    rw [d, ms]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc, g, smul_comm t⁻¹, ← smul_sub, ← smul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_sub, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_pow, norm_inv]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ q0.le h1.le)).trans
      ((mul_le_mul_of_nonneg_left (ultrametric_norm_matrix_mul_apply_le _ _ (by positivity) (by positivity) i j (pb i) fun k => hE k j)
        (by positivity)).trans_eq ?_)
    field_simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, norm_smul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hZ i j)).trans (pow_le_pow_of_le_one q0.le h1.le hm)

theorem exists_integral_lift_slopes {O : Type} [CommRing O] [IsLocalRing O] (ι : O →+* K) (inj : Function.Injective ι)
    (lf : ∀ x : K, ‖x‖ ≤ 1 → ∃ y, ι y = x) (so : O ≃+* O) (hσ : ∀ x, si (ι x) = ι (so x)) {π : O}
    (hπ : ¬ IsUnit π) (hp : so π = π) {h c β : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] (e0 : Fin h ≃ μ)
    (F : Matrix (Fin h) (Fin h) O) (T : Matrix (Fin h) μ K) (T' : Matrix μ (Fin h) K) (tt : T * T' = 1)
    (hT : ∀ i j, ‖ι π ^ c * T i j‖ ≤ 1 ∧ ‖ι π ^ c * T' j i‖ ≤ 1) (H : hasDiagonalSlopeShape (ι π) β (T' * F.map ι * T.map si)) :
    ∃ (D : ℕ) (hD : D ≤ h) (P P' : Matrix (Fin h) (Fin h) O) (sl : Fin h → ℕ) (U : Matrix (Fin h) (Fin h) O),
      P * P' = π ^ (c + c) • (1 : Matrix (Fin h) (Fin h) O) ∧
      P' * F * P.map so = π ^ (c + c) • (Matrix.diagonal (fun i => π ^ sl i) * U) ∧
      (∀ i : Fin h, (D ≤ i → sl i = β + 1) ∧ ((i : ℕ) < D → sl i ≤ β)) ∧ (∀ i j, sl i ≠ sl j → π ∣ U i j) ∧
      IsUnit (U.submatrix (Fin.castLE hD) (Fin.castLE hD)).det := by
  obtain ⟨sl, W0, W1, V0, eN, hW, sb⟩ := H
  let e := (Tuple.sort (sl ∘ e0)).trans e0
  have key : ∀ j : Fin h, j.1 < _ ↔ sl (e j) ≤ β := fun j =>
    Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort (sl ∘ e0))
  generalize hD' : Finset.card _ = D at key
  have hD : D ≤ h := hD' ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)
  choose P hP using fun i j => lf _ (hT i (e j)).1
  choose P' hP' using fun i j => lf _ (hT j (e i)).2
  choose X0 x0 using fun i j => lf _ (hW (e i) (e j)).1
  choose X1 x1 using fun i j => lf _ (hW (e i) (e j)).2.1
  choose Y0 y0 using fun i j => lf _ (hW (e i) (e j)).2.2.1
  have z : ∀ i j, sl (e i) ≠ sl (e j) → X0 i j = 0 := fun i j h =>
    inj (by rw [x0, map_zero, (hW _ _).2.2.2.1 h])
  refine ⟨D, hD, Matrix.of P, Matrix.of P', sl ∘ e, Matrix.of fun i j => X0 i j + π * X1 i j, ?_, ?_,
    fun i => ⟨fun hi => ?_, (key i).1⟩, fun i j h => ⟨X1 i j, by simp [z i j h]⟩, ?_⟩
  · ext i j; apply inj
    have := congrFun (congrFun tt i) j
    rw [Matrix.mul_apply, ← e.sum_comp] at this
    have o : ι ((1 : Matrix (Fin h) (Fin h) O) i j) = (1 : Matrix (Fin h) (Fin h) K) i j := by
      simp [Matrix.one_apply, apply_ite ι]
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, o, ← this, Matrix.mul_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, Matrix.of_apply, hP, hP', map_pow]; ring
  · ext i j; apply inj
    have := congrFun (congrFun eN (e i)) (e j)
    rw [diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [Matrix.smul_apply, diagonal_mul]
    simp only [smul_eq_mul, map_mul, map_pow, map_add, Matrix.of_apply, x0, x1, Function.comp, ← this,
      Matrix.mul_apply, map_sum, Matrix.map_apply, ← hσ (P _ _), hP, hP', hσ π, hp, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have := sb (e i)
    have := mt (key i).2 (by omega)
    change sl (e i) = _; omega
  · have u : (Matrix.of X0).submatrix (Fin.castLE hD) (Fin.castLE hD) *
        (Matrix.of Y0).submatrix (Fin.castLE hD) (Fin.castLE hD) = 1 := by
      ext i j; apply inj
      have hi := (key (Fin.castLE hD i)).1 i.2
      have := (hW _ (e (Fin.castLE hD j))).2.2.2.2 hi
      rw [Matrix.mul_apply, ← e.sum_comp] at this
      rw [Matrix.mul_apply, map_sum]
      refine (Fintype.sum_of_injective _ (Fin.castLE_injective hD) _ _ (fun k hk => ?_)
        fun k => by simp [x0, y0]).trans (this.trans (by simp [Matrix.one_apply, apply_ite ι]))
      rw [(hW _ _).2.2.2.1 fun h => hk ⟨⟨k, (key k).2 (h ▸ hi)⟩, rfl⟩, zero_mul]
    have u' := (Matrix.isUnit_det_of_right_inverse u).map (IsLocalRing.residue O)
    refine (isUnit_map_iff (IsLocalRing.residue O) _).1 ?_
    rw [RingHom.map_det] at u' ⊢
    convert u' using 2
    ext i j
    simp [(IsLocalRing.residue_eq_zero_iff π).2 hπ]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
