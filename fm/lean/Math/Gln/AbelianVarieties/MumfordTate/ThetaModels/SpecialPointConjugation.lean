import Gln.AbelianVarieties.MumfordTate.ThetaModels.ComplexLinearPullback
import Gln.AbelianVarieties.MumfordTate.ThetaModels.RationalPointDensity
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.RigiditySmallResidue
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem exists_pullback_thetaCoordinate_eq_sum_translate {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {v : Mat ℚ (g + g)} {D : ℕ} {α : Mat ℤ (g + g)}
    (hv : IsSymplecticMatrix v) (hD : D ≠ 0) (hα : zq α = (D : ℚ) • v) (hJ : qr v * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr v) (β) :
    ∃ c : (Fin (g + g) → Fin (8 * D)) → ℂ, ∀ (N : ℕ) l, X0 (per (cx k)) β (rr N (α *ᵥ l)) =
      ∑ b, c b * tr (rr (8 * D) fun i => ((b i : ℕ) : ℤ)) (thetaConstantWithChar (per (cx k))) (rr N ((D : ℤ) • l)) := by
  have s : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  have hv' : IsSymplecticMatrix (qr v) := hv.map (algebraMap ℚ ℝ)
  have e : per (cx (k * qr v)) = per (cx k) := by
    refine ((sim_complexify_iff_complexStructure_eq (hk.mul hv') hk).2 ?_).per_eq
    have : FrameComplexStructure₅ (k * qr v) = (qr v)⁻¹ * (FrameComplexStructure₅ k * qr v) := by
      simp only [FrameComplexStructure₅, Matrix.mul_inv_rev, mul_assoc]
    rw [this, ← hJ, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hv'.isUnit)]
  have a : qr (zq α) = (D : ℝ) • qr v := by
    rw [hα]; ext; simp [qr]
  have m : ∀ (N : ℕ) l, qr v *ᵥ rr N ((D : ℤ) • l) = rr N (α *ᵥ l) := fun N l => by
    rw [← intCast_mulVec_rationalPoint, a, smul_mulVec, ← mulVec_smul]
    congr 1
    ext; simp [rr, mul_div_assoc]
  have sec := (facts g).act k (qr v) _ hk hv' ((facts g).trans _ _ (ch β) s ((facts g).sec _ s))
  rw [e] at sec
  obtain ⟨c, hc⟩ := exists_eq_sum_translate_theta_of_periodic s (m := 8 * D) ⟨4 * D, by ring⟩ (by omega) sec fun l => by
    funext x
    have q := congrFun ((quasiperiodic_twist_and_thetaCoordinate (facts g) s fun b => (b, 0)).2 β (α *ᵥ l)) (qr v *ᵥ x)
    have z : zr (8 • α *ᵥ l) = qr v *ᵥ zr ((8 * D) • l) := by
      have := m 1 (8 • l)
      rw [mulVec_smul] at this
      convert this.symm using 2 <;> ext <;> simp [zr, rr]
      ring
    have E : ∀ x y, RealAlternatingForm (qr v *ᵥ x) (qr v *ᵥ y) = RealAlternatingForm x y := fun x y => by
      rw [RealAlternatingForm, mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← mul_assoc, hv', RealAlternatingForm,
        dotProduct_mulVec]
    rw [z, tr, E, ← mulVec_add] at q
    exact q
  exact ⟨c, fun N l => by rw [← hc, m]; rfl⟩

theorem calg_key {σ : ℂ ≃+* ℂ} {y F : (Fin (g + g) → ℝ) → ℂ} {D : ℕ} (hD : D ≠ 0)
    {U₀ α : Mat ℤ (g + g)} (p2 : ∀ l, tr (zr (2 • l)) F = F)
    {a : CharacteristicVector₂ (g + g) → (Fin (g + g) → Fin (8 * D)) → ℂ}
    (ha : ∀ β (N : ℕ) l, tr (ch β) y (rr N (α *ᵥ l)) =
      ∑ b, a β b * tr (rr (8 * D) fun i => ((b i : ℕ) : ℤ)) y (rr N ((D : ℤ) • l)))
    (L : ℕ) (U χ) (L0 : L ≠ 0) (dL : 8 * D ∣ L) (hC : Conj σ L y F U χ)
    (hU : ∀ i j, (2 * (8 * D : ℕ) ^ 2 : ℤ) ∣ (U - U₀) i j) : ∃ A : Mat ℤ (g + g),
      (∀ i j, (L : ℤ) ∣ (U * α - A * U) i j) ∧ ∀ l β, tr (rr 4 (U₀ *ᵥ nz4 β)) F (rr L (A *ᵥ l)) =
        ∑ b, σ (a β b) * tr (rr (8 * D) (U₀ *ᵥ fun i => ((b i : ℕ) : ℤ))) F ((D : ℝ) • rr L l) := by
  have d64 : (64 : ℤ) ∣ 2 * (8 * D : ℕ) ^ 2 := ⟨2 * (D : ℤ) ^ 2, by push_cast; ring⟩
  have m0 : 8 * D ≠ 0 := by omega
  have rD : ∀ (N : ℕ) (l : Fin (g + g) → ℤ), (D : ℝ) • rr N l = rr N ((D : ℤ) • l) := fun N l => by
    ext; simp [rr, mul_div_assoc]
  obtain ⟨V, v1, v2⟩ := exists_inv_mod ((hC.coprime L0).2.pow_right (n := 3))
  refine ⟨U * α * V, fun i j => ?_, fun l β => ?_⟩
  · have : U * α - U * α * V * U = -(U * α * (V * U - 1)) := by noncomm_ring
    rw [this, neg_apply, dvd_neg, mul_apply]
    exact Finset.dvd_sum fun t _ => (Dvd.dvd.trans ⟨8 * (L : ℤ) ^ 2, by ring⟩ (v2 t j)).mul_left _
  · have h1 := congrArg σ (ha β L (V *ᵥ l))
    rw [characteristic_eq_rationalPoint_four, conjugate_translate_apply_rationalPoint L0 (Dvd.dvd.trans ⟨2 * D, by ring⟩ dL) hC p2
      (fun i j => (Dvd.dvd.trans (by norm_num) d64).trans (hU i j)), map_sum,
      mulVec_mulVec, mulVec_mulVec] at h1
    refine h1.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_mul, conjugate_translate_apply_rationalPoint L0 dL hC p2 hU, rD]
    congr 1
    refine apply_ratVector_eq_of_periodic (tr_periodic p2 m0 _) L0 fun i => ?_
    have := dvd_mulVec_sub_mulVec_of_dvd_sub v1 ((D : ℤ) • l) i
    rw [one_mulVec, ← mulVec_mulVec, mulVec_smul V] at this
    obtain ⟨t, rfl⟩ := dL
    exact Dvd.dvd.trans ⟨2 * (t : ℤ), by push_cast; ring⟩ this

theorem special_point_conjugation_fixed {σ : ℂ ≃+* ℂ} {y F : (Fin (g + g) → ℝ) → ℂ} {Y G : Co g} {D B : ℕ} (hD : D ≠ 0)
    {U₀ α : Mat ℤ (g + g)} (pY : ∀ β l, tr (zr (8 • l)) (Y β) = Y β)
    (law : ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N y F U χ ∧
      ∀ i j, (2 * (8 * D : ℕ) ^ 2 : ℤ) ∣ (U - U₀) i j)
    (key : ∀ (L : ℕ) U χ, L ≠ 0 → 8 * D ∣ L → Conj σ L y F U χ →
      (∀ i j, (2 * (8 * D : ℕ) ^ 2 : ℤ) ∣ (U - U₀) i j) → ∃ A : Mat ℤ (g + g),
        (∀ i j, (L : ℤ) ∣ (U * α - A * U) i j) ∧
        ∀ l β, Y β (rr L (A *ᵥ l)) = G β ((D : ℝ) • rr L l))
    (hB : ∀ (N : ℕ) (A : Mat ℤ (g + g)), N ≠ 0 →
      (∀ l β, Y β (rr N (A *ᵥ l)) = G β ((D : ℝ) • rr N l)) →
      ∃ A' : Mat ℤ (g + g), (∀ i j, |A' i j| ≤ B) ∧ ∀ i j, (N : ℤ) ∣ (A - A') i j) :
    ∃ A : Mat ℤ (g + g), ∀ N : ℕ, N ≠ 0 → (∃ U χ, Conj σ N y F U χ ∧
      (∀ i j, (64 : ℤ) ∣ (U - U₀) i j) ∧ ∀ i j, (N : ℤ) ∣ (U * α - A * U) i j) ∧
      ∀ l β, Y β (rr N (A *ᵥ l)) = G β ((D : ℝ) • rr N l) := by
  have d64 : (64 : ℤ) ∣ 2 * (8 * D : ℕ) ^ 2 := ⟨2 * (D : ℤ) ^ 2, by push_cast; ring⟩
  have down : ∀ (M N : ℕ) (A : Mat ℤ (g + g)), N ≠ 0 → M ∣ N →
      (∀ l β, Y β (rr N (A *ᵥ l)) = G β ((D : ℝ) • rr N l)) →
      ∀ l β, Y β (rr M (A *ᵥ l)) = G β ((D : ℝ) • rr M l) := by
    rintro M _ A N0 ⟨t, rfl⟩ q l β
    have := q ((t : ℤ) • l) β
    rwa [mulVec_smul, rationalPoint_mul_smul (right_ne_zero_of_mul N0), rationalPoint_mul_smul (right_ne_zero_of_mul N0)] at this
  obtain ⟨α', -, fin⟩ := exists_forall_level (finite_integerMatrix_abs_le (g + g) B)
    (P := fun N A => (∃ U χ, Conj σ N y F U χ ∧ (∀ i j, (64 : ℤ) ∣ (U - U₀) i j) ∧
      ∀ i j, (N : ℤ) ∣ (U * α - A * U) i j) ∧
      ∀ l β, Y β (rr N (A *ᵥ l)) = G β ((D : ℝ) • rr N l))
    (fun M N A N0 d ⟨⟨U, χ, a, b, e⟩, q⟩ => ⟨⟨U, χ, a.of_dvd N0 d, b,
      fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j)⟩, down M N A N0 d q⟩)
    fun N N0 => by
      have L0 : N * (16 * N * (8 * D)) ≠ 0 := by positivity
      obtain ⟨U, χ, a, b⟩ := law _ L0
      obtain ⟨A, q1, q2⟩ := key _ U χ L0 ⟨N * (16 * N), by ring⟩ a b
      obtain ⟨A', r1, r2⟩ := hB _ A L0 q2
      refine ⟨A', r1, ⟨U, χ, a.of_dvd L0 ⟨_, rfl⟩, fun i j => d64.trans (b i j), fun i j => ?_⟩,
        fun l β => ?_⟩
      · refine (Int.natCast_dvd_natCast.2 (Dvd.intro (16 * N * (8 * D)) rfl)).trans ?_
        have : U * α - A' * U = U * α - A * U + (A - A') * U := by noncomm_ring
        rw [this, Matrix.add_apply]
        refine (q1 i j).add ?_
        rw [mul_apply]
        exact Finset.dvd_sum fun t _ => (r2 i t).mul_right _
      · rw [← down N _ A L0 ⟨_, rfl⟩ q2]
        exact (apply_ratVector_eq_of_periodic (pY β) N0 fun i =>
          Dvd.dvd.trans ⟨8 * (D : ℤ), by push_cast; ring⟩ (dvd_mulVec_sub_mulVec_of_dvd_sub r2 l i)).symm
  exact ⟨α', fin⟩

theorem exists_conjugation_intertwining_mod_level {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {v : Mat ℚ (g + g)} {D : ℕ} {α : Mat ℤ (g + g)}
    (hv : IsSymplecticMatrix v) (hD : D ≠ 0) (hα : zq α = (D : ℚ) • v) (hJ : qr v * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr v)
    (σ : ℂ ≃+* ℂ) : ∃ (k' : Mat ℝ (g + g)) (c : ℂ) (u : Fin (g + g) → ℤ) (α' U₀ : Mat ℤ (g + g)),
      IsSymplecticMatrix k' ∧ qr (zq α') * FrameComplexStructure₅ k' = FrameComplexStructure₅ k' * qr (zq α') ∧
      (∀ l, tr (zr (2 • l)) (tr (rr 2 u) (thetaConstantWithChar (per (cx k')))) = tr (rr 2 u) (thetaConstantWithChar (per (cx k')))) ∧
      ∀ N : ℕ, N ≠ 0 → ∃ U χ,
        Conj σ N (thetaConstantWithChar (per (cx k))) (c • tr (rr 2 u) (thetaConstantWithChar (per (cx k')))) U χ ∧
        (∀ i j, (64 : ℤ) ∣ (U - U₀) i j) ∧ ∀ i j, (N : ℤ) ∣ (U * α - α' * U) i j := by
  have s : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  obtain ⟨Ω, F, s', hF, law⟩ := exists_conjugate_siegelPoint_signedSection s σ
  obtain ⟨k', hk', rfl⟩ := s'.exists_frame
  obtain ⟨c, u, hc⟩ := (facts g).sign _ _ s' hF
  have p2 := translate_two_smul_eq_of_sign_eigen hF.2
  have m0 : 8 * D ≠ 0 := by omega
  obtain ⟨U₀, law⟩ := exists_conjugation_fixed_congruenceClass law (μ := 2 * (8 * D : ℕ) ^ 2) (by positivity)
  have d64 : (64 : ℤ) ∣ 2 * (8 * D : ℕ) ^ 2 := ⟨2 * (D : ℤ) ^ 2, by push_cast; ring⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨β, hβ⟩ := (facts g).nz _ s 0
    obtain ⟨U, χ, a, -⟩ := law 4 (by norm_num)
    have := a.1 (nz4 β)
    rw [hc, zero_smul, ← characteristic_eq_rationalPoint_four, Pi.zero_apply, map_eq_zero] at this
    exact hβ (by rwa [zero_add])
  choose a ha using exists_pullback_thetaCoordinate_eq_sum_translate hk hv hD hα hJ
  simp only [X0] at ha
  obtain ⟨Y, hY⟩ : ∃ Y : Co g, ∀ β, tr (rr 4 (U₀ *ᵥ nz4 β)) F = Y β := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Co g, ∀ β x,
      ∑ b, σ (a β b) * tr (rr (8 * D) (U₀ *ᵥ fun i => ((b i : ℕ) : ℤ))) F x = G β x :=
    ⟨_, fun _ _ => rfl⟩
  have sG : ∀ β, IsSec (per (cx k')) (G β) := fun β => by
    have := isSection_linearCombination (fun b : Fin (g + g) → Fin (8 * D) => (facts g).trans _ _
      (rr (8 * D) (U₀ *ᵥ fun i => ((b i : ℕ) : ℤ))) s' hF.1) fun b => σ (a β b)
    simp only [hG] at this
    exact this
  have cY : ∀ β, Continuous (Y β) := fun β => by
    rw [← hY]
    exact continuous_of_isSection ((facts g).trans _ _ _ s' hF.1)
  have cG : ∀ β, Continuous fun x : Fin (g + g) → ℝ => G β ((D : ℝ) • x) := fun β =>
    (continuous_of_isSection (sG β)).comp (continuous_const_smul _)
  have pY : ∀ β l, tr (zr (8 • l)) (Y β) = Y β := fun β l => by
    rw [← hY]
    exact tr_periodic (N := 4) p2 (by norm_num) _ l
  have key := calg_key (σ := σ) (U₀ := U₀) hD p2 ha
  simp only [hY, hG] at key
  have onto : ∀ β', ∃ (β : CharacteristicVector₂ (g + g)) (ζ : ℂ), X0 (per (cx k')) β' = ζ • Y β := fun β' => by
    obtain ⟨U, χ, a, b⟩ := law 2 (by norm_num)
    simp only [← hY, hc]
    exact exists_thetaCoordinate_eq_smul_translate (facts g) s' (by simpa using (a.coprime (by norm_num)).2)
      (fun i j => (Dvd.dvd.trans (by norm_num) d64).trans (b i j)) c0 u β'
  obtain ⟨B, hB⟩ := exists_small_residue cY cG
    (fun β => by
      obtain ⟨U, χ, a, b⟩ := law _ m0
      obtain ⟨A, -, q⟩ := key _ U χ m0 dvd_rfl a b
      have z : rr (8 * D) (0 : Fin (g + g) → ℤ) = 0 := by ext; simp [rr]
      have := q 0 β
      rw [mulVec_zero, z] at this
      exact this.symm)
    (fun l x => ⟨(ee (RealAlternatingForm (zr (8 • l)) x / 2))⁻¹, by rw [norm_inv, norm_expTwoPiI_eq_one, inv_one], fun β => by
      rw [eq_inv_mul_iff_mul_eq₀ (expTwoPiI_ne_zero _)]
      exact congrFun (pY β l) x⟩)
    fun x e q => by
      simpa using (facts g).inj _ s' x 0 e fun β' => by
        obtain ⟨β, ζ, z⟩ := onto β'
        change X0 _ β' x = e * X0 _ β' 0
        rw [z, Pi.smul_apply, Pi.smul_apply, q, smul_eq_mul, smul_eq_mul]
        ring
  obtain ⟨α', fin⟩ := special_point_conjugation_fixed (G := G) hD pY law key hB
  refine ⟨k', c, u, α', U₀, hk', commute_complexStructure_of_pullback_section hk' D fun β' => ?_, fun l => ?_,
    fun N N0 => by rw [← hc]; exact (fin N N0).1⟩
  · obtain ⟨β, ζ, z⟩ := onto β'
    have := eq_of_continuous_of_eq_on_rationalPoints ((cY β).comp (continuous_const.matrix_mulVec continuous_id :
      Continuous fun x => qr (zq α') *ᵥ x)) (cG β) fun N l N0 => by
        rw [Function.comp_apply, intCast_mulVec_rationalPoint]
        exact (fin N N0).2 l β
    refine ⟨_, isSection_linearCombination (T := Unit) (fun _ => sG β) fun _ => ζ, fun x => ?_⟩
    rw [z, Fintype.sum_unique, ← congrFun this x, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  · have := p2 l
    rw [hc, translate_const_smul] at this
    exact smul_right_injective _ c0 this

end MumfordTateTateForms
