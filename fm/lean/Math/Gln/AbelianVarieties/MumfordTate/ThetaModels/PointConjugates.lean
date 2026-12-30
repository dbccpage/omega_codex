import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.ThetaModels.ComplexLinearPullback
import Gln.AbelianVarieties.MumfordTate.ThetaModels.RationalPointDensity
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ConjugationQuotient
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem dvd_sub_entries_iff_mapMatrix_zmod_eq {n M : ℕ} {A B : Mat ℤ n} : (∀ i j, (M : ℤ) ∣ (A - B) i j) ↔
    (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).symm

theorem symplecticSimilitude_mod_iff_mapMatrix_zmod {M : ℕ} {U : Mat ℤ (g + g)} {χ : ℤ} :
    (∀ i j, (M : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j) ↔
    ((Int.castRingHom (ZMod M)).mapMatrix U)ᵀ * (Int.castRingHom (ZMod M)).mapMatrix (StandardAlternatingMatrix₂ ℤ g) *
      (Int.castRingHom (ZMod M)).mapMatrix U = χ • (Int.castRingHom (ZMod M)).mapMatrix (StandardAlternatingMatrix₂ ℤ g) := by
  rw [dvd_sub_entries_iff_mapMatrix_zmod_eq, map_mul, map_mul, map_zsmul]
  rfl

theorem expTwoPiI_intCast_div_eq_zpow (a : ℤ) (M : ℝ) : ee (a / M) = ee (1 / M) ^ a := by
  rw [ee, ee, ← exp_int_mul]
  congr 1
  push_cast
  ring

theorem conjugation_matrix_conj_of_intertwining {τ γ σ : ℂ ≃+* ℂ} (e : ∀ x, τ (γ x) = σ (τ x)) {L : ℕ} (hL : L ≠ 0)
    {y F : (Fin (g + g) → ℝ) → ℂ} (hp : ∀ l, tr (zr (2 • l)) F = F) {V U W : Mat ℤ (g + g)} {χ χ' : ℤ}
    (h : Conj τ L y F V χ') (k : Conj γ L y y U χ)
    (hW : ∀ i j, ((2 * L) ^ 2 : ℤ) ∣ (V * W - 1) i j) : Conj σ L F F (V * U * W) χ := by
  refine ⟨fun m => ?_, ?_, ?_⟩
  · have : F (rr L (V *ᵥ W *ᵥ m)) = F (rr L m) := by
      refine apply_ratVector_eq_of_periodic hp hL fun i => ?_
      have := dvd_mulVec_sub_mulVec_of_dvd_sub hW m i
      rw [one_mulVec, ← mulVec_mulVec] at this
      convert this using 1
      push_cast
      ring
    rw [← this, ← h.1, ← e, k.1, h.1, ← mulVec_mulVec, ← mulVec_mulVec]
  · obtain ⟨a, ha⟩ := exists_chi τ.symm (M := 2 * L ^ 2) (by positivity)
    push_cast at ha
    have k2 := k.2.1
    rw [expTwoPiI_intCast_div_eq_zpow] at ha k2 ⊢
    generalize ee (1 / (2 * (L : ℝ) ^ 2)) = ζ at *
    have t : τ (ζ ^ a) = ζ := by rw [← ha, τ.apply_symm_apply]
    calc σ ζ = σ (τ (ζ ^ a)) := by rw [t]
      _ = τ ((ζ ^ a) ^ χ) := by rw [← e, map_zpow₀, k2, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
      _ = ζ ^ χ := by rw [map_zpow₀, t]
  · have c : (2 * L ^ 2 : ℤ) = ((2 * L ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    have h1 := h.2.2
    have h2 := k.2.2
    have h3 : ∀ i j, (2 * L ^ 2 : ℤ) ∣ (V * W - 1) i j := fun i j =>
      Dvd.dvd.trans ⟨2, by ring⟩ (hW i j)
    rw [c] at h1 h2 h3 ⊢
    rw [symplecticSimilitude_mod_iff_mapMatrix_zmod] at h1 h2 ⊢
    rw [dvd_sub_entries_iff_mapMatrix_zmod_eq, map_mul, map_one] at h3
    rw [map_mul, map_mul]
    generalize (Int.castRingHom (ZMod (2 * L ^ 2))).mapMatrix (StandardAlternatingMatrix₂ ℤ g) = E at *
    generalize (Int.castRingHom (ZMod (2 * L ^ 2))).mapMatrix V = V at *
    generalize (Int.castRingHom (ZMod (2 * L ^ 2))).mapMatrix U = U at *
    generalize (Int.castRingHom (ZMod (2 * L ^ 2))).mapMatrix W = W at *
    have h4 : χ' • (Wᵀ * E * W) = E := by
      calc χ' • (Wᵀ * E * W) = Wᵀ * (Vᵀ * E * V) * W := by
            rw [h1, Matrix.mul_smul, Matrix.smul_mul]
        _ = (V * W)ᵀ * E * (V * W) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = E := by rw [h3, transpose_one, Matrix.one_mul, Matrix.mul_one]
    calc (V * U * W)ᵀ * E * (V * U * W) = Wᵀ * (Uᵀ * (Vᵀ * E * V) * U) * W := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = χ • χ' • (Wᵀ * E * W) := by
          rw [h1, Matrix.mul_smul, Matrix.smul_mul, h2, smul_comm]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = χ • E := by rw [h4]

theorem exists_padic_intertwiner_of_levelwise {n l : ℕ} [Fact l.Prime] (V : ℕ → Mat ℤ n) (h : ∀ ν, IsCoprime (V ν).det l) :
    ∃ ρ : Mat ℤ_[l] n, IsUnit ρ ∧ ∀ R R' : Mat ℤ_[l] n,
      (∀ ν, R'.map (PadicInt.toZModPow ν) * (V ν).map (↑) =
        (V ν).map (↑) * R.map (PadicInt.toZModPow ν)) → R' * ρ = ρ * R := by
  let x : ℕ → Fin n → Fin n → ℤ_[l] := fun ν i j => V ν i j
  obtain ⟨ρ, φ, hφ, t⟩ := CompactSpace.tendsto_subseq x
  refine ⟨of ρ, ?_, fun R R' k => ?_⟩
  · rw [isUnit_iff_isUnit_det, PadicInt.isUnit_iff]
    have c : Continuous fun a : Fin n → Fin n → ℤ_[l] => ‖(of a).det‖ :=
      (Continuous.matrix_det (A := fun a : Fin n → Fin n → ℤ_[l] => of a) continuous_id).norm
    refine tendsto_nhds_unique ((c.tendsto ρ).comp t) (tendsto_const_nhds.congr fun ν => ?_)
    have e : (of (x (φ ν))).det = ((V (φ ν)).det : ℤ_[l]) :=
      ((Int.castRingHom ℤ_[l]).map_det (V (φ ν))).symm
    show 1 = ‖(of (x (φ ν))).det‖
    rw [e]
    exact (PadicInt.norm_intCast_eq_one_iff.2 (h _)).symm
  · rw [← sub_eq_zero]
    ext1 i j
    have c : Continuous fun a : Fin n → Fin n → ℤ_[l] => (R' * of a - of a * R) i j := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, of_apply]
      fun_prop
    refine tendsto_nhds_unique ((c.tendsto ρ).comp t) ?_
    have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have z : Filter.Tendsto (fun ν : ℕ => ((l : ℝ)⁻¹) ^ φ ν) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l1)).comp
        hφ.tendsto_atTop
    refine squeeze_zero_norm (fun ν => ?_) z
    rw [inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    have := congrFun (congrFun (k (φ ν)) i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at this
    simp only [Function.comp, Matrix.sub_apply, Matrix.mul_apply, of_apply, x, map_sub, map_sum, map_mul,
      map_intCast, this, sub_self]

theorem translate_neg_half_translate_half (F : (Fin (g + g) → ℝ) → ℂ) (h : Fin (g + g) → ℤ) :
    tr (rr 2 (-h)) (tr (rr 2 h) F) = F := by
  have e : rr 2 (-h) = -rr 2 h := by ext i; simp [rr, neg_div]
  have z : RealAlternatingForm (rr 2 h) (-rr 2 h) = 0 := by
    rw [realSymplecticForm_eq_dotProduct_sub, sub_eq_zero, dotProduct_comm]
    simp [dotProduct, fs, sn]
  rw [tr_tr, e, z, neg_add_cancel]
  ext x
  simp [tr, RealAlternatingForm, ee]

theorem Pt.hasConj (z : Pt g) : HasConj z := by
  intro τ
  have hg : 0 < g := Nat.pos_of_ne_zero fun e => z.X.ψ_ne (by subst e; ext i; exact i.elim0)
  have hF := facts g
  obtain ⟨Ω', F, s, sg, law⟩ := exists_conjugate_siegelPoint_signedSection z.sieg τ
  obtain ⟨c₁, h, hc⟩ := hF.sign Ω' F s sg
  obtain ⟨k', hk', rfl⟩ := s.exists_frame
  have c0 : c₁ ≠ 0 := by
    rintro rfl
    obtain ⟨β, hβ⟩ := hF.nz _ z.sieg 0
    obtain ⟨U, χ, a⟩ := law 4 (by norm_num)
    have := a.1 (nz4 β)
    rw [hc, zero_smul, Pi.zero_apply, map_eq_zero_iff _ τ.injective] at this
    rw [zero_add, characteristic_eq_rationalPoint_four] at hβ
    exact hβ this
  have law' : ∀ N : ℕ, ∃ U χ, N ≠ 0 →
      Conj τ (2 * (8 * N)) (z.c • thetaConstantWithChar (per (cx z.k))) (τ z.c • F) U χ := fun N => by
    by_cases hN : N = 0
    · exact ⟨0, 0, fun a => (a hN).elim⟩
    obtain ⟨U, χ, a⟩ := law (2 * (8 * N)) (by omega)
    refine ⟨U, χ, fun _ => ⟨fun m => ?_, a.2⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, a.1]
  choose V χ' hV using law'
  have hp : ∀ l, tr (zr (2 • l)) (τ z.c • F) = τ z.c • F := fun l => by
    rw [translate_const_smul, translate_two_smul_eq_of_sign_eigen sg.2]
  have back : tr (rr 2 (-h)) (τ z.c • F) = (τ z.c * c₁) • thetaConstantWithChar (per (cx k')) := by
    rw [hc, translate_const_smul, translate_const_smul, translate_neg_half_translate_half, smul_smul]
  have := z.fin
  obtain ⟨P, -, hP⟩ := exists_pt hg hk' (Rel := fun σ N U => ∃ γ : ℂ ≃ₐ[z.K] ℂ,
      (∀ x, τ (γ x) = σ (τ x)) ∧ ∀ M : ℕ, M ∣ N →
        U.map (Int.cast : ℤ → ZMod M) * (V N).map (↑) = (V N).map (↑) * z.X.r M γ) (by
    refine ⟨z.K.map (τ : ℂ →+* ℂ).toRatAlgHom, τ z.c * c₁,
      (IntermediateField.equivMap _ _).toLinearEquiv.finiteDimensional,
      mul_ne_zero ((map_ne_zero_iff _ τ.injective).2 z.c_ne) c0, fun σ hσ N hN => ?_⟩
    let γ : ℂ ≃ₐ[z.K] ℂ := AlgEquiv.ofRingEquiv (f := (τ.trans σ).trans τ.symm) fun x => by
      show τ.symm (σ (τ x)) = x
      rw [hσ (τ x) ⟨x, x.2, rfl⟩, τ.symm_apply_apply]
    have e : ∀ x, τ (γ x) = σ (τ x) := fun x => τ.apply_symm_apply _
    have L0 : 2 * (8 * N) ≠ 0 := by omega
    obtain ⟨U, χ, a1, a2, a3, -⟩ := z.law γ _ L0
    obtain ⟨W, w1, w2⟩ := exists_inv_mod (((hV N hN).coprime L0).2.pow_right (n := 2))
    have b := conjugation_matrix_conj_of_intertwining (γ := γ.toRingEquiv) e L0 hp (hV N hN) a1 w1
    have one : ∀ i j, (32 : ℤ) ∣ (V N * U * W - 1) i j := by
      have w : ∀ i j, ((32 : ℕ) : ℤ) ∣ (V N * W - 1) i j := fun i j =>
        Dvd.dvd.trans ⟨32 * N ^ 2, by push_cast; ring⟩ (w1 i j)
      have a : ∀ i j, ((32 : ℕ) : ℤ) ∣ (U - 1) i j := a2
      show ∀ i j, ((32 : ℕ) : ℤ) ∣ (V N * U * W - 1) i j
      rw [dvd_sub_entries_iff_mapMatrix_zmod_eq] at w a ⊢
      rw [map_mul, map_mul, a, map_one, mul_one, ← map_mul, w, map_one]
    have b2 := b.tr L0 (((8 * N : ℕ) : ℤ) • (-h))
    rw [mulVec_smul, rationalPoint_mul_smul (by omega), rationalPoint_mul_smul (by omega),
      tr_congr (m := (V N * U * W) *ᵥ (-h)) (m' := -h) hp two_ne_zero fun i => by
        have := dvd_mulVec_sub_mulVec_of_dvd_sub one (-h) i
        rw [one_mulVec] at this
        exact Dvd.dvd.trans ⟨4, by norm_num⟩ this, back] at b2
    refine ⟨_, χ, b2.of_dvd L0 ⟨16, by ring⟩, one, γ, e, fun M hM => ?_⟩
    have d : M ∣ 2 * (8 * N) := hM.trans ⟨16, by ring⟩
    have w : ∀ i j, (M : ℤ) ∣ (W * V N - 1) i j := fun i j =>
      Dvd.dvd.trans ((Int.natCast_dvd_natCast.2 d).trans ⟨4 * (2 * (8 * N) : ℕ), by ring⟩) (w2 i j)
    rw [dvd_sub_entries_iff_mapMatrix_zmod_eq, map_mul, map_one] at w
    have u : (Int.castRingHom (ZMod M)).mapMatrix U = z.X.r M γ := by
      rw [← z.X.rep_castHom_compatible d L0, ← a3]
      ext i j
      exact (map_intCast (ZMod.castHom d (ZMod M)) _).symm
    show (Int.castRingHom (ZMod M)).mapMatrix (V N * U * W) *
      (Int.castRingHom (ZMod M)).mapMatrix (V N) = (Int.castRingHom (ZMod M)).mapMatrix (V N) * _
    rw [map_mul, map_mul, mul_assoc, w, mul_one, u])
  refine ⟨P, fun l _ => ?_⟩
  have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have n0 : ∀ ν : ℕ, l ^ (ν + 1) ≠ 0 := fun ν => pow_ne_zero _ l0
  obtain ⟨ρ, hρ, k⟩ := exists_padic_intertwiner_of_levelwise (l := l) (fun ν => V (4 * l ^ (ν + 1))) fun ν =>
    ((hV _ (mul_ne_zero four_ne_zero (n0 ν))).coprime (by have := n0 ν; omega)).2.of_isCoprime_of_dvd_right
      ⟨128 * l ^ ν, by push_cast; ring⟩
  refine ⟨(PadicInt.Coe.ringHom (p := l)).mapMatrix ρ, hρ.map _, fun γ' => ?_⟩
  obtain ⟨-, ⟨γ, e, -⟩, -⟩ := hP γ' 1 one_ne_zero
  refine ⟨γ, e, ?_⟩
  rintro _ _ ⟨R, rfl, hR⟩ ⟨R', rfl, hR'⟩
  have := congrArg (PadicInt.Coe.ringHom (p := l)).mapMatrix (k R R' fun ν => ?_)
  · rw [map_mul, map_mul] at this
    exact this
  obtain ⟨U, ⟨γ₁, e₁, a⟩, u⟩ := hP γ' _ (n0 ν)
  obtain rfl : γ₁ = γ := AlgEquiv.ext fun x => τ.injective ((e₁ x).trans (e x).symm)
  have d : l ^ ν ∣ l ^ (ν + 1) := pow_dvd_pow _ (Nat.le_succ ν)
  rw [hR, hR', ← a _ (d.mul_left 4), ← P.X.rep_castHom_compatible d (n0 ν), ← u]
  congr 1
  ext i j
  exact map_intCast (ZMod.castHom d (ZMod (l ^ ν))) _

end MumfordTateTateForms
