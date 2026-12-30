import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.UniformSizeExponent
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.LocalData
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceData₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_l5s ArtinGaloisProofs.DeepPlaceData

set_option maxHeartbeats 800000 in
theorem deep (hS : LocalCorrespondence.LocalDataNonempty) (hc : EllipticIsCompactInduction) (hd : CliffordInducingTypeDimensionBound) (hb : DeepMatrixCoefficientUniformSize) (hDc : DeepFormalDegreeBound) (m : ℕ) :
    ∃ O : ℝ, 0 < O ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
      (G : Glob F k) (Q : QS G) (_ : IsCompactMeasureNormalized Q.D) (_ : IsCompactMeasureNormalized Q.Dy),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (e : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (ω : Q.x.Kˣ →* ℂˣ),
    ArtinGalois.EllipticPrimeRank.Ell e σ₁ → σ₁.Generic → σ₂.Generic → σ₂.IsCentralCharacter ω → Q.Dist σ₁ σ₂ →
    ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧ ∃ t : Fin (m + 1) → Q.x.Kˣ,
      (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        c * (Q.x.q : ℝ) ^ e ≤ ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ ∧
        ‖((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K))‖ ≤ C * (Q.x.q : ℝ) ^ e) ∧
      (∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
        s = (z : Q.x.K) • (Matrix.diagonal (fun i => (t i : Q.x.K)) * g * Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K)))) ∧
      (∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        let g := Matrix.diagonal (fun i => (t i : Q.x.K)) * (1 + ((Q.D.ϖ : Q.x.K) ^ e) • X) *
          Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (g⁻¹ * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧ Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * g) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) ∧
      (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 →
        ‖Q.SplitTestFunctionOfWhittaker W₁ W₂ s‖ ≤ C * (Q.x.q : ℝ) ^ (O * e)) ∧
      ∃ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b ∧ c * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) ≤ b ∧
        b ≤ C * (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) := by
  obtain ⟨O, hO, hb⟩ := hb m
  refine ⟨O, hO, fun F k _ _ _ _ _ G Q n1 n2 => ?_⟩
  obtain ⟨cD, CD, cD0, CD0, hB⟩ := hDc F k G Q m n1 n2
  obtain ⟨cL, CL, cL0, CL0, hdim⟩ := hd Q.x (m + 1) (Nat.succ_pos m)
  obtain ⟨c, δ', h1, h0, D, Dy, Dm, DF, hF, hm, hDF, hψ, nD, ny, hu⟩ := exists_shift hS Q
  let G' : Glob F k := ⟨G.c, δ', h1, h0⟩
  let Q' : QS G' := ⟨Q.v, Q.w, Q.e, Q.hover, Q.deg1, D, Dy, hF, Dm, hm, DF, hDF⟩
  let cx : Q.x.Kˣ := Units.map (Q.e.f : Q.y.K →* Q.x.K) c
  let A : Q.x.G (m + 1) := AA cx
  have hA : A⁻¹ = AA (Units.map (Q.e.f : Q.y.K →* Q.x.K) c⁻¹) := by rw [map_inv]; exact conductorShiftDiagonal_inv cx
  obtain ⟨K, hK, hper⟩ := per_shift (m := m) Q (G' := G') D Dy hF Dm hm DF hDF c⁻¹
  rw [← hA] at hper
  have wh1 : ∀ (σ : LocalCorrespondence.Irr Q.x (m + 1)) W, W ∈ σ.Wh D.ψ → (fun g => W (A⁻¹ * g)) ∈ σ.Wh Q.D.ψ := by
    intro σ W hW
    rw [hA]
    refine leftTranslate_mem_whittakerModel_shift σ D.ψ Q.D.ψ _ (fun a => ?_) hW
    rw [hψ]
    show Q.D.ψ a = Q.D.ψ (Q.e.f c.val * (Q.e.f (c⁻¹ : Q.y.Kˣ).val * a))
    rw [← mul_assoc, ← map_mul Q.e.f, Units.mul_inv, map_one, one_mul]
  have wh2 : ∀ (σ : LocalCorrespondence.Irr Q.x (m + 1)) W, W ∈ σ.Wh D.ψ⁻¹ → (fun g => W (A⁻¹ * g)) ∈ σ.Wh Q.D.ψ⁻¹ := by
    intro σ W hW
    rw [hA]
    refine leftTranslate_mem_whittakerModel_shift σ D.ψ⁻¹ Q.D.ψ⁻¹ _ (fun a => ?_) hW
    rw [AddChar.inv_apply, AddChar.inv_apply, hψ]
    show Q.D.ψ (-a) = Q.D.ψ (Q.e.f c.val * -(Q.e.f (c⁻¹ : Q.y.Kˣ).val * a))
    rw [mul_neg, ← mul_assoc, ← map_mul Q.e.f, Units.mul_inv, map_one, one_mul]
  let nc := ‖(cx : Q.x.K)‖
  have nc0 : 0 < nc := norm_pos_iff.2 cx.ne_zero
  obtain ⟨Cb, Cb0, hb⟩ := hb F k G' Q' hu nD ny
  refine ⟨min nc (cD / CL), max (max nc (CD / cL)) (‖K‖ * Cb), lt_min nc0 (div_pos cD0 CL0),
    lt_max_of_lt_left (lt_max_of_lt_left nc0),
    fun e σ₁ σ₂ ω hell g₁ g₂ hω hdist => ?_⟩
  obtain ⟨he, ϖ, ψ₀, β, a₀, hϖ, hψ₀, hβ, ha₀, hiso⟩ := hell
  obtain ⟨L, hL, hI⟩ := hc Q.x (m + 1) e ϖ ψ₀ β σ₁ a₀ (Nat.succ_pos m) he hϖ hψ₀ hβ ha₀ hiso
  have hdist' : Q'.Dist σ₁ σ₂ := by
    intro W₁ hW₁ W₂ hW₂ h
    have := hdist _ (wh1 σ₁ W₁ hW₁) _ (wh2 σ₂ W₂ hW₂) h
    simp only [← mul_assoc] at this
    refine mul_left_cancel₀ hK ?_
    rw [← hper W₁ W₂, ← this, ← hper]
    simp only [mul_assoc]
    rfl
  obtain ⟨W₁', hW₁', W₂', hW₂', e1, e2, t, ht, hsupp, hinv, hsize⟩ :=
    hb e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ₀ hβ hL hI g₂ hdist'
  let W₁ : Q.x.G (m + 1) → ℂ := fun g => W₁' (A⁻¹ * (g * A))
  let W₂ : Q.x.G (m + 1) → ℂ := fun g => W₂' (A⁻¹ * (g * A))
  have m1 : W₁ ∈ σ₁.Wh Q.D.ψ := comp_mul_right_mem_whittakerModel σ₁ _ (wh1 σ₁ _ hW₁') A
  have m2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹ := comp_mul_right_mem_whittakerModel σ₂ _ (wh2 σ₂ _ hW₂') A
  have v1 : W₁ 1 = 1 := by simp only [W₁, one_mul, inv_mul_cancel, e1]
  have v2 : W₂ 1 = 1 := by simp only [W₂, one_mul, inv_mul_cancel, e2]
  have key : ∀ s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K,
      Q.SplitTestFunctionOfWhittaker W₁ W₂ s = K * Q'.SplitTestFunctionOfWhittaker W₁' W₂' ((A⁻¹).val * s * A.val) := by
    intro s
    by_cases hs : s.det = 0
    · have z : ∀ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) (W : Q.x.G (m + 1) → ℂ), S.det = 0 →
          (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W (a.val * S)) = fun _ => 0 := by
        intro S W hS
        funext a
        rw [LocalCorrespondence.ev, dif_neg]
        rw [det_mul, hS, mul_zero]
        simp
      have p0 : ∀ W : Q.x.G (m + 1) → ℂ, Q.per W (fun _ => (0 : ℂ)) = 0 := fun W => by
        rw [per_eq]; simp [LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.ev]
      have p1 : ∀ W : Q.x.G (m + 1) → ℂ, Q'.per W (fun _ => (0 : ℂ)) = 0 := fun W => by
        rw [per_eq]; simp [LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.ev]
      unfold QS.SplitTestFunctionOfWhittaker
      rw [z s W₂ hs, z _ W₂' (by rw [det_mul, det_mul, hs, mul_zero, zero_mul]), p0, p1, mul_zero]
    · let S : Q.x.G (m + 1) := Matrix.GeneralLinearGroup.mkOfDetNeZero s hs
      have ea : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W₂ (a.val * s)) = fun a => W₂ (a * S) :=
        funext fun a => LocalFunctionalEquation.ev_val W₂ (a * S)
      have eb : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W₂' (a.val * ((A⁻¹).val * s * A.val))) =
          fun a => W₂' (a * (A⁻¹ * S * A)) :=
        funext fun a => LocalFunctionalEquation.ev_val W₂' (a * (A⁻¹ * S * A))
      obtain ⟨ay, hay⟩ := extensionMap_surjective_of_deg_eq_one Q.e Q.deg1 A
      have := hdist _ (wh1 σ₁ _ hW₁') _
        (comp_mul_right_mem_whittakerModel σ₂ _ (wh2 σ₂ _ hW₂') (A⁻¹ * S * A)) ay
      have hup : Q.up ay = A := hay
      rw [hup] at this
      unfold QS.SplitTestFunctionOfWhittaker
      rw [ea]
      show _ = K * Q'.per W₁' _
      rw [eb, ← hper]
      simp only [W₁, W₂, mul_assoc, mul_inv_cancel_left] at this ⊢
      exact this
  let T : Fin (m + 1) → Q.x.Kˣ := fun i => tA cx i * t i
  have Aval : A.val = Matrix.diagonal fun i => (tA cx i : Q.x.K) := rfl
  have Ainv : A.val * (A⁻¹).val = 1 := A.mul_inv
  have Ainv' : (A⁻¹).val * A.val = 1 := A.inv_mul
  have Aival : (A⁻¹).val = Matrix.diagonal fun i => ((tA cx i : Q.x.K))⁻¹ := by
    rw [show A⁻¹ = AA cx⁻¹ from conductorShiftDiagonal_inv cx, AA, diagonalUnit_val]
    simp [tA]
  have hT : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K,
      Matrix.diagonal (fun i => (T i : Q.x.K)) * M * Matrix.diagonal (fun i => ((T i)⁻¹ : Q.x.K)) =
      A.val * (Matrix.diagonal (fun i => (t i : Q.x.K)) * M * Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))) *
        (A⁻¹).val := by
    intro M
    ext i j
    simp only [Aval, Aival, Matrix.mul_diagonal, Matrix.diagonal_mul, T, Units.val_mul]
    ring
  have supp : ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
      s = (z : Q.x.K) • (Matrix.diagonal (fun i => (T i : Q.x.K)) * g * Matrix.diagonal (fun i => ((T i)⁻¹ : Q.x.K))) := by
    intro s hs
    rw [key] at hs
    obtain ⟨z, g, hg, heq⟩ := hsupp _ (right_ne_zero_of_mul hs)
    refine ⟨z, g, hg, ?_⟩
    rw [hT]
    calc s = A.val * ((A⁻¹).val * s * A.val) * (A⁻¹).val := by
          simp only [← Matrix.mul_assoc, Ainv, Matrix.one_mul]
          rw [Matrix.mul_assoc, Ainv, Matrix.mul_one]
      _ = _ := by rw [heq, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨b, hb1, hb2, hb3⟩ := hB e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ₀ hβ hL hI g₂ hdist W₁ m1 W₂ m2 v1 v2 fun s hs => by
    obtain ⟨z, g, hg, rfl⟩ := supp s hs
    obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow z.ne_zero
    refine ⟨j, ?_⟩
    have hprod : ‖∏ i, (T i : Q.x.K)‖ * ‖∏ i, ((T i)⁻¹ : Q.x.K)‖ = 1 := by
      rw [← norm_mul, ← Finset.prod_mul_distrib]
      simp
    rw [det_smul, det_mul, det_mul, det_diagonal, det_diagonal, norm_mul, norm_mul, norm_mul, norm_pow, hg.2,
      mul_one, hprod, mul_one, Fintype.card_fin, hj, residueCard_place_eq_q, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]
    norm_cast
  refine ⟨W₁, m1, W₂, m2, v1, v2, T, fun i hi => ?_, supp, fun s X hX => ?_, ?_, b, hb1, ?_⟩
  · have hs : tA cx i = cx * tA cx ⟨i.val + 1, hi⟩ := tA_eq_mul_tA_succ cx rfl
    have e3 : ((T i : Q.x.K) / (T ⟨i.val + 1, hi⟩ : Q.x.K)) =
        (cx : Q.x.K) * ((t i : Q.x.K) / (t ⟨i.val + 1, hi⟩ : Q.x.K)) := by
      simp only [T, hs, Units.val_mul]
      have := (tA cx ⟨i.val + 1, hi⟩).ne_zero
      field_simp
    rw [e3, norm_mul, ht i hi]
    exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity),
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)⟩
  · let u : Q.x.K := ((Q.D.ϖ : Q.x.K) / (ϖ : Q.x.K)) ^ e
    have hu1 : ‖u‖ = 1 := by
      rw [norm_pow, norm_div, unif_norm Q.D.unif, unif_norm hϖ, div_self, one_pow]
      exact inv_ne_zero (lt_trans one_pos (one_lt_q Q.x)).ne'
    obtain ⟨i1, i2⟩ := hinv ((A⁻¹).val * s * A.val) (u • X) (fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hu1, one_mul]; exact hX i j)
    have eX : ((ϖ : Q.x.K) ^ e) • (u • X) = ((Q.D.ϖ : Q.x.K) ^ e) • X := by
      rw [smul_smul, ← mul_pow, mul_div_cancel₀ _ ϖ.ne_zero]
    rw [eX] at i1 i2
    intro g
    set g' := Matrix.diagonal (fun i => (t i : Q.x.K)) * (1 + ((Q.D.ϖ : Q.x.K) ^ e) • X) *
          Matrix.diagonal (fun i => ((t i)⁻¹ : Q.x.K))
    have hg : g = A.val * g' * (A⁻¹).val := hT _
    constructor
    · rw [key, key, ← i1]
      congr 2
      rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      rw [Matrix.inv_eq_right_inv Ainv', Matrix.inv_eq_right_inv Ainv]
      simp only [← Matrix.mul_assoc, Ainv', Matrix.one_mul]
    · rw [key, key, ← i2]
      congr 2
      rw [hg]
      simp only [Matrix.mul_assoc]
      rw [Ainv', Matrix.mul_one]
  · intro s h1 h2
    have edet : ((A⁻¹).val * s * A.val).det = s.det := by
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, Ainv', det_one, one_mul]
    have := hsize ((A⁻¹).val * s * A.val) (by rw [edet]; exact h1) (by rw [edet]; exact h2)
    rw [key, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left this (norm_nonneg _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨d1, d2⟩ := hdim e ϖ ψ₀ β L he hϖ hψ₀ hβ hL
    set d : ℝ := ((Module.finrank ℂ L.V : ℕ) : ℝ)
    set P : ℝ := (Q.x.q : ℝ) ^ ((e * (m + 1) * m : ℕ) / 2 : ℝ)
    have q0 : (0 : ℝ) < Q.x.q := lt_trans one_pos (one_lt_q Q.x)
    have P0 : 0 < P := Real.rpow_pos_of_pos q0 _
    have eP : (Q.x.q : ℝ) ^ (-((e * (m + 1) * m : ℕ) / 2 : ℝ)) = P⁻¹ := Real.rpow_neg q0.le _
    have eE : (Q.x.q : ℝ) ^ ((e * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) / 2) = P := by
      simp only [P]; congr 1; push_cast; ring
    rw [eE] at d1 d2
    have d0 : 0 < d := lt_of_lt_of_le (mul_pos cL0 P0) d1
    rw [eP]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_pos.2 P0).le) (le_trans ?_ hb2)
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left cD0.le d0 d2
    · refine le_trans hb3 (le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (inv_pos.2 P0).le))
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left CD0.le (mul_pos cL0 P0) d1

end ArtinGaloisProofs.DeepPlaceData₂

theorem ArtinGalois.EllipticWhittakerLocal.d9DeepAsm4_holds : ArtinGalois.EllipticWhittakerLocal.D9DeepAsm4 := by
  unfold ArtinGalois.EllipticWhittakerLocal.D9DeepAsm4 ArtinGalois.EllipticWhittakerLocal.DeepData3St
  intro hS hc hd hb hDc m
  obtain ⟨O, hO, h⟩ := ArtinGaloisProofs.DeepPlaceData₂.deep hS hc hd hb hDc m
  exact ⟨O, hO, fun F k _ _ _ _ _ G Q _ n1 n2 => h F k G Q n1 n2⟩
