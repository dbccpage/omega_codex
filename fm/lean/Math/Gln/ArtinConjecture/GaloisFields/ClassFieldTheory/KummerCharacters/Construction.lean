import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.IntegerMultiples
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem build {F : Fld} (hF : FiniteDimensional ℚ F) {l : ℕ} (hl : l.Prime) {ζ : Qb} (hζ : IsPrimitiveRoot ζ l)
    (hμ : ∀ z : Qb, z ^ l = 1 → z ∈ F) (Z : Finset ArtinGalois.Data.PlaceOfAlgebraicClosure)
    (hmax : ∀ v ∈ Z, ∀ P, v = .inl P → P.IsMaximal)
    (hdist : ∀ v ∈ Z, ∀ v' ∈ Z, ArtinGalois.Data.IsSamePlace F v v' → v = v') (b : ArtinGalois.Data.PlaceOfAlgebraicClosure → Qb)
    (hb0 : ∀ v ∈ Z, b v ≠ 0) (hbi : ∀ v ∈ Z, IsIntegral ℤ (b v))
    (hbf : ∀ v ∈ Z, ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g (b v) = b v) :
    ∃ a ∈ F, a ≠ 0 ∧ ∀ v ∈ Z, ∃ y : Qb, (∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g y = y) ∧ a = b v * y ^ l := by
  classical
  have nf : NumberField F := { to_finiteDimensional := hF }
  let PZ : Finset (Ideal Zb) := Z.preimage Sum.inl Sum.inl_injective.injOn
  have hPZ : ∀ P, P ∈ PZ ↔ (Sum.inl P : ArtinGalois.Data.PlaceOfAlgebraicClosure) ∈ Z := fun P => Finset.mem_preimage
  have PZmax : ∀ P ∈ PZ, P.IsMaximal := fun P hP => hmax _ ((hPZ P).1 hP) P rfl
  have hE : ∀ P ∈ PZ, ∃ f : Qb, f ∈ F ∧ f ≠ 0 ∧ IsIntegral ℤ f ∧ ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P →
      O.valuation f < 1 ∧ O.valuation f ≤ O.valuation (b (.inl P)) := by
    intro P hP
    have hv := (hPZ P).1 hP
    obtain ⟨e, eF, e0, ei, eP⟩ := exists_e (F := F) (PZmax P hP)
    obtain ⟨n, n0, w, wi, hnw⟩ := exists_n (hb0 _ hv) (hbi _ hv)
    have ni : IsIntegral ℤ (n : Qb) := (IsIntegral.of_finite ℤ n).algebraMap
    refine ⟨e * n, mul_mem eF (intCast_mem F n), mul_ne_zero e0 (by exact_mod_cast n0), ei.mul ni,
      fun O hO => ?_⟩
    have ve : O.valuation e < 1 := ((hO ⟨e, ei⟩).2).1 eP
    have vn : O.valuation (n : Qb) ≤ 1 := v_int hO ni
    rw [map_mul]
    refine ⟨lt_of_le_of_lt (le_trans (mul_le_mul_right vn _) (le_of_eq (mul_one _))) ve, ?_⟩
    calc O.valuation e * O.valuation (n : Qb) ≤ 1 * O.valuation (n : Qb) := mul_le_mul_left ve.le _
      _ = O.valuation (b (.inl P)) * O.valuation w := by rw [one_mul, hnw, map_mul]
      _ ≤ O.valuation (b (.inl P)) * 1 := mul_le_mul_right (v_int hO wi) _
      _ = _ := mul_one _
  choose! f hfF hf0 hfi hfv using hE
  let m0 : Qb := ∏ P ∈ PZ, f P
  have m0F : m0 ∈ F := prod_mem fun P hP => hfF P hP
  have m00 : m0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => hf0 P hP
  have vm0 : ∀ P ∈ PZ, ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P → O.valuation m0 ≤ O.valuation (f P) := by
    intro P hP O hO
    have hle : O.valuation (∏ Q ∈ PZ.erase P, f Q) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' fun Q hQ => v_int hO (hfi Q (Finset.mem_of_mem_erase hQ))
    calc O.valuation m0 = O.valuation (f P) * O.valuation (∏ Q ∈ PZ.erase P, f Q) := by
          rw [← map_mul, Finset.mul_prod_erase PZ f hP]
      _ ≤ O.valuation (f P) * 1 := mul_le_mul_right hle _
      _ = _ := mul_one _
  let c : Qb := (l : Qb) ^ l * m0
  have cF : c ∈ F := mul_mem (pow_mem (natCast_mem F l) l) m0F
  have c0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hl.ne_zero)) m00
  have vc : ∀ P ∈ PZ, ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P →
      O.valuation c ≤ O.valuation (b (.inl P)) * O.valuation (l : Qb) ^ l := by
    intro P hP O hO
    rw [map_mul, map_pow, mul_comm (O.valuation (b _))]
    exact mul_le_mul_right (le_trans (vm0 P hP O hO) (hfv P hP O hO).2) _
  obtain ⟨a', a'F, ha'⟩ := ModularityOverCMFields.CurveFamilyApproximation.approx F hF PZ (fun P => b (.inl P) / c)
    (fun P hP => ⟨PZmax P hP, fun g hg => by
      rw [map_div₀, hbf _ ((hPZ P).1 hP) g hg, fixF hg.2 cF]⟩)
    (fun P hP P' hP' hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      have := hdist _ ((hPZ P).1 hP) _ ((hPZ _).1 hP')
        (show ArtinGalois.Data.LieOverSamePlace F P (g • P) from (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul hg).symm)
      exact Sum.inl.inj this)
  let RZ : Finset (Qb →+* ℂ) :=
    (Z.preimage Sum.inr Sum.inr_injective.injOn).filter (fun φ => ArtinGalois.Data.ccOf φ ∈ Gal F)
  have hRZ : ∀ φ, φ ∈ RZ ↔ (Sum.inr φ : ArtinGalois.Data.PlaceOfAlgebraicClosure) ∈ Z ∧ ArtinGalois.Data.ccOf φ ∈ Gal F := fun φ => by
    simp [RZ]
  let s : (Qb →+* ℂ) → ℚ := fun φ => if 0 < (φ (b (.inr φ))).re then 1 else -1
  have realF : ∀ φ : Qb →+* ℂ, ArtinGalois.Data.ccOf φ ∈ Gal F → ∀ x ∈ F, (φ x).im = 0 := fun φ hc x hx => by
    have h := cc_spec φ x
    rw [fixF hc hx] at h
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  obtain ⟨y, yF, yi, hy⟩ := sign_approx hF RZ
    (fun φ hφ φ' hφ' h => Sum.inr.inj (hdist _ ((hRZ φ).1 hφ).1 _ ((hRZ φ').1 hφ').1 h))
    (fun φ hφ x hx => realF φ ((hRZ φ).1 hφ).2 x hx) s
    (fun φ _ => by by_cases h : 0 < (φ (b (.inr φ))).re <;> simp [s, h])
    (mul_mem cF a'F) (mul_mem cF m0F) (mul_ne_zero c0 m00)
  let a : Qb := c * a' + c * m0 * y
  have aF : a ∈ F := add_mem (mul_mem cF a'F) (mul_mem (mul_mem cF m0F) yF)
  have kfin : ∀ P ∈ PZ, ∀ O : ValuationSubring Qb, EllipticTateModule.IsValuationRingOf O P →
      O.valuation (a - b (.inl P)) < O.valuation (b (.inl P)) * O.valuation (l : Qb) ^ l := by
    intro P hP O hO
    have h1 : O.valuation (c * a' - b (.inl P)) < O.valuation c := by
      have e : c * a' - b (.inl P) = c * (a' - b (.inl P) / c) := by field_simp
      rw [e, map_mul]; exact lt_c c0 (ha' P hP O hO)
    have h2 : O.valuation (c * m0 * y) < O.valuation c := by
      rw [map_mul, map_mul, mul_assoc]
      apply lt_c c0
      exact lt_of_le_of_lt (le_trans (mul_le_mul_right (v_int hO yi) _) (le_of_eq (mul_one _)))
        (lt_of_le_of_lt (vm0 P hP O hO) (hfv P hP O hO).1)
    have e : a - b (.inl P) = (c * a' - b (.inl P)) + c * m0 * y := by simp only [a]; ring
    rw [e]; exact lt_of_lt_of_le (O.valuation.map_add_lt h1 h2) (vc P hP O hO)
  have kinf : ∀ φ ∈ RZ, 0 < (s φ : ℝ) * (φ a).re := fun φ hφ => hy φ hφ
  by_cases a0 : a = 0
  · refine ⟨1, one_mem F, one_ne_zero, fun v hv => ?_⟩
    rcases v with P | φ
    · exfalso
      have hP : P ∈ PZ := (hPZ P).2 hv
      obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO (PZmax P hP)
      have h := kfin P hP O hO
      rw [a0, zero_sub, Valuation.map_neg] at h
      have := lt_of_lt_of_le h (mul_le_of_le_one_right' (pow_le_one' (valuation_natCast_le_one₁₁ hO l) l))
      exact lt_irrefl _ this
    · obtain ⟨y', -, hy', e⟩ := inf_local hl hμ φ (one_mem F) one_ne_zero (hb0 _ hv) (hbf _ hv)
        (fun _ hc => by
          exfalso
          have := kinf φ ((hRZ φ).2 ⟨hv, hc⟩)
          rw [a0, map_zero, Complex.zero_re, mul_zero] at this
          exact lt_irrefl _ this)
      exact ⟨y', hy', e⟩
  · refine ⟨a, aF, a0, fun v hv => ?_⟩
    rcases v with P | φ
    · have hP : P ∈ PZ := (hPZ P).2 hv
      obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO (PZmax P hP)
      obtain ⟨y', -, hy', e⟩ := fin_local (PZmax P hP) hO hl.pos hζ aF (hb0 _ hv) (hbf _ hv) (kfin P hP O hO)
      exact ⟨y', hy', e⟩
    · obtain ⟨y', -, hy', e⟩ := inf_local hl hμ φ aF a0 (hb0 _ hv) (hbf _ hv) (fun _ hc => by
        have k := kinf φ ((hRZ φ).2 ⟨hv, hc⟩)
        have cb : ArtinGalois.Data.ccOf φ (b (.inr φ)) = b (.inr φ) :=
          hbf _ hv _ (Subgroup.mem_inf.2 ⟨Subgroup.mem_zpowers _, hc⟩)
        have bim : (φ (b (.inr φ))).im = 0 := by
          have h := cc_spec φ (b (.inr φ))
          rw [cb] at h
          have := congrArg Complex.im h
          rw [Complex.star_def, Complex.conj_im] at this
          linarith
        have bne : (φ (b (.inr φ))).re ≠ 0 := fun h =>
          hb0 _ hv (φ.injective (by rw [map_zero]; exact Complex.ext h bim))
        have hq : (φ (a / b (.inr φ))).re * (φ (b (.inr φ))).re = (φ a).re := by
          have e1 : φ (a / b (.inr φ)) * φ (b (.inr φ)) = φ a := by
            rw [← map_mul, div_mul_cancel₀ _ (hb0 _ hv)]
          have := congrArg Complex.re e1
          rw [Complex.mul_re, bim, mul_zero, sub_zero] at this
          exact this
        by_cases hb : 0 < (φ (b (.inr φ))).re
        · have hs1 : (s φ : ℝ) = 1 := by simp [s, hb]
          rw [hs1, one_mul, ← hq] at k
          by_contra hn
          push Not at hn
          nlinarith
        · have hs1 : (s φ : ℝ) = -1 := by simp [s, hb]
          have hb' : (φ (b (.inr φ))).re < 0 := lt_of_le_of_ne (not_lt.1 hb) bne
          rw [hs1, ← hq] at k
          by_contra hn
          push Not at hn
          nlinarith)
      exact ⟨y', hy', e⟩

theorem main : ArtinGalois.BNodes9.KummerCore := by
  intro F hF l hl hμ Z χ hmax hdist hloc
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hl.ne_zero⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos l Qb hl.pos))
  have hζ : IsPrimitiveRoot ζ l := Polynomial.isRoot_cyclotomic_iff.1 hζr
  have ζF : ζ ∈ F := hμ ζ hζ.pow_eq_one
  have hXe : ∀ v ∈ Z, ∃ X : Qb, X ≠ 0 ∧ IsIntegral ℤ X ∧
      ∀ g ∈ ArtinGalois.Data.DecompositionGroupAt₂ F v, g X = ζ ^ (χ v g).val * X :=
    fun v hv => exists_integral_kummer_eigenvector hl hζ ζF v (χ v) (hloc v hv)
  choose! X hX0 hXi hX using hXe
  obtain ⟨a, aF, a0, hy⟩ := build hF hl hζ hμ Z hmax hdist (fun v => X v ^ l)
    (fun v hv => pow_ne_zero _ (hX0 v hv)) (fun v hv => (hXi v hv).pow l) (fun v hv g hg => by
      have h1 : (ζ ^ (χ v g).val) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [map_pow, hX v hv g hg, mul_pow, h1, one_mul])
  exact glob hl hζ ζF Z χ X hX aF a0 hy

end ArtinGaloisProofs.KummerLocalPowers
