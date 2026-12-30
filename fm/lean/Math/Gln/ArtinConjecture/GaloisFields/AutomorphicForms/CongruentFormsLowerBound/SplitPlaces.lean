import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ConjugatePlace
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low
open ArtinGaloisProofs.InducedHodgeTateWeightStep (trans_F gal_iff gal_sup mem_gal_sqrtField_iff₃ sq_sq cc_inv cc_pos cc_neg)

theorem sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem sq_ne_zero {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ 0 := by
  intro h
  have := sq_sq a
  rw [h, zero_pow two_ne_zero] at this
  exact ha ((algebraMap ℚ Qb).injective (by rw [← this, map_zero]))

theorem eq_zero_of_neg_eq {x : Qb} (h : -x = x) : x = 0 := by
  have h2 : (2 : Qb) * x = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem E_le_k (d2 : I2 d1) : d2.E ≤ d2.k := by
  unfold I2.k; exact le_sup_left.trans le_sup_left

theorem q1_ne (d2 : I2 d1) : (-(d2.q1 : ℚ)) ≠ 0 := by
  have := d2.prime.1.pos
  have : (0 : ℚ) < d2.q1 := by exact_mod_cast this
  linarith

theorem no_dec (d3 : I3 p d1 d2) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt Q)
    (hneg : g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -ArtinGalois.Data.sq (-(d2.q1 : ℚ))) : False := by
  have hmem : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) := by
    apply le_sup_left (a := d2.E); unfold I2.E; exact sq_mem _
  have h := d3.split Q hQ hpQ g hg 1 _ hmem
  simp only [AlgEquiv.one_apply] at h
  rw [hneg] at h
  exact sq_ne_zero (q1_ne d2) (eq_zero_of_neg_eq h)

theorem dec_of_same {F : Fld} [FiniteDimensional ℚ F] {Q : Ideal Zb} [Q.IsPrime] {c : AbsGaloisRat}
    (hs : LieOverSamePlace F (c • Q) Q) : ∃ h ∈ Gal F, h * c ∈ DecompositionGroupAt Q := by
  obtain ⟨h, hh, e⟩ := trans_F F (c • Q) Q hs
  refine ⟨h, hh, ?_⟩
  show (h * c) • Q = Q
  rw [mul_smul]; exact e.symm

theorem no_same_conj (d3 : I3 p d1 d2) {F : Fld} [FiniteDimensional ℚ F] (hEF : d2.E ≤ F) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hs : LieOverSamePlace F (c • Q) Q) : False := by
  haveI := hQ.isPrime
  obtain ⟨h, hh, hd⟩ := dec_of_same hs
  apply no_dec d3 hQ hpQ hd
  have hfix : h (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
    apply gal_iff.1 hh; apply hEF; unfold I2.E; exact sq_mem _
  have hneg : -(d2.q1 : ℚ) < 0 := by
    have : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
    linarith
  rw [AlgEquiv.mul_apply, cc_neg hc hneg, map_neg, hfix]

section places
variable {K : Fld} [NumberField K]

theorem cc_coe [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (x : K) :
    ((IsCMField.complexConj K x : K) : Qb) = c (x : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  let ψ : K →+* ℂ := φ.comp (algebraMap K Qb)
  have h1 := IsCMField.complexEmbedding_complexConj (K := K) ψ x
  apply φ.injective
  rw [hφ]
  exact h1

theorem conj_under [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') {Q : Ideal Zb}
    (hQ : Q.under (𝓞 K) = w.asIdeal) : (c • Q).under (𝓞 K) = w'.asIdeal := by
  ext y
  rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, cc_inv hc]
  let x := IsCMField.ringOfIntegersComplexConj K y
  have hx : c • algebraMap (𝓞 K) Zb y = algebraMap (𝓞 K) Zb x := by
    apply RingOfIntegers.ext
    show c ((y : K) : Qb) = ((IsCMField.complexConj K (y : K) : K) : Qb)
    rw [cc_coe hc]
  rw [hx, ← Ideal.mem_comap, ← Ideal.under_def, hQ]
  apply h x y
  show (y : K) = IsCMField.complexConj K (IsCMField.complexConj K (y : K))
  rw [IsCMField.complexConj_apply_apply]

theorem samePl_mono {E F : Fld} (h : E ≤ F) {P P' : Ideal Zb} (hs : LieOverSamePlace F P P') : LieOverSamePlace E P P' := by
  unfold LieOverSamePlace at hs ⊢
  ext x
  have hint : IsIntegral ℤ (⟨(x : Qb), h (x : E).2⟩ : F) := by
    have := (x.2 : IsIntegral ℤ (x : E)).map (IntermediateField.inclusion h)
    exact this
  let y : 𝓞 F := ⟨⟨(x : Qb), h (x : E).2⟩, hint⟩
  have hxy : algebraMap (𝓞 E) Zb x = algebraMap (𝓞 F) Zb y := RingOfIntegers.ext rfl
  have := congrArg (fun I : Ideal (𝓞 F) => y ∈ I) hs
  simp only [Ideal.under_def, Ideal.mem_comap, eq_iff_iff] at this
  rw [Ideal.under_def, Ideal.mem_comap, Ideal.under_def, Ideal.mem_comap, hxy]
  exact this

theorem algebraMap_injective' : Function.Injective (algebraMap (𝓞 K) Zb) := by
  intro x y hxy
  apply RingOfIntegers.ext
  apply Subtype.ext
  have := congrArg (fun z : Zb => (z : Qb)) hxy
  exact this

theorem exists_max_over (w : RamanujanSelberg.Pl K) : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 K) = w.asIdeal := by
  haveI : Algebra.IsIntegral (𝓞 K) Zb := ⟨fun x => (NumberField.RingOfIntegers.isIntegral (K := Qb) x).tower_top⟩
  haveI := w.isMaximal
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := algebraMap_injective' (by rw [hx, map_zero])
    rw [this]; exact w.asIdeal.zero_mem)
  exact ⟨Q, hQ, hQm⟩

theorem exists_place_under_of_prime_mem (l : ℕ) (hl : l.Prime) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hlQ : (l : Zb) ∈ Q) :
    ∃ w : RamanujanSelberg.Pl K, w.asIdeal = Q.under (𝓞 K) := by
  haveI := hQ.isPrime
  refine ⟨⟨Q.under (𝓞 K), inferInstance, ?_⟩, rfl⟩
  intro hb
  have hmem : (l : 𝓞 K) ∈ Q.under (𝓞 K) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hlQ
  rw [hb, Ideal.mem_bot] at hmem
  exact hl.ne_zero (by exact_mod_cast hmem)

end places

section split
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem not_self_conj (d3 : I3 p d1 d2) [IsCMField d2.k] {w w' : RamanujanSelberg.Pl d2.k} (h : UnitaryTraceFormula.IsConjugatePlace w w') {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) (hQw : Q.under (𝓞 d2.k) = w.asIdeal) : w' ≠ w := by
  rintro rfl
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  exact no_same_conj d3 (E_le_k d2) hQ hpQ hc ((conj_under hc h hQw).trans hQw.symm)

theorem ne_conj (d3 : I3 p d1 d2) [IsCMField d2.k] {w₀ w₁ w₁' : RamanujanSelberg.Pl d2.k} (hw₀ : w₀.asIdeal = d3.v0.under (𝓞 d2.k))
    (hw₁ : w₁.asIdeal = d3.v1.under (𝓞 d2.k)) (h : UnitaryTraceFormula.IsConjugatePlace w₁ w₁') : w₀ ≠ w₁' := by
  rintro rfl
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  have h1 : LieOverSamePlace d2.k (c • d3.v1) d3.v0 := (conj_under hc h hw₁.symm).trans hw₀
  have h2 : LieOverSamePlace d2.E (c • d3.v1) d3.v1 :=
    ((samePl_mono (E_le_k d2) h1).trans d3.e0).trans d3.e1.symm
  exact no_same_conj d3 le_rfl d3.o1.1 d3.o1.2 hc h2

end split

section SplitPrimeSet
variable {d1 : I1} {d2 : I2 d1}

theorem mem_k_q2 (d2 : I2 d1) : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∈ d2.k := by
  unfold I2.k; exact ((le_sup_right : sqrtF (-(d2.q2 : ℚ)) ≤ d2.E ⊔ _).trans le_sup_left) (sq_mem _)

theorem mem_k_l (d2 : I2 d1) : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ d2.k := by
  unfold I2.k; exact (le_sup_right : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ _) (sq_mem _)

theorem mem_k_q1 (d2 : I2 d1) : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k := E_le_k d2 (by unfold I2.E; exact sq_mem _)

theorem mem_gal_realSubfield_of_mem_gal (d2 : I2 d1) {h : AbsGaloisRat} (hh : h ∈ Gal d2.k) : h ∈ Gal d2.kp := by
  have hq1 := gal_iff.1 hh _ (mem_k_q1 d2)
  have hq2 := gal_iff.1 hh _ (mem_k_q2 d2)
  have hl := gal_iff.1 hh _ (mem_k_l d2)
  unfold I2.kp; rw [gal_sup]; refine ⟨mem_gal_sqrtField_iff₃.2 ?_, mem_gal_sqrtField_iff₃.2 hl⟩
  have e : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ^ 2 = (ArtinGalois.Data.sq (-(d2.q1 : ℚ)) * ArtinGalois.Data.sq (-(d2.q2 : ℚ))) ^ 2 := by
    rw [mul_pow, sq_sq, sq_sq, sq_sq, ← map_mul]; congr 1; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> rw [e] <;> simp [map_mul, map_neg, hq1, hq2]

theorem complexConj_mem_gal_realSubfield (d2 : I2 d1) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal d2.kp := by
  have h1 : (0 : ℚ) < (d2.q1 : ℚ) * d2.q2 := by
    have := d2.prime.1.pos; have := d2.prime.2.1.pos; positivity
  have h2 : (0 : ℚ) < (d2.l1 : ℚ) * d2.l2 := by
    have := d2.prime.2.2.1.pos; have := d2.prime.2.2.2.pos; positivity
  unfold I2.kp; rw [gal_sup]; exact ⟨mem_gal_sqrtField_iff₃.2 (cc_pos hc h1), mem_gal_sqrtField_iff₃.2 (cc_pos hc h2)⟩

theorem conjugatePlace_ne_of_split [IsCMField d2.k] {w w' : RamanujanSelberg.Pl d2.k} (h : UnitaryTraceFormula.IsConjugatePlace w w')
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → w.asIdeal = P.under (𝓞 d2.k) → DecompositionGroupAt P ⊓ Gal d2.kp ≤ Gal d2.k') : w' ≠ w := by
  intro hw; rw [hw] at h
  obtain ⟨Q, hQ, hQw⟩ := exists_max_over w
  have := hQ.isPrime
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  obtain ⟨h', hh', hd⟩ := dec_of_same (F := d2.k) ((conj_under hc h hQw).trans hQw.symm)
  have hkp : h' * c ∈ Gal d2.kp := mul_mem (mem_gal_realSubfield_of_mem_gal d2 hh') (complexConj_mem_gal_realSubfield d2 hc)
  have hk' := hsp Q hQ hQw.symm ⟨hd, hkp⟩
  have hk : h' * c ∈ Gal d2.k := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le (show d2.k ≤ d2.k' by unfold I2.k'; exact le_sup_left) hk'
  have hfix := gal_iff.1 hk _ (mem_k_q1 d2)
  have hneg : -(d2.q1 : ℚ) < 0 := by
    have : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
    linarith
  rw [AlgEquiv.mul_apply, cc_neg hc hneg, map_neg, gal_iff.1 hh' _ (mem_k_q1 d2)] at hfix
  exact sq_ne_zero (q1_ne d2) (eq_zero_of_neg_eq hfix)

end SplitPrimeSet

end ArtinGaloisProofs.B3low
