import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.PointBelow
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.GoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.JointCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.JointCharacterSeparation
open ArtinGalois.Fam ArtinGaloisProofs.f7_72
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H}

theorem char_of_pt (hH : C.FamilyComplexHypotheses) {χ : Arith D} (hor : χ.IsOrigin) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf0 : EvS χ 0 f0)
    {y : bT D c →+* Ql B.p} (hy : LiesOverCharacter χ y) (ho : C.OccursInDegree D.β y) :
    ∃ g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p, jointGenEigenspace (fun t => Phi C f0 D.β t) g ≠ ⊥ ∧
      ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), g (T D c 0 w j) = eigensystemAtPoint y w.1 j := by
  have hμ : IsOfFinOrder χ.μ := hor.1 ▸ IsOfFinOrder.one
  obtain ⟨ι, hem, -, -⟩ := hH.lvl0 χ f0 y hμ hor.2 hf0 hy D.β
  obtain ⟨x, hx, hB⟩ := ho
  have hne : classMapComp C f0 D.β ι x ≠ 0 := fun e => hB (((pres_classMapComp hem (bdd hH)).ker x hx.1).1 e)
  have hlt : ⊥ < SystemGeneralisedEigenspace C f0 D.β y :=
    bot_lt_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨_, sys_pow (bdd hH) hem hx, hne⟩)
  have hbot : Stab (fun t => Phi C f0 D.β t) ⊥ := fun t v hv => by simp [(Submodule.mem_bot _).1 hv]
  obtain ⟨v, hvP, hv0, e, he⟩ := joint (fun t => Phi C f0 D.β t) (fun s t => Phi_comm C f0 D.β s t) hlt hbot stab_Phi_Pw
  obtain ⟨g, hg⟩ := exists_char (Phi C f0 D.β) hbot hv0 he
  refine ⟨g, (Submodule.ne_bot_iff _).2 ⟨v, mem_jointGenEigenspace.2 fun t => ⟨1, ?_⟩, fun h => hv0 ((Submodule.mem_bot _).2 h)⟩,
    fun w j => ?_⟩
  · rw [pow_one, hg]
    simpa [LinearMap.sub_apply] using (Submodule.mem_bot _).1 (he t)
  · rw [hg]
    obtain ⟨k, hk⟩ := mem_Pw_iff_genEigenvector.1 hvP w j
    exact eig_eq (fun u hu => hbot _ u hu) hv0 (he _) hk

theorem nat_unit (hO : CoefficientRingProperties) {q : ℕ} (hq : ¬ B.p ∣ q) : IsUnit (q : c.O) := by
  obtain ⟨_, _, -, -, hiff, -⟩ := (hO B c).1
  refine (hiff _).2 ?_
  push_cast
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((B.fp.out.coprime_iff_not_dvd).2 hq)

theorem q_not_dvd (w : RamanujanSelberg.Pl D.K) (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) : ¬ B.p ∣ Ideal.absNorm w.asIdeal := by
  intro h
  have := w.isMaximal
  have hfin : Finite (𝓞 D.K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ : Fintype (𝓞 D.K ⧸ w.asIdeal) := Fintype.ofFinite _
  let _ : Field (𝓞 D.K ⧸ w.asIdeal) := Ideal.Quotient.field _
  obtain ⟨r, hr⟩ := CharP.exists (𝓞 D.K ⧸ w.asIdeal)
  obtain ⟨n, h1, h2⟩ := FiniteField.card (𝓞 D.K ⧸ w.asIdeal) r
  have h3 : Ideal.absNorm w.asIdeal = r ^ (n : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_eq_fintype_card).trans h2
  rw [h3] at h
  have h4 : B.p = r := (Nat.prime_dvd_prime_iff_eq B.fp.out h1).1 (B.fp.out.dvd_of_dvd_pow h)
  exact hw ((Ideal.Quotient.eq_zero_iff_mem).1 (by rw [map_natCast, h4]; exact CharP.cast_eq_zero _ r))

theorem coeff_heckePolynomial_level (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : (LevelHeckePolynomial D c n w).coeff i = if i ≤ D.N then
    (-1) ^ i * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * T D c n w i
    else 0 := by
  simp [LevelHeckePolynomial, coeff_monomial]

theorem sum_monomial_coeff {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (j : ℕ) (hj : j ∈ s) :
    (∑ b ∈ s, monomial b (f b)).coeff j = f j := by
  simp [Polynomial.finsetSum_coeff, coeff_monomial, hj]

theorem coeff_heckePolynomial_eq_mul_heckeOperator (hO : CoefficientRingProperties) (w : PlaceOutsideLevel D 0) (hp : (B.p : 𝓞 D.K) ∉ w.1.asIdeal) {j : ℕ} (hj0 : 0 < j)
    (hjN : j ≤ D.N) : ∃ κ : Ql B.p, κ ≠ 0 ∧
      ∀ ψ : bT D c →+* Ql B.p, ψ ((LimitHeckePolynomial₂ D c fun _ => w.1).coeff j) = κ * ψ (heckeOperatorFamily w.1 j) := by
  set q : ℕ := Ideal.absNorm w.1.asIdeal with hq
  set e : ℤ := ((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * B.b : ℕ) : ℤ) with he
  have hq0 : q ≠ 0 := fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hu : ∀ n, IsUnit ((q : ℕ) : AbstractLevelHeckeAlgebra D c n) := fun n => by
    simpa using (nat_unit (c := c) hO (q_not_dvd w.1 hp)).map
      ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c))))
  let K : bT D c := fun n => (-1) ^ j * ringZPow ((q : ℕ) : AbstractLevelHeckeAlgebra D c n) e
  have hc : (LimitHeckePolynomial₂ D c fun _ => w.1).coeff j = (show bT D c from fun n =>
      if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1 then (LevelHeckePolynomial D c n ⟨w.1, h⟩).coeff j else if j = 0 then 1 else 0) := by
    exact sum_monomial_coeff _ _ j (Finset.mem_range.2 (Nat.lt_succ_of_le hjN))
  have hK : (LimitHeckePolynomial₂ D c fun _ => w.1).coeff j = K * heckeOperatorFamily w.1 j := by
    rw [hc]
    funext n
    change _ = K n * (heckeOperatorFamily (c := c) w.1 j) n
    by_cases h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1
    · simp only [dif_pos h, heckeOperatorFamily, coeff_heckePolynomial_level, if_pos hjN, K]
      rfl
    · simp only [dif_neg h, heckeOperatorFamily, if_neg hj0.ne', mul_zero]
  have ev : ∀ (n : ℕ) (t : bT D c), prT D c n t = t n := fun _ _ => rfl
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, K * (q : bT D c) ^ a = (-1) ^ j * (q : bT D c) ^ b := by
    by_cases h0 : 0 ≤ e
    · refine ⟨0, e.toNat, funext fun n => ?_⟩
      change prT D c n (K * (q : bT D c) ^ 0) = prT D c n ((-1) ^ j * (q : bT D c) ^ e.toNat)
      simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
      change K n * _ = _
      simp [K, ringZPow, h0]
    · refine ⟨(-e).toNat, 0, funext fun n => ?_⟩
      change prT D c n (K * (q : bT D c) ^ (-e).toNat) = prT D c n ((-1) ^ j * (q : bT D c) ^ 0)
      simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
      change K n * _ = _
      simp only [K, ringZPow, if_neg h0, pow_zero, mul_one]
      rw [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ (hu n), one_pow, mul_one]
  have hqQ : (q : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 hq0
  refine ⟨(-1) ^ j * (q : Ql B.p) ^ b / (q : Ql B.p) ^ a, by simp [hqQ], fun ψ => ?_⟩
  rw [hK, map_mul]
  congr 1
  have h2 := congrArg ψ hab
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one] at h2
  rw [eq_div_iff (pow_ne_zero _ hqQ), h2]

theorem eq_seed [CanP] (hUp : Up) (hH : C.FamilyComplexHypotheses) {χ : Arith D} (hor : χ.IsOrigin)
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {y y0 : bT D c →+* Ql B.p} (h0 : IsOldFormLimitPoint χ y0 φ0)
    (hy : LiesOverCharacter χ y) (ho : C.OccursInDegree D.β y)
    (hs : ∀ᶠ w in cofinite, ∀ j, 0 < j → j ≤ D.N → eigensystemAtPoint y w j = eigensystemAtPoint y0 w j) : y = y0 := by
  have hμ : IsOfFinOrder χ.μ := hor.1 ▸ IsOfFinOrder.one
  obtain ⟨-, -, h3⟩ := hUp.f72 B D c H C hH χ y hor.2 hμ hy ho
  have hsys : IsEigensystemOfCuspForm φ0 (eigensystemAtPoint y) := by
    filter_upwards [ArtinGaloisProofs.f2_21xa.sysF_of_isOldFormLimitPoint h0, hs] with w ⟨a, ha, hv⟩ hw
    exact ⟨a, ha, fun j h1 h2 => (hw j h1 h2).trans (hv j h1 h2)⟩
  obtain ⟨⟨hf0, -⟩, f, hf, hlim⟩ := h0
  obtain ⟨-, hl, -⟩ := h3 φ0 hf0.1 (ArtinGaloisProofs.F8F_rec.sph_of_form hf0) hsys
  have hyl := hl f (hf.mono fun n h => h.2)
  exact RingHom.ext fun t => tendsto_nhds_unique (hyl t) (hlim t)

theorem ev_good (u : RamanujanSelberg.Pl D.F) : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite,
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w ∧ (B.p : 𝓞 D.K) ∉ w.asIdeal ∧ ¬ PlaceLiesAbove w u := by
  have hp0 : (Ideal.span {(B.p : 𝓞 D.K)}) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast B.fp.out.ne_zero
  have h1 : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, (B.p : 𝓞 D.K) ∉ w.asIdeal := by
    refine Filter.mem_of_superset (Ideal.finite_factors hp0).compl_mem_cofinite fun w hw hmem => hw ?_
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  filter_upwards [eventually_not_in_levelZero_badPlaces (D := D), h1, (ArtinGaloisProofs.NebentypusDeterminant.finite_places_over₂ (D := D) u).compl_mem_cofinite] with w ha hb hd
  exact ⟨ha, hb, hd⟩

end ArtinGaloisProofs.JointCharacterSeparation
