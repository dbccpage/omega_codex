import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.WeightPointPullback
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem mem_Oof {B : Base} {c : Coef B} {x : DworkFamily.St.Ql B.p} : x ∈ Oof B c.Ep ↔ x ∈ c.Ep ∧ ‖x‖ ≤ 1 := by
  refine and_congr Iff.rfl ?_
  exact (Valuation.mem_valuationSubring_iff _ _).trans NNReal.coe_le_coe.symm

theorem isUnit_natCast_of_not_dvd₃ {B : Base} {c : Coef B} {q : ℕ} (hq : ¬ B.p ∣ q) : IsUnit ((q : ℕ) : c.O) := by
  have hn : ‖((q : ℕ) : DworkFamily.St.Ql B.p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (DworkFamily.St.Ql B.p)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hq)
  have h0 : ((q : ℕ) : DworkFamily.St.Ql B.p) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hmem : ((q : ℕ) : DworkFamily.St.Ql B.p)⁻¹ ∈ Oof B c.Ep := mem_Oof.2
    ⟨inv_mem (natCast_mem c.Ep q), by rw [norm_inv, hn, inv_one]⟩
  have h : ((q : ℕ) : c.O) * ⟨_, hmem⟩ = 1 := by
    apply Subtype.ext
    show ((q : ℕ) : DworkFamily.St.Ql B.p) * ((q : ℕ) : DworkFamily.St.Ql B.p)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  exact (Units.mkOfMulEqOne _ _ h).isUnit

theorem q_unit {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (w : PlaceOutsideLevel D n) :
    IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
  have hO : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : c.O) := isUnit_natCast_of_not_dvd₃ (ArtinGaloisProofs.F8E_7a.not_dvd w.1 w.2)
  simpa using (hO.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))

theorem map_heckePolynomial_eq_eulerFactor {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p} (hf : EvF n χ φ f) (w : PlaceOutsideLevel D n) {a : Multiset ℂ} (ha : HasSatakeParameters₂ w.1 φ a) :
    (LevelHeckePolynomial D c n w).map f = hp B a := by
  have hca : a.card = D.N := by obtain ⟨ψ, -, -, hψ⟩ := ha; exact hψ.1
  have hs0 : B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ≠ 0 := by
    rw [_root_.map_ne_zero, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  set s := B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) with hsd
  have hs2 : ((Ideal.absNorm w.1.asIdeal : ℕ) : DworkFamily.St.Ql B.p) = s ^ 2 := by
    rw [hsd, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w.1 from Nat.cast_nonneg _)]
    simp [RamanujanSelberg.q]
  have hq := q_unit (c := c) w
  ext k
  rw [ArtinGaloisProofs.F8E_7a.hp_eq, ArtinGaloisProofs.F8E_7a.coeff_eulerPolynomial_eq_esymm, ← RingEquiv.coe_toRingHom, ArtinGaloisProofs.F8E_7a.esymm_map,
    RingEquiv.coe_toRingHom, coeff_map, LevelHeckePolynomial, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  rcases Nat.lt_or_ge k (D.N + 1) with hk | hk
  · rw [if_pos hk, map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc]
    congr 1
    have hz : f (ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ)))
        = (s ^ 2) ^ (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ)) := by
      obtain ⟨u, hu⟩ := hq
      rw [ringZPow, ← hs2, ← map_natCast f, ← hu]
      split_ifs with he
      · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg he]
      · rw [Ring.inverse_unit, map_pow, map_units_inv, inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
          Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hz]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [T, Multiset.esymm]
    · rw [hf.2 w k a hk0 (by omega) ha, map_mul, map_pow, ← hsd, ← mul_assoc, show D.N = 2 * B.b + 1 from B.hp,
        ArtinGaloisProofs.F8E_7a.coef_id hs0 (Nat.le_of_lt_succ (B.hp ▸ hk : k < 2 * B.b + 1 + 1)), one_mul]
  · rw [if_neg (by omega), map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
    simp

theorem map_algebraMap_TT_eq_algebraMap_sm [CanP] (hS : WeightRingProperties) {B : Base} {D D' : Datum B} {c : Coef B} (L : DatumLiesOver D D') {𝔊 : Loci D c}
    {𝔊' : Loci D' c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (𝓕' : FamilyThroughAnchor 𝔊' φ0')
    (τT : bT D' c →+* bT D c)
    (hlim : ∀ s' x', IsLimS D' c s' x' → ∃ s, τT (levelwiseAlgebraMap D' c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x'))
    (f : 𝓕'.TT →+* 𝓕.TT) (hf : ∀ t, f (𝓕'.πT t) = 𝓕.πT (τT t)) (a : WeightDiamondIwasawaAlgebra D' c) :
    f (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT a) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (L.sm c a) := by
  obtain ⟨l, hsurj, hl⟩ := (hS B D' c).2.1
  obtain ⟨s', rfl⟩ := hsurj a
  have h1 : IsLimS D' c s' (l s') := (hl s' _).2 rfl
  obtain ⟨s, hs, hs2⟩ := hlim _ _ h1
  have e1 : algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT (l s') = 𝓕'.πT (levelwiseAlgebraMap D' c s') := by
    show algebraMap 𝓕'.A 𝓕'.TT (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A (l s')) = algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π (levelwiseAlgebraMap D' c s'))
    rw [𝓕'.compat s' _ h1]
  have e2 : algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (L.sm c (l s')) = 𝓕.πT (levelwiseAlgebraMap D c s) := by
    show algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (L.sm c (l s'))) = algebraMap 𝓕.A 𝓕.TT (𝓕.π (levelwiseAlgebraMap D c s))
    rw [𝓕.compat s _ hs2]
  rw [e1, hf, hs, e2]

end ArtinGaloisProofs.F9_one
