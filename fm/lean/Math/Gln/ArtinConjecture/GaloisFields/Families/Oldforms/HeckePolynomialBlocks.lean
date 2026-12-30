import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.ResiduesOfMultiset
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.DiagonalUnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.CompletelySplitPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OldFormDetection
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open LocalCorrespondence (WD)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem isUnit_q {n : ℕ} (w : PlaceOutsideLevel D n) : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : c.O) := by
  set m := Ideal.absNorm w.1.asIdeal
  have h1 : ‖((m : ℕ) : Ql B.p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (ArtinGaloisProofs.F8E_7a.not_dvd w.1 w.2))
  have h2 : ((m : ℕ) : Ql B.p)⁻¹ ∈ Oof B c.Ep := by
    refine ⟨show _ ∈ c.Ep from IntermediateField.inv_mem _ (IntermediateField.natCast_mem _ m), ?_⟩
    show Valued.v ((m : ℕ) : Ql B.p)⁻¹ ≤ 1
    rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_def]
    simp [h1]
  have h0 : ((m : ℕ) : Ql B.p) ≠ 0 := fun e => by simp [e] at h1
  exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (by
    rw [Subring.coe_mul, SubringClass.coe_natCast]; exact mul_inv_cancel₀ h0))

theorem heckePolynomial_coeff_eq_satake {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hE : EvF n χ φ f)
    (w : PlaceOutsideLevel D n) {a : Multiset ℂ} (ha : HasSatakeParameters₂ w.1 φ a) (hc : a.card = D.N) (k : ℕ) :
    ((LevelHeckePolynomial D c n w).map f).coeff k = (PP (a.map B.iC.symm)).coeff k := by
  have hs0 : B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ≠ 0 := by
    rw [_root_.map_ne_zero, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  set s := B.iC.symm (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) with hsd
  have hs2 : ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p) = s ^ 2 := by
    rw [hsd, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w.1 from Nat.cast_nonneg _)]
    simp [RamanujanSelberg.q]
  have hq : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
    simpa using ((isUnit_q (c := c) w).map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
      ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))
  rw [coeff_PP_eq_neg_one_pow_mul_esymm, coeff_map', LevelHeckePolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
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
    have he : (a.map B.iC.symm).esymm k = B.iC.symm (a.esymm k) := by
      simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, map_multiset_prod,
        Function.comp_def]
    rw [he]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [T, Multiset.esymm]
    · rw [hE.2 w k a hk0 (by omega) ha, map_mul, map_pow, ← hsd, ← mul_assoc, show D.N = 2 * B.b + 1 from B.hp,
        ArtinGaloisProofs.F8E_7a.coef_id hs0 (Nat.le_of_lt_succ (B.hp ▸ hk : k < 2 * B.b + 1 + 1)), one_mul]
  · rw [if_neg (by omega), map_zero, Multiset.esymm,
      Multiset.powersetCard_eq_empty _ (by rw [Multiset.card_map, hc]; omega)]
    simp
where coeff_map' := @Polynomial.coeff_map

def rd {N : ℕ} (z : Fin N → ℂˣ) : Multiset (Ql B.p) :=
  Finset.univ.val.map fun k => B.iC.symm (z k : ℂ)

theorem residueMultiset_inv {N : ℕ} (z : Fin N → ℂˣ) :
    rd (B := B) (fun k => (z k)⁻¹) = (rd (B := B) z).map (·⁻¹) := by
  simp [rd, Multiset.map_map, Function.comp_def]

def IsBlockSumOfCharacters (χ : Arith D) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (a : LocalCorrespondence.ArtinMapFamily) (V' : WD (LocalCorrespondence.lf w) D.N) : Prop :=
  ∃ U : Fin D.N → WD (LocalCorrespondence.lf w) 1, WD.IsSum U 0 V' ∧
    ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over → ∀ j : Fin D.N,
      (j.val < B.b + 1 → (U j).Unr ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z - 1‖ < 1) ∧
      (B.b + 1 ≤ j.val →
        (∀ (u : (LocalCorrespondence.lf w).Kˣ) (y : 𝓞 D.F) (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ), Valued.v (u : (LocalCorrespondence.lf w).K) = 1 →
          (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y →
          Valued.v (e.nm u - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1 →
          ChV a (U j) u (B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t))))) ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z + 1‖ < 1)

theorem hN (D : Datum B) : D.N = B.b + 1 + B.b := by have := B.hp; show B.p = _; omega

theorem dl_eq_one_of_level_zero {χ : Arith D} (h : χ.Lev 0) (i : Fin D.r) (n : ℕ) (m : ZMod (B.p ^ n)) : χ.dl i n m = 1 := by
  have := h (Pi.single i ((m.val : ℕ) : ℤ_[B.p]))
  rw [pow_zero, one_smul] at this
  rw [Arith.dl, this, Units.val_one]

theorem blk_of_split {χ : Arith D} (hχ : χ.Lev 0) {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n))
    {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {V' : WD (LocalCorrespondence.lf w) D.N} {z : Fin D.N → ℂˣ} (hd : Diag V' z)
    (hs : Split B.b (rd (B := B) z)) : IsBlockSumOfCharacters χ i n w a V' := by
  obtain ⟨y, hy, hy'⟩ := split_tuple (hN D) hs
  have y0 : ∀ j, y j ≠ 0 := fun j e0 => by
    rcases Nat.lt_or_ge (j : ℕ) (B.b + 1) with hj | hj
    · simpa [e0] using (hy' j).1 hj
    · simpa [e0] using (hy' j).2 hj
  let z' : Fin D.N → ℂˣ := fun j => Units.mk0 (B.iC (y j)) ((_root_.map_ne_zero _).2 (y0 j))
  have hd' : Diag V' z' := diag_perm hd (by
    have := congrArg (Multiset.map B.iC) hy
    simpa [rd, Multiset.map_map, Function.comp_def, z'] using this.symm)
  refine ⟨fun j => unramifiedCharWD (z' j), diag_sum hd', fun e he j => ?_⟩
  have key : ∀ (x : (LocalCorrespondence.lf w).Kˣ) (v : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (unramifiedCharWD (z' j)) x v →
      B.iC.symm v = y j := by
    intro x v hx hv
    obtain ⟨g, hg⟩ := (ha (LocalCorrespondence.lf w)).1 x
    rw [← hv g hg, unramifiedCharWD_ρ, ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter_frob _ (deg_of_unif h e he ha (by rw [hg, hx]))]
    simp [z']
  refine ⟨fun hj => ⟨unramifiedCharWD_unr _, fun x v hx hv => by rw [key x v hx hv]; exact (hy' j).1 hj⟩,
    fun hj => ⟨fun u _ t hu _ _ g hg => ?_, fun x v hx hv => by rw [key x v hx hv]; exact (hy' j).2 hj⟩⟩
  rw [dl_eq_one_of_level_zero hχ, map_one, unramifiedCharWD_ρ, ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter_zero _ _ (ArtinGaloisProofs.f42.deg_zero_v ha (by rw [hg]; exact hu)),
    Units.val_one]

theorem split_of_blk {χ : Arith D} {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n))
    {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {V' : WD (LocalCorrespondence.lf w) D.N} {z : Fin D.N → ℂˣ} (hd : Diag V' z)
    (hb : IsBlockSumOfCharacters χ i n w a V') : Split B.b (rd (B := B) z) := by
  obtain ⟨U, hU, hU'⟩ := hb
  obtain ⟨e, he⟩ := ext_exists h
  obtain ⟨x, g, hx, hg, hdeg⟩ := phi_exists h e he ha
  have h0 : ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = 1 := by
    intro j u hu
    have hm : (U j).ρ u 0 0 ∈ Finset.univ.val.map fun k => (U k).ρ u 0 0 := Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    rw [ArtinGaloisProofs.f42.sum_eig hU (diag_sum hd) u] at hm
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hm
    rw [← hk, unramifiedCharWD_ρ, ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter_zero _ _ hu, Units.val_one]
  have hv : ∀ j, ChV a (U j) x ((U j).ρ g 0 0) := by
    intro j g' hg'
    have hu : LocalCorrespondence.LF.deg (g⁻¹ * g') = 0 := ArtinGaloisProofs.f42.deg_zero_v ha (by rw [map_mul, map_inv, hg, hg', inv_mul_cancel]; simp)
    rw [show g' = g * (g⁻¹ * g') by group, map_mul, Matrix.mul_apply, Fin.sum_univ_one, h0 j _ hu, mul_one]
  have hs := split_of_tuple (hN D) (fun j => B.iC.symm ((U j).ρ g 0 0)) fun j =>
    ⟨fun hj => ((hU' e he j).1 hj).2 x _ hx (hv j), fun hj => ((hU' e he j).2 hj).2 x _ hx (hv j)⟩
  have e1 := congrArg (Multiset.map B.iC.symm) (ArtinGaloisProofs.f42.sum_eig hU (diag_sum hd) g)
  simp only [Multiset.map_map, Function.comp_def, unramifiedCharWD_ρ, ArtinGaloisProofs.BaseChangeFibres.unramifiedCharacter_frob _ hdeg] at e1
  rwa [e1] at hs

end ArtinGaloisProofs.OldFormDetection
