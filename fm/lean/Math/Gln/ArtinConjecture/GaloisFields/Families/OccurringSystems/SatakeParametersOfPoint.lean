import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.SystemAtLevelZero
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ComplexHypotheses
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenLimitMap

theorem exists_esymm (N : ℕ) (e : ℕ → ℂ) (he : e 0 = 1) :
    ∃ a : Multiset ℂ, a.card = N ∧ ∀ j ≤ N, a.esymm j = e j := by
  let P : ℂ[X] := ∑ j ∈ Finset.range (N + 1), monomial (N - j) ((-1) ^ j * e j)
  have hc : ∀ j ≤ N, P.coeff (N - j) = (-1) ^ j * e j := fun j hj => by
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j (fun b hb hne => if_neg (by rw [Finset.mem_range] at hb; omega))
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl]
  have h1 : P.coeff N = 1 := by simpa [he] using hc 0 (Nat.zero_le _)
  have hle : P.natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hd : P.natDegree = N := le_antisymm hle (le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero))
  have hl : P.leadingCoeff = 1 := by rw [leadingCoeff, hd, h1]
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = N := by rw [← hsp.natDegree_eq_card_roots, hd]
  refine ⟨P.roots, hcard, fun j hj => ?_⟩
  have := Polynomial.coeff_eq_esymm_roots_of_card (hcard.trans hd.symm) (k := N - j) (by omega)
  rw [hc j hj, hl, hd, one_mul, show N - (N - j) = j by omega] at this
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this).symm

theorem map_qz_of_isUnit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : R} (hx : IsUnit x) (e : ℤ) :
    f (ringZPow x e) = ringZPow (f x) e := by
  obtain ⟨u, rfl⟩ := hx
  unfold ringZPow
  split
  · rw [map_pow]
  · rw [map_pow, Ring.inverse_unit, show f (u : R) = ((Units.map (f : R →* S) u : Sˣ) : S) from rfl,
      Ring.inverse_unit]
    rfl

theorem qz_eq_zpow {L : Type} [Field L] (x : L) (e : ℤ) : ringZPow x e = x ^ e := by
  unfold ringZPow
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [Ring.inverse_eq_inv, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), _root_.zpow_neg, inv_inv]

theorem coeff_range {R : Type} [CommRing R] (g : ℕ → R) (M k : ℕ) :
    (∑ i ∈ Finset.range M, monomial i (g i)).coeff k = if k < M then g k else 0 := by
  simp [finsetSum_coeff, coeff_monomial]

variable {B : Base} {D : Datum B} {c : Coef B}

theorem q_unit {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : bT D c) := by
  have hO : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : c.O) := by
    obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := coefficientRingProperties_holds B c
    refine (hu _).2 ?_
    rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (ArtinGaloisProofs.F8E_7a.not_dvd (n := 0) w (not_in_S0_union_Rn_zero hw)))
  let g : c.O →+* bT D c := RingHom.pi fun n =>
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))).comp (algebraMap c.O (WeightIwasawaAlgebra D c))
  simpa using hO.map g

theorem map_HW_eq_heckePolynomial {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) (y : bT D c →+* Ql B.p) (a : Multiset ℂ) (hc : a.card = D.N)
    (ha : ∀ j, 0 < j → j ≤ D.N → ArtinGalois.CohomologicalHeckeSystems.ev D w j a = B.iC (y (heckeOperatorFamily w j))) :
    (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a := by
  have hs0 : B.iC.symm (Real.sqrt (RamanujanSelberg.q w) : ℂ) ≠ 0 := by
    rw [_root_.map_ne_zero, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  set s := B.iC.symm (Real.sqrt (RamanujanSelberg.q w) : ℂ) with hsd
  have hs2 : ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) = s ^ 2 := by
    rw [hsd, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w from Nat.cast_nonneg _)]
    simp [RamanujanSelberg.q]
  have hu := q_unit (c := c) hw
  ext k
  rw [coeff_map, ArtinGaloisProofs.F8E_7a.hp_eq, ArtinGaloisProofs.F8E_7a.coeff_eulerPolynomial_eq_esymm, ← RingEquiv.coe_toRingHom, ArtinGaloisProofs.F8E_7a.esymm_map,
    RingEquiv.coe_toRingHom,
    show (LimitHeckePolynomial₂ D c fun _ => w).coeff k = if k < D.N + 1 then (show bT D c from fun n =>
      if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then (LevelHeckePolynomial D c n ⟨w, h⟩).coeff k else if k = 0 then (1 : AbstractLevelHeckeAlgebra D c n) else 0) else 0
    from coeff_range (R := bT D c) (fun i => (show bT D c from fun n =>
      if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then (LevelHeckePolynomial D c n ⟨w, h⟩).coeff i else if i = 0 then (1 : AbstractLevelHeckeAlgebra D c n) else 0)) _ k]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [if_pos (Nat.succ_pos _)]
    have e1 : (show bT D c from fun n => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then (LevelHeckePolynomial D c n ⟨w, h⟩).coeff 0
        else if (0 : ℕ) = 0 then (1 : AbstractLevelHeckeAlgebra D c n) else 0) = 1 := at_ext fun n => by
      change (dite _ _ _) = (1 : AbstractLevelHeckeAlgebra D c n)
      split
      · simp [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, ringZPow, T]
      · simp
    refine ((congrArg y e1).trans (map_one y)).trans ?_
    simp [Multiset.esymm]
  · rcases Nat.lt_or_ge k (D.N + 1) with hk | hk
    · rw [if_pos hk]
      set e : ℤ := ((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ) with he
      have e1 : (show bT D c from fun n => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then (LevelHeckePolynomial D c n ⟨w, h⟩).coeff k
          else if k = 0 then (1 : AbstractLevelHeckeAlgebra D c n) else 0) =
          (-1) ^ k * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : bT D c) e * heckeOperatorFamily w k := at_ext fun n => by
        rw [at_mul, at_mul]
        change (dite _ _ _) = _
        by_cases hn : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
        · rw [dif_pos hn, show (heckeOperatorFamily (c := c) w k).at n = T D c n ⟨w, hn⟩ k from dif_pos hn, LevelHeckePolynomial, finsetSum_coeff]
          simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, if_pos hk]
          have q1 := map_qz_of_isUnit (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n) hu e
          rw [show (ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : bT D c) e).at n =
            ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) e from q1.trans (congrArg (fun x => ringZPow x e) (map_natCast _ _))]
          rfl
        · rw [dif_neg hn, show (heckeOperatorFamily (c := c) w k).at n = 0 from dif_neg hn, mul_zero, if_neg hk0.ne']
      refine (congrArg y e1).trans ?_
      have hv : y (heckeOperatorFamily w k) = s ^ (k * (D.N - k)) * B.iC.symm (a.esymm k) := by
        apply B.iC.injective
        rw [← ha k hk0 (by omega), map_mul, map_pow, hsd, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        rfl
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_qz_of_isUnit y hu, map_natCast, qz_eq_zpow, hs2, hv, ← mul_assoc,
        mul_assoc ((-1) ^ k), he, show D.N = 2 * B.b + 1 from B.hp,
        ArtinGaloisProofs.F8E_7a.coef_id hs0 (Nat.le_of_lt_succ (B.hp ▸ hk : k < 2 * B.b + 1 + 1)), mul_one]
    · rw [if_neg (by omega), map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]
      simp

theorem h9_iso_of (hl : ArithmeticLevelZeroEmbedding) (hcmp : LevelZeroFibreComplexComparison) (h1 : ∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) : H9_iso := by
  intro B D c W0 C hOK hC χ y hδ hμ hy ho
  obtain ⟨f0, ι, hf0, hι⟩ := hl B D c W0 C hOK hC χ y hδ hμ hy
  obtain hx := exists_levelZero_system_of_occ C y f0 D.β ι hι ho
  have hA : ∀ w, ∃ a : Multiset ℂ, a.card = D.N ∧ ∀ j, 0 < j → j ≤ D.N →
      ArtinGalois.CohomologicalHeckeSystems.ev D w j a = B.iC (y (heckeOperatorFamily w j)) := by
    intro w
    have hq : (Real.sqrt (RamanujanSelberg.q w) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    obtain ⟨a, ha, hae⟩ := exists_esymm D.N
      (fun j => if j = 0 then 1 else B.iC (y (heckeOperatorFamily w j)) / (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j))) (if_pos rfl)
    refine ⟨a, ha, fun j j0 hj => ?_⟩
    rw [ArtinGalois.CohomologicalHeckeSystems.ev, hae j hj, if_neg j0.ne', mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  choose A hcard hev using hA
  obtain ⟨wt, V, _, _, σ, U, Uw, hwt, hlev, hne⟩ :=
    hcmp B D c W0 C hOK hC χ f0 (fun w j => y (heckeOperatorFamily w j)) hδ hμ hf0 hx A fun w _ => ⟨hcard w, hev w⟩
  obtain ⟨S, hr, -, hsat⟩ := h1 B D wt σ hwt U Uw _ A D.β hlev (fun w _ => hcard w) hne
  exact ⟨S, hr, fun w hw => ⟨A w, hsat w hw, map_HW_eq_heckePolynomial hw y (A w) (hcard w) (hev w)⟩⟩

end ArtinGaloisProofs.GenEigenLimitMap
