import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.LimitPolynomials
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} [CanP] {c : Coef B} {H : Type} {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor C.loci φ0}

theorem poly_eq (S : Finset (Fin D.N)) (a : Fin D.N → Ql B.p) (e : Ql B.p) :
    (∏ j ∈ S, (1 - Polynomial.C (a j * e) * X)) = (∏ j ∈ S, (1 - Polynomial.C (a j) * X)).comp (Polynomial.C e * X) := by
  rw [prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [mul_assoc]

theorem Std.plain (hs : Std 𝓕) (hA : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) (h1 : ScalarOperatorValueTheorem) (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) :
    ∃ g : Bool → ℕ → 𝓕.TT, (∀ pl j, top B.b pl < j → g pl j = 0) ∧ (∀ pl, IsUnit (g pl (top B.b pl))) ∧
      ∀ pl j χ x Fs, 𝓕.Appr χ x Fs → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ Φ U, Seq ar r i w Fs Φ U →
        Tendsto (fun n => (∏ k ∈ blk D pl, (1 - Polynomial.C (B.iC.symm (weilCharacterValue (U n k) (Φ n))) * X)).coeff j) NatHyperfilter₂ (𝓝 (x (g pl j))) := by
  obtain ⟨g, hg, hz, hu⟩ := hs.coefs hA h0 h1 h9 hm i w hw
  by_cases hq : ∀ᶠ n in NatHyperfilter₂, PlaceLiesAbove (w n) (D.qt i n)
  · refine ⟨g, hz, hu, fun pl j χ x Fs hx ar ε r hL Φ U hU => ?_⟩
    refine Tendsto.congr' ?_ (hg pl j χ x Fs hx ar ε r hL Φ U hU)
    filter_upwards [hq] with n hn
    simp only [blockPolynomial_eq_prod, blockRoot, if_pos hn]
  · have hq' : ∀ᶠ n in NatHyperfilter₂, ¬ PlaceLiesAbove (w n) (D.qt i n) := Ultrafilter.eventually_not.2 hq
    refine ⟨fun pl j => if j ≤ top B.b pl then g pl (top B.b pl - j) * Ring.inverse (g pl (top B.b pl)) else 0,
      fun pl j hj => if_neg (by omega), fun pl => ?_, fun pl j χ x Fs hx ar ε r hL Φ U hU => ?_⟩
    · simp only [le_refl, if_true, Nat.sub_self]
      refine IsUnit.mul ?_ (hu pl).ringInverse
      by_contra h
      obtain ⟨χ, x, Fs, hx⟩ := hs.point
      obtain ⟨ar, ε, r, hL⟩ := hs.llc.2.2.1
      have hpi : ∀ n, ∃ Φ : (LocalCorrespondence.lf (w n)).W, PlaceLiesAbove (w n) (D.q i n) → IsPi ar i n (w n) Φ := fun n => by
        by_cases h : PlaceLiesAbove (w n) (D.q i n)
        · obtain ⟨Φ, hΦ⟩ := pi_ex hs.llc hL.1 h
          exact ⟨Φ, fun _ => hΦ⟩
        · exact ⟨1, fun h' => absurd h' h⟩
      choose Φ hΦ using hpi
      obtain ⟨U, hU⟩ := hs.seq hx hL hw Φ (hw.mono hΦ)
      have : x (g pl 0) = 1 := by
        refine tendsto_nhds_unique (hg pl 0 χ x Fs hx ar ε r hL Φ U hU) (tendsto_const_nhds.congr fun n => ?_)
        simp [blockPolynomial_eq_prod, coeff_zero_eq_eval_zero, eval_prod]
      have h' := ((hs.sm χ x _ hx.1).2.1 h)
      rw [this, norm_one] at h'
      exact lt_irrefl _ h'
    · by_cases hj : j ≤ top B.b pl
      · have hne : x (g pl (top B.b pl)) ≠ 0 := ((hu pl).map x).ne_zero
        have hinv : x (Ring.inverse (g pl (top B.b pl))) = (x (g pl (top B.b pl)))⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← map_mul, Ring.inverse_mul_cancel _ (hu pl), map_one]
        simp only [if_pos hj, map_mul, hinv]
        have t2 := hg pl (top B.b pl) χ x Fs hx ar ε r hL Φ U hU
        refine Tendsto.congr' ?_ ((hg pl (top B.b pl - j) χ x Fs hx ar ε r hL Φ U hU).mul (t2.inv₀ hne))
        filter_upwards [hq', hU, at_ev 𝓕 hx hw, t2.eventually_ne hne] with n hn hU' hA' hne'
        have hz' : ∀ k, blockRoot i n (w n) (Φ n) (U n) k ≠ 0 := alph_ne_zero hs.llc hs.strongMultiplicityOneInput hL hA' hU'.1.1 hU'.2
        have e := coeff_prod_inv_mul_coeff_card (blockRoot i n (w n) (Φ n) (U n)) (blk D pl) (fun k _ => hz' k) j
        rw [card_blk, if_pos hj] at e
        simp only [blockPolynomial_eq_prod] at hne' ⊢
        rw [← e, mul_inv_cancel_right₀ hne']
        simp only [blockRoot, if_neg hn, inv_inv]
      · simp only [if_neg hj, map_zero]
        exact tendsto_const_nhds.congr fun n => (coeff_hi _ _ j (by rw [card_blk]; omega)).symm

theorem isArt_unique (hC : LocalCorrespondence.LLC) {ar ar' : LocalCorrespondence.ArtinMapFamily} (h : LocalCorrespondence.IsArt ar) (h' : LocalCorrespondence.IsArt ar') : ar = ar' := hC.2.2.2.1 ar ar' h h'

theorem Std.at_phi (hs : Std 𝓕) (hA : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) (h1 : ScalarOperatorValueTheorem) (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) (Ψ : ∀ n, (LocalCorrespondence.lf (w n)).W) (hΨ : ∀ n, LocalCorrespondence.LF.deg (Ψ n) = -1) :
    ∃ g : Bool → ℕ → 𝓕.TT, (∀ pl j, top B.b pl < j → g pl j = 0) ∧ (∀ pl, IsUnit (g pl (top B.b pl))) ∧
      ∀ pl j χ x Fs, 𝓕.Appr χ x Fs → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ U : ∀ n, Fin D.N → WD (LocalCorrespondence.lf (w n)) 1,
        (∀ᶠ n in NatHyperfilter₂, Blocks r (Ψ n) (Fs n) (U n)) →
        Tendsto (fun n => (∏ k ∈ blk D pl, (1 - Polynomial.C (B.iC.symm (weilCharacterValue (U n k) (Ψ n))) * X)).coeff j) NatHyperfilter₂ (𝓝 (x (g pl j))) := by
  obtain ⟨g, hz, hu, hg⟩ := hs.plain hA h0 h1 h9 hm i w hw
  obtain ⟨ar0, ε0, r0, hL0⟩ := hs.llc.2.2.1
  have hpi : ∀ n, ∃ Φ : (LocalCorrespondence.lf (w n)).W, LocalCorrespondence.LF.deg Φ = -1 ∧ (PlaceLiesAbove (w n) (D.q i n) → IsPi ar0 i n (w n) Φ) := fun n => by
    by_cases h : PlaceLiesAbove (w n) (D.q i n)
    · obtain ⟨Φ, hΦ⟩ := pi_ex hs.llc hL0.1 h
      exact ⟨Φ, hΦ.1, fun _ => hΦ⟩
    · exact ⟨Ψ n, hΨ n, fun h' => absurd h' h⟩
  choose Φ hΦd hΦ using hpi
  have hτ : ∀ n, LocalCorrespondence.LF.deg ((Φ n)⁻¹ * Ψ n) = 0 := fun n => by rw [deg_mul, deg_inv, hΦd, hΨ]; rfl
  obtain ⟨δ, hδ⟩ := exists_isDiamondElement c hs.llc hL0.1 i w hw (fun n => (Φ n)⁻¹ * Ψ n) hτ
  refine ⟨fun pl j => g pl j * (if pl then 1 else algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ) ^ j, fun pl j hj => by simp [hz pl j hj],
    fun pl => ?_, fun pl j χ x Fs hx ar ε r hL U hU => ?_⟩
  · refine (hu pl).mul (IsUnit.pow _ ?_)
    cases pl
    · simp only [Bool.false_eq_true, if_false]
      refine IsUnit.map _ ?_
      obtain ⟨t, l, -, -, rfl⟩ := hδ
      exact (Group.isUnit _).map _
    · simp
  obtain rfl := isArt_unique hs.llc hL.1 hL0.1
  have hU' : ∀ᶠ n in NatHyperfilter₂, LocalCorrespondence.LF.deg (Φ n) = -1 ∧ Blocks r (Φ n) (Fs n) (U n) := by
    filter_upwards [hU, at_ev 𝓕 hx hw] with n h2 h3
    exact ⟨hΦd n, h2.1, fun k => (blocks_good hs.llc hs.strongMultiplicityOneInput hL h3 (hΨ n) h2 k).2.2 _ (hΦd n)⟩
  have hS : Seq ar r i w Fs Φ U := by
    filter_upwards [hU', hw] with n h2 h3
    exact ⟨hΦ n h3, h2.2⟩
  rw [map_mul, map_pow]
  refine Tendsto.congr' ?_ ((hg pl j χ x Fs hx ar ε r hL Φ U hS).mul (tendsto_const_nhds (x := x (if pl then 1 else algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ) ^ j)))
  filter_upwards [eventually_weilCharacterValue_eq_diamond 𝓕 hs.llc hs.strongMultiplicityOneInput hx (at_ev 𝓕 hx hw) hL hU' hτ hδ] with n hn
  have e : ∏ k ∈ blk D pl, (1 - Polynomial.C (B.iC.symm (weilCharacterValue (U n k) (Ψ n))) * X) =
      ∏ k ∈ blk D pl, (1 - Polynomial.C (B.iC.symm (weilCharacterValue (U n k) (Φ n)) * x (if pl then 1 else algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT δ)) * X) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    conv_lhs => rw [← mul_inv_cancel_left (Φ n) (Ψ n), weilCharacterValue_mul, map_mul, hn k]
    cases pl
    · simp [blk] at hk
      rw [if_neg (by omega)]; simp
    · simp [blk] at hk
      rw [if_pos (by omega)]; simp
  rw [e, poly_eq, comp_C_mul_X_coeff]

end ArtinGaloisProofs.F8_blocks
