import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.OrderProperties

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem exists_mvPolynomial_approx_ord {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : Ord x a i) (N : ℤ) :
    ∃ (B : ℕ) (Q : MvPolynomial (Fin (m + 1)) CC), Ord ((sK m CC)⁻¹ ^ B * ik (Q : PS m CC)) a i ∧
      Ord (x - (sK m CC)⁻¹ ^ B * ik (Q : PS m CC)) N i := by
  obtain ⟨B, g, e, h⟩ := hx
  let n : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => i + (B + N).toNat
  have hs := fractionCoord_ne_zero (m := m) (CC := CC)
  have e1 : ∀ Q : PS m CC, (sK m CC)⁻¹ ^ B * ik Q * sK m CC ^ B = ik Q := fun Q => by
    rw [inv_pow]; field_simp
  refine ⟨B, MvPowerSeries.trunc' CC n g, ⟨B, _, e1 _, fun I h1 h2 => ?_⟩,
    ⟨B, g - (MvPowerSeries.trunc' CC n g : PS m CC), by rw [sub_mul, e, e1, map_sub], fun I h1 h2 => ?_⟩⟩
  · rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc', h I h1 h2, ite_self]
  · rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc', if_pos, sub_self]
    intro j
    change I j ≤ i + (B + N).toNat
    refine Fin.cases (by omega) (fun j => ?_) j
    have := Finset.single_le_sum (f := fun j : Fin m => I j.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold dg at h1
    omega

theorem laurent_correspondences_keep_orders : Alg_Cut := by
  intro CC _ _ m q i w e hw hneg hadd he hden x y a hxy hx
  obtain ⟨b, hb⟩ := exists_nat_neg_le_weight_succ w
  have hs := fractionCoord_ne_zero (m := m) (CC := CC)
  have polarization_condition : ∀ (Q : MvPolynomial (Fin (m + 1)) CC) x y, e x y →
      e ((ik (Q : PS m CC) : LeafSeriesFractionField m CC) • x) ((ik (Q : PS m CC) : LeafSeriesFractionField m CC) • y) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => intro x y h; rw [MvPolynomial.coe_C]; exact (he x y h).2.1 c
    | add P Q hP hQ =>
      intro x y h; rw [MvPolynomial.coe_add, map_add, add_smul, add_smul]; exact hadd _ _ _ _ (hP x y h) (hQ x y h)
    | mul_X P j hP =>
      intro x y h
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, mul_smul, mul_smul]
      exact hP _ _ ((he x y h).2.2.1 j)
  have hinv : ∀ (B : ℕ) x y, e x y → e ((sK m CC)⁻¹ ^ B • x) ((sK m CC)⁻¹ ^ B • y) := by
    intro B
    induction B with
    | zero => intro x y h; simpa using h
    | succ B ih => intro x y h; rw [pow_succ, mul_smul, mul_smul]; exact ih _ _ (he x y h).2.2.2.1
  have hz : ∀ (k : ℤ) x y, e x y → e (sK m CC ^ k • x) (sK m CC ^ k • y) := by
    intro k x y h
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have := polarization_condition (MvPolynomial.X 0 ^ k) x y h
      rwa [MvPolynomial.coe_pow, MvPolynomial.coe_X, map_pow, ← fractionCoord_eq_algebraMap_X, ← zpow_natCast] at this
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hinv k x y h
  have hord : ∀ (n : ℤ) x y, e x y → (∀ k, Ord (x k) (n + b * i) i) → ∀ k, Ord (y k) n i := by
    intro n x y h hx k
    have h1 := (he _ _ (hz (-n) x y h)).2.2.2.2.2 (fun k => by
      have := Van_zpow_mul hw (-n) (Van_of_Ord hw hb (hx k))
      rwa [add_sub_cancel_right, add_neg_cancel] at this) k
    rw [← add_neg_cancel n] at h1
    exact Ord_of_Van hw hneg ((Van_zpow_iff hw (-n)).1 h1)
  choose X Y hXY hX using hden (b * i)
  have hY : ∀ k l, Ord (Y k l) 0 i := fun k => by
    have h1 := (he _ _ (hXY k)).2.2.2.2.2 fun l => by
      have h2 := Van_of_Ord hw hb (hX k l)
      rw [sub_self] at h2
      have h3 : Van w (if l = k then (1 : LeafSeriesFractionField m CC) else 0) 0 i := by
        split_ifs
        · exact Van_one
        · exact weightVanishing_zero
      simpa using weightVanishing_add hw h2 h3
    exact fun l => Ord_of_Van hw hneg (h1 l)
  choose B Q hQ hxQ using fun k => exists_mvPolynomial_approx_ord (hx k) (a + b * i)
  set c : Fin q → LeafSeriesFractionField m CC := fun k => (sK m CC)⁻¹ ^ B k * ik (Q k : PS m CC) with hc
  have hsum : ∀ s : Finset (Fin q), e (x - ∑ k ∈ s, c k • X k) (y - ∑ k ∈ s, c k • Y k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hxy
    | insert k s hk ih =>
      have h1 := hadd _ _ _ _ ih ((he _ _ (hinv (B k) _ _ (polarization_condition (Q k) _ _ (hXY k)))).2.1 (-1))
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      simp only [map_neg, map_one, ← mul_smul, neg_mul, one_mul, neg_smul] at h1
      convert h1 using 1 <;> simp only [hc] <;> abel
  have h2 := hord a _ _ (hsum Finset.univ) fun l => by
    have h3 : (x - ∑ k, c k • X k) l = (x l - c l) - ∑ k, c k * (X k l - if l = k then 1 else 0) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [h3]
    exact ord_sub_of_ord (hxQ l) (ord_finset_sum₂ _ _ fun k _ => ord_mul_add (hQ k) (hX k l))
  intro l
  have h4 : Ord (∑ k, c k * Y k l) a i := ord_finset_sum₂ _ _ fun k _ => by
    have := ord_mul_add (hQ k) (hY k l); rwa [add_zero] at this
  simpa using ord_add_of_ord (h2 l) h4

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
