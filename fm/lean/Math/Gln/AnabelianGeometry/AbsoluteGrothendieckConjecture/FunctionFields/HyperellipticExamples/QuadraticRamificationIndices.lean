import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.QuadraticConjugation

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem in_y_ne {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) : y ≠ 0 := by
  rintro rfl
  apply hQ 0
  apply (algebraMap (RatFunc k) F).injective
  rw [← hy]; simp

theorem in_ord_y {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    {V' : Place k F} {V : Place k (RatFunc k)} (h : V'.1.comap (algebraMap (RatFunc k) F) = V.1)
    {t : RatFunc k} (ht : IsUnif V t) :
    2 * ord V' y = ord V' (algebraMap (RatFunc k) F t) * ord V Q := by
  have := ord_algebraMap_eq_ramification_mul (k := k) (F := RatFunc k) (F' := F) h ht Q
  rw [← hy, ord_pow] at this
  push_cast at this
  linarith

theorem in_ram {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) (htop : (RatFunc k)⟮y⟯ = ⊤)
    {V' : Place k F} {V : Place k (RatFunc k)} (h : V'.1.comap (algebraMap (RatFunc k) F) = V.1)
    {t : RatFunc k} (ht : IsUnif V t) (hodd : Odd (ord V Q)) :
    ord V' (algebraMap (RatFunc k) F t) = 2 := by
  have hordy := in_ord_y hy h ht
  obtain ⟨h1, h2⟩ := in_fund_le h ht
  rw [in_finrank hy hQ htop] at h2
  push_cast at h2
  obtain ⟨j, hj⟩ := hodd
  by_contra hne
  have he : ord V' (algebraMap (RatFunc k) F t) = 1 := by omega
  rw [he, hj] at hordy
  omega

theorem in_unram {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) (htop : (RatFunc k)⟮y⟯ = ⊤)
    {V' : Place k F} {V : Place k (RatFunc k)} (h : V'.1.comap (algebraMap (RatFunc k) F) = V.1)
    {t : RatFunc k} (ht : IsUnif V t) (m : ℤ) (hm : ord V Q = 2 * m) :
    ord V' (algebraMap (RatFunc k) F t) = 1 := by
  obtain ⟨φ, hφ, hφy⟩ := in_phi hy hQ htop
  have hT0 : algebraMap (RatFunc k) F t ≠ 0 := (map_ne_zero _).2 ht.1
  have hy0 := in_y_ne hy hQ
  have hordy := in_ord_y hy h ht
  rw [hm] at hordy
  obtain ⟨z, hz⟩ : ∃ z : F, z = y / algebraMap (RatFunc k) F t ^ m := ⟨_, rfl⟩
  have hTm : algebraMap (RatFunc k) F t ^ m ≠ 0 := zpow_ne_zero _ hT0
  have hyz : y = z * algebraMap (RatFunc k) F t ^ m := by rw [hz, div_mul_cancel₀ _ hTm]
  have hordz : ord V' z = 0 := by
    rw [hz, ord_div V' hy0 hTm, ord_zpow]; linarith
  have hφz : φ z = -z := by
    rw [hz, map_div₀, map_zpow₀, hφy, φ.commutes]; ring
  obtain ⟨b, hb⟩ := ord_value V' (f := z) (g := 1) one_ne_zero (ord_one V') (Or.inr hordz.ge)
  rw [← Algebra.algebraMap_eq_smul_one b] at hb
  have hzb : z - algebraMap k F b ≠ 0 := by
    intro h0
    apply in_not_mem hy hQ (algebraMap k (RatFunc k) b * t ^ m)
    rw [map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply, hyz, ← sub_eq_zero.1 h0]
  have hb1 : 1 ≤ ord V' (z - algebraMap k F b) := by
    rcases hb with h0 | h0
    · exact absurd h0 hzb
    · omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hb1
    omega
  obtain ⟨W, hW⟩ := in_conj hφ V'
  have hWover : W.1.comap (algebraMap (RatFunc k) F) = V.1 := (in_conj_over hW).trans h
  have hne : V' ≠ W := by
    intro hVW
    have h1 : (z - algebraMap k F b) ∈ W.1 ∧ (z - algebraMap k F b)⁻¹ ∉ W.1 := by
      rw [← hVW]; exact (in_one_le_iff V' hzb).1 hb1
    rw [hW, hW, map_inv₀] at h1
    have hφb : φ (z - algebraMap k F b) = -z - algebraMap k F b := by
      rw [map_sub, hφz, IsScalarTower.algebraMap_apply k (RatFunc k) F b, φ.commutes]
    rw [hφb] at h1
    have hnz : -z - algebraMap k F b ≠ 0 := by
      intro h0; rw [h0, inv_zero] at h1; exact h1.2 (zero_mem _)
    have h2 := (in_one_le_iff V' hnz).2 h1
    have h3 := ord_add_ge V' (Or.inr hb1) (Or.inr h2)
    have hsum : (z - algebraMap k F b) + (-z - algebraMap k F b) = algebraMap k F (-2 * b) := by
      rw [map_mul, map_neg, map_ofNat]; ring
    rw [hsum] at h3
    have hc : algebraMap k F (-2 * b) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero (by norm_num) hb0)
    rcases h3 with h3 | h3
    · exact hc h3
    · rw [ord_const] at h3; omega
  have h4 := in_fund_two h hWover hne ht
  have h5 := (in_fund_le hWover ht).1
  have h6 := (in_fund_le h ht).1
  rw [in_finrank hy hQ htop] at h4
  push_cast at h4
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
