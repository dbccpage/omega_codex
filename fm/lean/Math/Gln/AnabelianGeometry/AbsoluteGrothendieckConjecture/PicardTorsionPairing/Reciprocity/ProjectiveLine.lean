import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Reciprocity.RationalFunctionFieldPlaces

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem weil_reciprocity_projective_line {t h : F} (ht : Transcendental k t) (hT : k⟮t⟯ = ⊤) (h0 : h ≠ 0)
    (hd : ∀ V : Place k F, ord V t ≠ 0 → ord V h = 0) : ev h (dv k t) = ev t (dv k h) := by
  classical
  obtain ⟨I, P, hPI, hne, ho⟩ := exists_places_ord_sub_algebraMap ht hT
  have ot : ∀ V : Place k F, ord V t = (if P 0 = V then 1 else 0) - if I = V then 1 else 0 := fun V => by
    simpa using ho 0 V
  have t0 : t ≠ 0 := by simpa using hne 0
  have oI : ord I t = -1 := by rw [ot, if_neg (hPI 0), if_pos rfl]; rfl
  have oZ : ord (P 0) t = 1 := by rw [ot, if_pos rfl, if_neg (hPI 0).symm]; rfl
  have hI : ord I h = 0 := hd I (by omega)
  have hZ : ord (P 0) h = 0 := hd _ (by omega)
  have hPa : ∀ V : Place k F, I ≠ V → P (val V t) = V := fun V hV => by
    by_contra hc
    have h1 : 0 ≤ ord V t := by rw [ot, if_neg hV]; split_ifs <;> omega
    have h2 := ((val_lt_one_iff V _).1 (val_spec V h1)).resolve_left (hne _)
    rw [ho, if_neg hc, if_neg hV] at h2
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place k F), S = (dv k h).support := ⟨_, rfl⟩
  have mS : ∀ V : Place k F, V ∈ S ↔ ord V h ≠ 0 := fun V => by rw [hS, Finsupp.mem_support_iff, principalDivisor_apply₂]
  have sI : ∀ V ∈ S, I ≠ V := fun V hV e => (mS V).1 hV (e ▸ hI)
  have sZ : ∀ V ∈ S, V ≠ P 0 := fun V hV e => (mS V).1 hV (e ▸ hZ)
  have hs : ∑ V ∈ S, ord V h = 0 := by rw [hS]; exact deg_principal_divisor_eq_zero₃ h
  obtain ⟨r, hr⟩ : ∃ r : F, r = ∏ V ∈ S, (t - algebraMap k F (val V t)) ^ ord V h := ⟨_, rfl⟩
  have r0 : r ≠ 0 := hr ▸ Finset.prod_ne_zero_iff.2 fun V _ => zpow_ne_zero _ (hne _)
  have or : ∀ W : Place k F, ord W r = ord W h := fun W => by
    rw [hr, ord_prod_zpow W S (fun V => t - algebraMap k F (val V t)) (fun V => ord V h) fun V => hne _]
    have e : ∀ V ∈ S, ord V h * ord W (t - algebraMap k F (val V t)) =
        (if V = W then ord V h else 0) - ord V h * (if I = W then 1 else 0) := fun V hV => by
      rw [ho, hPa V (sI V hV), mul_sub, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero,
      Finset.sum_ite_eq']
    split_ifs with hW
    · rfl
    · exact (not_not.1 fun hh => hW ((mS W).2 hh)).symm
  obtain ⟨c, hc⟩ := const_of_regular (k := k) (f := h / r) fun V => by rw [ord_div V h0 r0, or, sub_self]
  have c0 : c ≠ 0 := fun e => div_ne_zero h0 r0 (by rw [hc, e, map_zero])
  have hh : h = algebraMap k F c * r := by rw [← hc, div_mul_cancel₀ _ r0]
  have vh : ∀ W : Place k F, ord W h = 0 → val W h = c * val W r := fun W hW => by
    rw [← val_const W c, ← val_mul W (ord_const W c).ge (by rw [or, hW]), ← hh]
  have vZ : val (P 0) r = ∏ V ∈ S, val V t ^ ord V h := by
    rw [hr, val_prod_zpow (P 0) S (fun V => t - algebraMap k F (val V t)) (fun V => ord V h) (fun V => hne _)
      fun V hV => by rw [ho, hPa V (sI V hV), if_neg (sZ V hV), if_neg (hPI 0).symm]; rfl]
    have e : ∀ V ∈ S, val (P 0) (t - algebraMap k F (val V t)) ^ ord V h =
        (-1 : k) ^ ord V h * val V t ^ ord V h := fun V _ => by
      rw [← mul_zpow, neg_one_mul, val_eq (P 0) (c := -val V t)]
      rw [map_neg, sub_neg_eq_add, sub_add_cancel, val_lt_one_iff]
      exact Or.inr oZ.ge
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₃ (neg_ne_zero.2 one_ne_zero), hs, zpow_zero, one_mul]
  have vI : val I r = 1 := by
    have e : r = ∏ V ∈ S, ((t - algebraMap k F (val V t)) / t) ^ ord V h := by
      simp only [div_zpow]
      rw [Finset.prod_div_distrib, prod_zpow_eq_zpow_sum₃ t0, hs, zpow_zero, div_one, hr]
    rw [e, val_prod_zpow I S (fun V => (t - algebraMap k F (val V t)) / t) (fun V => ord V h)
      (fun V => div_ne_zero (hne _) t0)
      fun V _ => by rw [ord_div I (hne _) t0, ho, if_neg (hPI _), if_pos rfl, oI]; rfl]
    refine Finset.prod_eq_one fun V _ => ?_
    rw [val_eq I (c := 1), one_zpow]
    have e2 : (t - algebraMap k F (val V t)) / t - algebraMap k F 1 = algebraMap k F (-val V t) / t := by
      rw [map_one, map_neg]; field_simp; ring
    rw [e2, val_lt_one_iff]
    by_cases hz : algebraMap k F (-val V t) = 0
    · exact Or.inl (by rw [hz, zero_div])
    · exact Or.inr (by rw [ord_div I hz t0, ord_const, oI]; omega)
  have sub : (dv k t).support ⊆ {P 0, I} := fun V hV => by
    rw [Finsupp.mem_support_iff, principalDivisor_apply₂, ot] at hV
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    rw [not_or] at hc
    rw [if_neg fun e => hc.1 e.symm, if_neg fun e => hc.2 e.symm] at hV
    exact hV rfl
  rw [ev_eq h sub, Finset.prod_pair (hPI 0), principalDivisor_apply₂, principalDivisor_apply₂, oI, oZ, vh _ hI, vh _ hZ, vI, vZ,
    ev_eq t (D := dv k h) (S := S) hS.ge, zpow_one, mul_one, zpow_neg_one, mul_comm c, mul_inv_cancel_right₀ c0]
  rfl

end
end AbsoluteGrothendieck.PicTorsionPairing
