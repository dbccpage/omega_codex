import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Norm.CharacteristicPolynomialReduction

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem val_norm_neg_eq_prod_neg_pow {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {t : F} (ht : IsUnif V t) {f : F'} {c : Place k F' → k}
    (hf : ∀ W ∈ S, (f - algebraMap k F' (c W)) * (algebraMap F F' t)⁻¹ ∈ W.1) :
    val V (Algebra.norm F (-f)) = ∏ W ∈ S, (-c W) ^ (ord W (algebraMap F F' t)).toNat := by
  classical
  have he : ∀ W ∈ S, 1 ≤ ord W (algebraMap F F' t) := fun W hW => ps_e_pos (ps_over_iff.2 ((hS W).1 hW)) ht
  have t0 : algebraMap F F' t ≠ 0 := (_root_.map_ne_zero _).2 ht.1
  have hi : ∀ W ∈ S, f ∈ W.1 := fun W hW => by
    have h1 := add_mem (mul_mem (hf W hW) ((mem_iff_ord W (algebraMap F F' t)).2 (by have := he W hW; omega)))
      (W.2.1 (c W))
    rwa [inv_mul_cancel_right₀ t0, sub_add_cancel] at h1
  obtain ⟨R, h1, h2, h3, -⟩ := exists_charpoly_reduction_X_pow_dvd hS ht hi
  have hd : ∀ a : k, (X - C a) ^ (∑ W ∈ S with c W = a, (ord W (algebraMap F F' t)).toNat) ∣ R := fun a => by
    obtain ⟨R', -, -, g3, g4⟩ := exists_charpoly_reduction_X_pow_dvd hS ht (h := f - algebraMap k F' a) fun W hW => sub_mem (hi W hW) (W.2.1 a)
    obtain ⟨G, hG⟩ := g4 (S.filter fun W => c W = a) (Finset.filter_subset _ _) fun W hW => by
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hW
      rw [← m2]; exact hf W m1
    refine ⟨G.comp (X - C a), Polynomial.funext fun x => ?_⟩
    have g5 := g3 (x - a)
    rw [hG, map_sub (algebraMap k F'), sub_sub_sub_cancel_right, ← h3] at g5
    rw [← g5]
    simp [eval_comp]
  have hQ : ∏ W ∈ S, (X - C (c W)) ^ (ord W (algebraMap F F' t)).toNat ∣ R := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := S.image c) (g := c) fun W hW => Finset.mem_image_of_mem c hW]
    have e : ∀ a ∈ S.image c, ∏ W ∈ S with c W = a, (X - C (c W)) ^ (ord W (algebraMap F F' t)).toNat =
        (X - C a) ^ (∑ W ∈ S with c W = a, (ord W (algebraMap F F' t)).toNat) := fun a _ => by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun W hW => by rw [(Finset.mem_filter.1 hW).2]
    rw [Finset.prod_congr rfl e]
    exact Finset.prod_dvd_of_coprime (fun a _ b _ hab =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow) fun a _ => hd a
  have hm : ∀ W ∈ S, ((X - C (c W)) ^ (ord W (algebraMap F F' t)).toNat).Monic := fun W _ => (monic_X_sub_C _).pow _
  have hR := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ hm) h1 hQ (by
    obtain ⟨S', hS', hfund⟩ := ps_fund F' V
    have e : S' = S := Finset.ext fun W => by rw [hS, hS']
    subst e
    have h5 := hfund t
    rw [ord_unif V ht, mul_one] at h5
    rw [natDegree_prod_of_monic _ _ hm, h2]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    zify
    rw [← h5]
    exact Finset.sum_le_sum fun W _ => Int.self_le_toNat _)
  have h0 := h3 0
  rw [map_zero, zero_sub] at h0
  rw [← h0, hR, eval_prod]
  simp

theorem val_norm_eq_prod_val_pow_ord {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {t : F} (ht : IsUnif V t) {u : F'} (hu0 : u ≠ 0) (hu : ∀ W ∈ S, ord W u = 0) :
    val V (Algebra.norm F u) = ∏ W ∈ S, val W u ^ ord W (algebraMap F F' t) := by
  have he : ∀ W ∈ S, 1 ≤ ord W (algebraMap F F' t) := fun W hW => ps_e_pos (ps_over_iff.2 ((hS W).1 hW)) ht
  have t0 : algebraMap F F' t ≠ 0 := (_root_.map_ne_zero _).2 ht.1
  obtain ⟨g, hg⟩ := approx S (fun W => algebraMap k F' (val W u)) fun W => ord W (algebraMap F F' t)
  have hv : ∀ W ∈ S, val W g = val W u := fun W hW =>
    val_eq W ((val_lt_one_iff W _).2 (Or.inr (by rw [(hg W hW).2]; exact he W hW)))
  have hu' : ∀ W ∈ S, val W u ≠ 0 := fun W hW => val_ne_zero W hu0 (hu W hW)
  have hg1 : ∀ W ∈ S, g ≠ 0 ∧ ord W g = 0 := fun W hW => by
    have h1 := ord_add_of_lt W (f := algebraMap k F' (val W u)) (g := g - algebraMap k F' (val W u))
      ((_root_.map_ne_zero _).2 (hu' W hW)) (Or.inr (by rw [(hg W hW).2, ord_const]; exact he W hW))
    rwa [add_sub_cancel, ord_const] at h1
  have h1 := val_norm_neg_eq_prod_neg_pow hS ht (f := -g) (c := fun W => -val W u) fun W hW => by
    rw [map_neg, neg_sub_neg, ← neg_sub, neg_mul]
    refine neg_mem ?_
    rw [mem_iff_ord, ord_mul W (hg W hW).1 (inv_ne_zero t0), ord_inv, (hg W hW).2, add_neg_cancel]
  simp only [neg_neg] at h1
  rcases S.eq_empty_or_nonempty with rfl | ⟨W₀, hW₀⟩
  · rw [Finset.prod_empty]
    exact val_norm_eq_one_of_val_eq_one hS fun W hW => absurd hW (Finset.notMem_empty W)
  have g0 := (hg1 W₀ hW₀).1
  have hw : ∀ W ∈ S, ord W (u * g⁻¹) = 0 := fun W hW => by
    rw [ord_mul W hu0 (inv_ne_zero g0), ord_inv, hu W hW, (hg1 W hW).2, neg_zero, add_zero]
  have h2 := val_norm_eq_one_of_val_eq_one hS (w := u * g⁻¹) fun W hW => ⟨(mem_iff_ord W _).2 (hw W hW).ge, by
    rw [val_mul W (hu W hW).ge (by rw [ord_inv, (hg1 W hW).2, neg_zero]), val_inv W g0 (hg1 W hW).2, hv W hW,
      mul_inv_cancel₀ (hu' W hW)]⟩
  have e : Algebra.norm F u = Algebra.norm F (u * g⁻¹) * Algebra.norm F g := by
    rw [← map_mul, inv_mul_cancel_right₀ g0]
  rw [e, val_mul V (ord_norm_nonneg_of_forall_mem fun W hW => (mem_iff_ord W _).2 (hw W ((hS W).2 hW)).ge)
    (ord_norm_nonneg_of_forall_mem fun W hW => (mem_iff_ord W _).2 (hg1 W ((hS W).2 hW)).2.ge), h2, h1, one_mul]
  refine Finset.prod_congr rfl fun W hW => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (by have := he W hW; omega)]

end
end AbsoluteGrothendieck.PicTorsionPairing
