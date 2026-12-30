import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Norm.PolynomialReduction
import Mathlib.LinearAlgebra.Charpoly.Basic

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
noncomputable section

theorem exists_monic_eval_eq_norm_sub (F : Type) {F' : Type} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F'] (h : F') :
    ∃ P : F[X], P.Monic ∧ P.natDegree = Module.finrank F F' ∧
      ∀ x : F, P.eval x = Algebra.norm F (algebraMap F F' x - h) := by
  refine ⟨(Algebra.lmul F F' h).charpoly, LinearMap.charpoly_monic _, LinearMap.charpoly_natDegree _, fun x => ?_⟩
  rw [LinearMap.eval_charpoly, Algebra.norm_apply]
  congr 1
  ext y
  simp [Algebra.smul_def]

variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {F' : Type} [Field F'] [Algebra F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem exists_charpoly_reduction_X_pow_dvd {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {t : F} (ht : IsUnif V t) {h : F'} (hh : ∀ W ∈ S, h ∈ W.1) :
    ∃ R : k[X], R.Monic ∧ R.natDegree = Module.finrank F F' ∧
      (∀ c : k, R.eval c = val V (Algebra.norm F (algebraMap k F' c - h))) ∧
      ∀ T ⊆ S, (∀ W ∈ T, h * (algebraMap F F' t)⁻¹ ∈ W.1) →
        X ^ (∑ W ∈ T, (ord W (algebraMap F F' t)).toNat) ∣ R := by
  have := ps_findim (k := k) (F := F) (F' := F')
  obtain ⟨P, hm, hd, hP⟩ := exists_monic_eval_eq_norm_sub F h
  have ea : ∀ c : k, algebraMap F F' (algebraMap k F c) = algebraMap k F' c := fun c =>
    (IsScalarTower.algebraMap_apply k F F' c).symm
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_monic_reduction_at_place V hm fun c => by
    rw [hP, mem_iff_ord, ea]
    exact ord_norm_nonneg_of_forall_mem fun W hW => sub_mem (W.2.1 c) (hh W ((hS W).2 hW))
  refine ⟨R, h1, h2.trans hd, fun c => by rw [h4, hP, ea], fun T hT hW => ?_⟩
  rw [X_pow_dvd_iff]
  intro i hi
  rw [h3]
  refine val_coeff_eq_zero_of_lt V ht P _ (fun c => ?_) hi
  rw [hP, map_mul, ea]
  set y : F' := algebraMap k F' c * algebraMap F F' t - h with hy
  by_cases y0 : y = 0
  · rw [y0, Algebra.norm_zero, zero_mul]; exact zero_mem _
  have he : ∀ W ∈ S, 1 ≤ ord W (algebraMap F F' t) := fun W hW => ps_e_pos (ps_over_iff.2 ((hS W).1 hW)) ht
  have t0 : algebraMap F F' t ≠ 0 := (_root_.map_ne_zero _).2 ht.1
  have hpos : ∀ W ∈ S, 0 ≤ ord W y := fun W hW => (mem_iff_ord W y).1
    (sub_mem (mul_mem (W.2.1 c) ((mem_iff_ord W _).2 (by have := he W hW; omega))) (hh W hW))
  have hge : ∀ W ∈ T, (((ord W (algebraMap F F' t)).toNat : ℕ) : ℤ) ≤ ord W y := fun W hT' => by
    have e : y * (algebraMap F F' t)⁻¹ = algebraMap k F' c - h * (algebraMap F F' t)⁻¹ := by
      rw [hy, sub_mul, mul_inv_cancel_right₀ t0]
    have h5 : y * (algebraMap F F' t)⁻¹ ∈ W.1 := by rw [e]; exact sub_mem (W.2.1 c) (hW W hT')
    rw [mem_iff_ord, ord_mul W y0 (inv_ne_zero t0), ord_inv] at h5
    have := he W (hT hT')
    omega
  rw [mem_iff_ord, ord_mul V (ps_norm_ne (k := k) y0) (inv_ne_zero (pow_ne_zero _ ht.1)), ord_inv, ord_pow,
    ord_unif V ht, ps_norm_ord hS y0, mul_one, Nat.cast_sum]
  have h6 := Finset.sum_le_sum hge
  have h7 := Finset.sum_le_sum_of_subset_of_nonneg hT fun W hW _ => hpos W hW
  omega

theorem val_norm_eq_one_of_val_eq_one {V : Place k F} {S : Finset (Place k F')} (hS : ∀ W : Place k F', W ∈ S ↔ placeBelowExtension F W = V)
    {w : F'} (hw : ∀ W ∈ S, w ∈ W.1 ∧ val W w = 1) : val V (Algebra.norm F w) = 1 := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  obtain ⟨R, h1, -, h3, -⟩ := exists_charpoly_reduction_X_pow_dvd hS ht (h := -w) fun W hW => neg_mem (hw W hW).1
  have h0 := h3 0
  rw [map_zero, zero_sub, neg_neg] at h0
  rw [← h0, (IsAlgClosed.splits R).eval_eq_prod_roots_of_monic h1]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  have ha' : R.eval a = 0 := (mem_roots h1.ne_zero).1 ha
  by_contra hne
  have hv : ∀ W ∈ S, val W (algebraMap k F' a - -w) ≠ 0 := fun W hW => by
    rw [sub_neg_eq_add, val_add W (ord_const W a).ge ((mem_iff_ord W w).1 (hw W hW).1), val_const, (hw W hW).2]
    exact fun e => hne (by linear_combination -e)
  obtain ⟨S', hS', hf⟩ := ps_fund F' V
  have := ps_findim (k := k) (F := F) (F' := F')
  obtain ⟨W₀, hW₀⟩ : S'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h5 := hf t
    have h6 : 0 < Module.finrank F F' := Module.finrank_pos
    rw [ord_unif V ht, Finset.sum_empty] at h5
    omega
  have y0 : algebraMap k F' a - -w ≠ 0 := fun e => hv W₀ ((hS _).2 ((hS' _).1 hW₀)) (by rw [e, val_zero])
  refine val_ne_zero V (ps_norm_ne (k := k) y0) ?_ ((h3 a).symm.trans ha')
  rw [ps_norm_ord hS y0]
  refine Finset.sum_eq_zero fun W hW => ?_
  have h7 := (mem_iff_ord W _).1 (sub_mem (W.2.1 a) (neg_mem (hw W hW).1))
  by_contra h8
  exact hv W hW (val_eq_zero W (by omega))

end
end AbsoluteGrothendieck.PicTorsionPairing
