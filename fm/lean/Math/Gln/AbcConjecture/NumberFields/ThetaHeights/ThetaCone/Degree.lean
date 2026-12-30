module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.FractionField
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

private theorem isFormOfDegree_one : IsFormOfDegree 0 (1 : BaseRing g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem IsFormOfDegree.prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → BaseRing g)
    (hF : ∀ i ∈ t, IsFormOfDegree (deg i) (F i)) : IsFormOfDegree (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact isFormOfDegree_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem IsFormOfDegree.sum {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → BaseRing g)
    (hF : ∀ i ∈ t, IsFormOfDegree d (F i)) : IsFormOfDegree d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isFormOfDegree_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isFormOfDegree_frameForm (M : ℕ) (f : Frame g M) : IsFormOfDegree (frameDegree g) (frameForm M f) :=
  ⟨fun τ => frameJacobian M τ f, frameForm_apply M f⟩

private theorem IsFormOfDegree.intCast_mul {d : ℕ} (n : ℤ) {F : BaseRing g} (hF : IsFormOfDegree d F) :
    IsFormOfDegree d ((n : BaseRing g) * F) := by
  have h := (isFormOfDegree_algebraMap (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem isFormOfDegree_chiCombinationForm (M : ℕ) (n : (Characteristic g 2 → Characteristic g M) → ℤ) :
    IsFormOfDegree (4 ^ g) (chiCombinationForm M n) := by
  refine IsFormOfDegree.sum _ _ fun σ _ => IsFormOfDegree.intCast_mul _ ?_
  have hσ : (transversalElement M σ).1 = ∏ s, thetaNull M (σ s) := by
    rw [transversalElement]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : Characteristic g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact IsFormOfDegree.prod _ _ _ fun s _ => isFormOfDegree_thetaNull M (σ s)

private theorem eq_zero_of_sum_eq_zero_shift {s : Finset ℕ} (E : ℕ) {F : ℕ → BaseRing g}
    (hF : ∀ d ∈ s, IsFormOfDegree (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : Siegel (baseMatrix x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (baseMatrix x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, hyκ⟩ := exists_baseOpen hτ κ
    have h2 := map_sum (AbcNumberFields.Preliminaries₃.smoothRing.value y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, hyκ, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ hne => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem IsFormOfDegree.eq_zero_of_sum_eq_zero {s : Finset ℕ} {F : ℕ → BaseRing g}
    (hF : ∀ d ∈ s, IsFormOfDegree d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  eq_zero_of_sum_eq_zero_shift 0 hF h

theorem isFractionOfDegree_algebraMap {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) :
    IsFractionOfDegree d (algebraMap (BaseRing g) (BaseField g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, isFormOfDegree_one, by rw [map_one, mul_one]⟩

private theorem isFractionOfDegree_zero (d : ℕ) : IsFractionOfDegree d (0 : BaseField g) :=
  ⟨0, 0, 1, one_ne_zero, isFormOfDegree_zero _, isFormOfDegree_one, by rw [zero_mul, map_zero]⟩

private theorem isFractionOfDegree_one : IsFractionOfDegree 0 (1 : BaseField g) := by
  have h := isFractionOfDegree_algebraMap (g := g) isFormOfDegree_one
  rwa [map_one] at h

theorem IsFractionOfDegree.mul {d e : ℕ} {x y : BaseField g} (hx : IsFractionOfDegree d x)
    (hy : IsFractionOfDegree e y) : IsFractionOfDegree (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hQf', hye⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hQf', ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← hye]
    ring

theorem IsFractionOfDegree.add {d : ℕ} {x y : BaseField g} (hx : IsFractionOfDegree d x)
    (hy : IsFractionOfDegree d y) : IsFractionOfDegree d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hQf', hye⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hQf', ?_⟩
  · refine IsFormOfDegree.add ?_ ?_
    · convert hP.mul hQf' using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← hye]
    ring

theorem IsFractionOfDegree.intCast_mul {d : ℕ} (n : ℤ) {x : BaseField g} (hx : IsFractionOfDegree d x) :
    IsFractionOfDegree d ((n : BaseField g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : BaseRing g) * P, Q, hQ, hP.intCast_mul n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem IsFractionOfDegree.prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → BaseField g)
    (hx : ∀ i ∈ t, IsFractionOfDegree (deg i) (x i)) :
    IsFractionOfDegree (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact isFractionOfDegree_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem IsFractionOfDegree.sum {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → BaseField g)
    (hx : ∀ i ∈ t, IsFractionOfDegree d (x i)) : IsFractionOfDegree d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isFractionOfDegree_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem IsFractionOfDegree.pow {w : ℕ} {x : BaseField g} (hx : IsFractionOfDegree w x) (n : ℕ) :
    IsFractionOfDegree (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact isFractionOfDegree_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem isFractionOfDegree_aeval {σ : Type*} {w : σ → ℕ} {x : σ → BaseField g}
    (hx : ∀ s, IsFractionOfDegree (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : IsFractionOfDegree d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine IsFractionOfDegree.sum _ _ fun m hm => ?_
  rw [eq_intCast]
  refine IsFractionOfDegree.intCast_mul _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact IsFractionOfDegree.prod _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem IsFractionOfDegree.eq_zero_of_sum_eq_zero {s : Finset ℕ} {x : ℕ → BaseField g}
    (hx : ∀ d ∈ s, IsFractionOfDegree d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, IsFormOfDegree (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (IsFormOfDegree.prod (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (BaseRing g) (BaseField g) (∏ d' ∈ s, Q d') =
      algebraMap (BaseRing g) (BaseField g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (BaseRing g) (BaseField g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have hQ0 : algebraMap (BaseRing g) (BaseField g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (BaseRing g) (BaseField g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [eq_zero_of_sum_eq_zero_shift _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right hQ0

theorem weightedHomogeneousComponent_mem_ker {σ : Type*} {w : σ → ℕ} {x : σ → BaseField g}
    (hx : ∀ s, IsFractionOfDegree (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact IsFractionOfDegree.eq_zero_of_sum_eq_zero
      (fun n _ => isFractionOfDegree_aeval hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end AbcNumberFields.ThetaHeights
