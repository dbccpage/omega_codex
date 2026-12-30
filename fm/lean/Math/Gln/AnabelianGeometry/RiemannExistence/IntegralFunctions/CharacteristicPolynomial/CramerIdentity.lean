import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Regularity.Main

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial
open scoped Matrix

theorem discr_prod_X_sub_C_eq_det_vandermonde_sq {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) :
    (∏ i, (X - C (x i))).discr = (Matrix.vandermonde x).det ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℂ[X], P = ∏ i, (X - C (x i)) := ⟨_, rfl⟩
  rw [← hP]
  have hmon : P.Monic := by
    rw [hP]; exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))
  have hdeg : P.natDegree = d := by
    rw [hP, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
    simp
  have hdpos : 0 < P.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hd
  have h1 := resultant_deriv hdpos
  rw [hmon.leadingCoeff, mul_one] at h1
  have h2 := resultant_prod_left Finset.univ (fun i => X - C (x i)) (derivative P) (P.natDegree - 1)
    (by simp) (natDegree_derivative_le P)
  simp only [natDegree_X_sub_C] at h2
  rw [← hP] at h2
  rw [h2, Finset.prod_congr rfl (fun i _ => resultant_X_sub_C_left (derivative P) _ (x i)
    (natDegree_derivative_le P)), hdeg] at h1
  have hev : ∀ i, eval (x i) (derivative P) = ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    intro i
    rw [hP, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro k _ hki
      rw [eval_mul, eval_prod]
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := i)
        (Finset.mem_erase.2 ⟨Ne.symm hki, Finset.mem_univ _⟩) ?_) _
      simp
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsplit : ∀ i : Fin d, ∏ j ∈ Finset.univ.erase i, (x i - x j) =
      (∏ j ∈ Finset.Iio i, (x i - x j)) * ∏ j ∈ Finset.Ioi i, (x i - x j) := by
    intro i
    rw [← Finset.prod_union]
    · congr 1; ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    · exact Finset.disjoint_left.2 (fun j h1 h2 => by
        simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2; exact lt_asymm h1 h2)
  have hlow : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, (x i - x j) = (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_comm' (fun i j => by
      simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi])
  have hcard : ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i) d,
      Finset.sum_range_reflect (fun i => i) d, Finset.sum_range_id]
  have hhigh : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (x i - x j) =
      (-1) ^ (d * (d - 1) / 2) * (Matrix.vandermonde x).det := by
    have e1 : ∀ i : Fin d, ∏ j ∈ Finset.Ioi i, (x i - x j) =
        (-1) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (x j - x i) := by
      intro i
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => by ring)
    rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hcard, Matrix.det_vandermonde]
  simp only [hev, hsplit] at h1
  rw [Finset.prod_mul_distrib, hlow, hhigh] at h1
  have hu : ((-1 : ℂ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hu
  rw [← h1]; ring

def localisedFunctionSubalgebra {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : Subalgebra ℂ (NonvanishingLocus₃ h → ℂ) where
  carrier := LocalizationAwayFunctions h
  mul_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * a', N + N', fun w => ?_⟩
    simp only [Pi.mul_apply, ha, ha', map_mul, pow_add]
    rw [div_mul_div_comm]
  add_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * h ^ N' + a' * h ^ N, N + N', fun w => ?_⟩
    have hw : MvPolynomial.eval (w : Fin n → ℂ) h ≠ 0 := w.2
    simp only [Pi.add_apply, ha, ha', map_add, map_mul, map_pow, pow_add]
    field_simp
  algebraMap_mem' := by
    intro r
    exact ⟨MvPolynomial.C r, 0, fun w => by simp⟩

theorem mem_localisedFunctionSubalgebra {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (c : NonvanishingLocus₃ h → ℂ) : c ∈ localisedFunctionSubalgebra h ↔ c ∈ LocalizationAwayFunctions h :=
  Iff.rfl

theorem exists_common_denominator_of_isIntegral {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (c : NonvanishingLocus₃ h → ℂ)
    (hc : IsIntegral (localisedFunctionSubalgebra h) c) : IntegralOverLocalizationAway h (fun w : NonvanishingLocus₃ h => (w : Fin n → ℂ)) c := by
  obtain ⟨P, hmon, hP⟩ := hc
  have hcoef : ∀ i : Fin P.natDegree, ∃ (a : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ w : NonvanishingLocus₃ h,
      ((P.coeff i : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ) w =
        MvPolynomial.eval (w : Fin n → ℂ) a / MvPolynomial.eval (w : Fin n → ℂ) h ^ N :=
    fun i => (P.coeff i).2
  choose a N ha using hcoef
  refine ⟨P.natDegree, ∑ i, N i, fun i => a i * h ^ ((∑ j, N j) - N i), fun w => ?_⟩
  have hw : MvPolynomial.eval (w : Fin n → ℂ) h ≠ 0 := w.2
  have key : ∀ i, MvPolynomial.eval (w : Fin n → ℂ) (a i * h ^ ((∑ j, N j) - N i)) /
      MvPolynomial.eval (w : Fin n → ℂ) h ^ (∑ j, N j) =
      MvPolynomial.eval (w : Fin n → ℂ) (a i) / MvPolynomial.eval (w : Fin n → ℂ) h ^ N i := by
    intro i
    have hle : N i ≤ ∑ j, N j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [map_mul, map_pow]
    conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero ((∑ j, N j) - N i) hw)]
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have e : Polynomial.eval₂ (algebraMap (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ)) c P =
      c ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, ((P.coeff i : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ) * c ^ i := by
    conv_lhs => rw [hmon.as_sum]
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    rfl
  have hr := congrFun (e.symm.trans hP) w
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hr
  rw [Finset.sum_range (fun i => ((P.coeff i : localisedFunctionSubalgebra h) : NonvanishingLocus₃ h → ℂ) w * c w ^ i)] at hr
  simp only [key]
  simpa only [ha] using hr

theorem isIntegral_comp_section {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} (p : Y → NonvanishingLocus₃ h) (f : Y → ℂ)
    (hf : IntegralOverLocalizationAway h (fun y => (p y : Fin n → ℂ)) f) (t : NonvanishingLocus₃ h → Y) (ht : ∀ w, p (t w) = w) :
    IsIntegral (localisedFunctionSubalgebra h) (fun w => f (t w)) := by
  obtain ⟨m, N, a, hroot⟩ := hf
  let cc : Fin m → localisedFunctionSubalgebra h := fun i =>
    ⟨fun w => MvPolynomial.eval (w : Fin n → ℂ) (a i) / MvPolynomial.eval (w : Fin n → ℂ) h ^ N,
      (mem_localisedFunctionSubalgebra h _).2 ⟨a i, N, fun w => rfl⟩⟩
  refine ⟨X ^ m + ∑ i : Fin m, C (cc i) * X ^ (i : ℕ),
    monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  funext w
  have e := hroot (t w)
  simp only at e
  rw [ht w] at e
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, Pi.add_apply,
    Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply]
  exact e

theorem exists_local_sections_listing_fibres {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (x : NonvanishingLocus₃ h) :
    ∃ (U : Set (NonvanishingLocus₃ h)) (I : Type) (_ : Fintype I) (s : I → U → Y), IsOpen U ∧ x ∈ U ∧
      (∀ i, Continuous (s i)) ∧ (∀ u : U, Function.Injective (fun i => s i u)) ∧
      (∀ u : U, (hfin u).toFinset = Finset.univ.image (fun i => s i u)) := by
  obtain ⟨_, U, hxU, hU, _, H, hH⟩ := hp x
  refine ⟨U, p ⁻¹' {x}, (hfin x).fintype, fun i u => ((H.symm (u, i) : p ⁻¹' U) : Y), hU, hxU,
    fun i => continuous_subtype_val.comp
      (H.symm.continuous.comp (continuous_id.prodMk continuous_const)), ?_, ?_⟩
  · intro u i j hij
    exact congrArg Prod.snd (H.symm.injective (Subtype.val_injective hij))
  · intro u
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hyU : y ∈ p ⁻¹' U := by
        rw [Set.mem_preimage, hy]; exact u.2
      refine ⟨(H ⟨y, hyU⟩).2, ?_⟩
      have h1 : (H ⟨y, hyU⟩).1 = u := Subtype.ext ((hH ⟨y, hyU⟩).trans hy)
      have h2 : (u, (H ⟨y, hyU⟩).2) = H ⟨y, hyU⟩ := by rw [← h1]
      rw [h2, Homeomorph.symm_apply_apply]
    · rintro ⟨i, rfl⟩
      have := hH (H.symm (u, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm

theorem continuous_of_locally_eq_continuous {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (φ : NonvanishingLocus₃ h → ℂ)
    (hloc : ∀ x, ∃ U : Set (NonvanishingLocus₃ h), IsOpen U ∧ x ∈ U ∧ ∃ ψ : U → ℂ, Continuous ψ ∧ ∀ u : U, φ u = ψ u) :
    Continuous φ := by
  refine continuous_iff_continuousAt.2 (fun x => ?_)
  obtain ⟨U, hU, hxU, ψ, hψ, he⟩ := hloc x
  have hon : ContinuousOn φ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : U.domRestrict φ = ψ := funext he
    rw [e]; exact hψ
  exact hon.continuousAt (hU.mem_nhds hxU)

theorem continuous_sum_fibre {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (G : Y → ℂ) (hG : Continuous G) :
    Continuous (fun w : NonvanishingLocus₃ h => ∑ y ∈ (hfin w).toFinset, G y) := by
  refine continuous_of_locally_eq_continuous _ (fun x => ?_)
  obtain ⟨U, I, _, s, hU, hxU, hs, hinj, himg⟩ := exists_local_sections_listing_fibres hp hfin x
  refine ⟨U, hU, hxU, fun u => ∑ i, G (s i u),
    continuous_finsetSum _ (fun i _ => hG.comp (hs i)), fun u => ?_⟩
  rw [himg u, Finset.sum_image (fun i _ j _ hij => hinj u hij)]

theorem continuous_coeff_finset_prod {I : Type} {Z : Type} [TopologicalSpace Z] (Q : I → Z → ℂ[X])
    (hQ : ∀ i m, Continuous fun z => (Q i z).coeff m) (s : Finset I) :
    ∀ k, Continuous fun z => (∏ i ∈ s, Q i z).coeff k := by
  induction s using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    intro k
    simp only [Finset.prod_insert ha, coeff_mul]
    exact continuous_finsetSum _ (fun x _ => (hQ a x.1).mul (ih x.2))

theorem continuous_coeff_prod_fibre {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → NonvanishingLocus₃ h}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (P : Y → ℂ[X])
    (hP : ∀ m, Continuous fun y => (P y).coeff m) (k : ℕ) :
    Continuous (fun w : NonvanishingLocus₃ h => (∏ y ∈ (hfin w).toFinset, P y).coeff k) := by
  refine continuous_of_locally_eq_continuous _ (fun x => ?_)
  obtain ⟨U, I, _, s, hU, hxU, hs, hinj, himg⟩ := exists_local_sections_listing_fibres hp hfin x
  refine ⟨U, hU, hxU, fun u => (∏ i, P (s i u)).coeff k,
    continuous_coeff_finset_prod (fun i u => P (s i u)) (fun i m => (hP m).comp (hs i)) Finset.univ k,
    fun u => ?_⟩
  rw [himg u, Finset.prod_image (fun i _ j _ hij => hinj u hij)]

theorem exists_fibre_enumeration {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} {p : Y → NonvanishingLocus₃ h}
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (d : ℕ) (hd : ∀ x, Nat.card (p ⁻¹' {x}) = d) :
    ∃ t : Fin d → NonvanishingLocus₃ h → Y, (∀ j w, p (t j w) = w) ∧ (∀ w, Function.Injective (fun j => t j w)) ∧
      (∀ w, (hfin w).toFinset = Finset.univ.image (fun j => t j w)) := by
  have hc : ∀ w, (hfin w).toFinset.card = d := fun w => by
    rw [← Set.ncard_eq_toFinset_card _ (hfin w), ← Nat.card_coe_set_eq]; exact hd w
  let e : ∀ w, (hfin w).toFinset ≃ Fin d := fun w => Finset.equivFinOfCardEq (hc w)
  refine ⟨fun j w => ((e w).symm j : Y), fun j w => ?_,
    fun w i j hij => (e w).symm.injective (Subtype.ext hij), fun w => ?_⟩
  · have := ((e w).symm j).2
    rw [Set.Finite.mem_toFinset] at this
    exact this
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy
      exact ⟨e w ⟨y, hy⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact ((e w).symm j).2

theorem sum_fibre_mem_localizationAwayFunctions {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) {Y : Type} [TopologicalSpace Y]
    {p : Y → NonvanishingLocus₃ h} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) {d : ℕ}
    (t : Fin d → NonvanishingLocus₃ h → Y) (hinj : ∀ w, Function.Injective (fun j => t j w))
    (himg : ∀ w, (hfin w).toFinset = Finset.univ.image (fun j => t j w))
    (G : Y → ℂ) (hG : Continuous G) (hGi : ∀ j, IsIntegral (localisedFunctionSubalgebra h) (fun w => G (t j w))) :
    (fun w : NonvanishingLocus₃ h => ∑ y ∈ (hfin w).toFinset, G y) ∈ LocalizationAwayFunctions h := by
  refine regular h hh _ (continuous_sum_fibre hp hfin G hG) (exists_common_denominator_of_isIntegral h _ ?_)
  have e : (fun w : NonvanishingLocus₃ h => ∑ y ∈ (hfin w).toFinset, G y) = ∑ j, (fun w => G (t j w)) := by
    funext w
    rw [Finset.sum_apply, himg w, Finset.sum_image (fun i _ j _ hij => hinj w hij)]
  rw [e]
  exact IsIntegral.sum _ (fun j _ => hGi j)

theorem coeff_fibre_prod_mem_localizationAwayFunctions {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) {Y : Type} [TopologicalSpace Y]
    {p : Y → NonvanishingLocus₃ h} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) {d : ℕ}
    (t : Fin d → NonvanishingLocus₃ h → Y) (hinj : ∀ w, Function.Injective (fun j => t j w))
    (himg : ∀ w, (hfin w).toFinset = Finset.univ.image (fun j => t j w))
    (f : Y → ℂ) (hf : Continuous f) (hfi : ∀ j, IsIntegral (localisedFunctionSubalgebra h) (fun w => f (t j w))) (k : ℕ) :
    (fun w : NonvanishingLocus₃ h => (∏ y ∈ (hfin w).toFinset, (X - C (f y))).coeff k) ∈ LocalizationAwayFunctions h := by
  refine regular h hh _ (continuous_coeff_prod_fibre hp hfin _ (fun m => ?_) k) (exists_common_denominator_of_isIntegral h _ ?_)
  · simp only [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  · let Q : (integralClosure (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ))[X] :=
      ∏ j, (X - C (⟨fun w => f (t j w), (mem_integralClosure_iff _ _).2 (hfi j)⟩ :
        integralClosure (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ)))
    have e : (fun w : NonvanishingLocus₃ h => (∏ y ∈ (hfin w).toFinset, (X - C (f y))).coeff k) =
        ((Q.coeff k : integralClosure (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ)) : NonvanishingLocus₃ h → ℂ) := by
      funext w
      let φ : integralClosure (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ) →+* ℂ :=
        (Pi.evalRingHom (fun _ : NonvanishingLocus₃ h => ℂ) w).comp (integralClosure (localisedFunctionSubalgebra h) (NonvanishingLocus₃ h → ℂ)).val.toRingHom
      have hQ : Q.map φ = ∏ y ∈ (hfin w).toFinset, (X - C (f y)) := by
        rw [himg w, Finset.prod_image (fun i _ j _ hij => hinj w hij)]
        simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        rfl
      rw [← hQ, coeff_map]
      rfl
    rw [e]
    exact (mem_integralClosure_iff _ _).1 (Q.coeff k).2

theorem cramer_transpose_mul_adjugate_mulVec {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) (β : Fin d → ℂ) :
    V *ᵥ ((V.transpose * V).adjugate *ᵥ (V.transpose *ᵥ β)) = V.det ^ 2 • β := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul_distrib]
  have e : V * (V.adjugate * V.transpose.adjugate) * V.transpose = (V.det ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.det_transpose, smul_mul_smul_comm, one_mul, sq]
  rw [e]
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul]

end NonPolarizableAndCovers

end
