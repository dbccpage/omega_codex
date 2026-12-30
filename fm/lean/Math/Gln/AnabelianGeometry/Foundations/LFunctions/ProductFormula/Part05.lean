import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.KroneckerEigenvalues
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompactMatrixGroups.MaximalDeterminant
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.FiniteImageExtension
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart05
open HE HR KroneckerEigenvalues LeadingCoefficient BrauerInductionTensorProduct EulerProducts₂
variable {l p d d' : ℕ} [Fact l.Prime] {ka K R R' : Type} [Field ka] [Field K] [Algebra ka K] [CommRing R] [CommRing R'] {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
theorem un {x : PadicAlgClosureIntegers₅ l} (h : ‖(x : PadicAlgClosure₃ l)‖ = 1) : IsUnit x :=
  IsUnit.of_mul_eq_one ⟨(x : PadicAlgClosure₃ l)⁻¹, MaximalDeterminant.int (by simp [h])⟩ (Subtype.ext (mul_inv_cancel₀ fun e => by simp [e] at h))
theorem nl : ‖(l : PadicAlgClosure₃ l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgClosure₃ l)), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem l0 : (l : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem eqj {j : ℕ} {x y : PadicAlgClosureIntegers₅ l} : algebraMap _ (IntegersModPrimePower l j) x = algebraMap _ _ y ↔ ‖(x : PadicAlgClosure₃ l) - y‖ ≤ ‖(l : PadicAlgClosure₃ l)‖ ^ (j + 1) := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have := pow_ne_zero (j + 1) (l0 (l := l))
  refine ⟨fun ⟨c, e⟩ => ?_, fun h => ⟨⟨(x - y) / l ^ (j + 1), MaximalDeterminant.int ?_⟩, Subtype.ext ?_⟩⟩
  · have := congrArg (fun x : PadicAlgClosureIntegers₅ l => ‖(x : PadicAlgClosure₃ l)‖) e
    push_cast at this
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (FiniteImageExtension.ob c)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · push_cast; field_simp
theorem lj (j : ℕ) : IsLocalRing (IntegersModPrimePower l j) := by
  have : IsLocalRing (PadicAlgClosureIntegers₅ l) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases (FiniteImageExtension.ob a).eq_or_lt with h | h
    · exact .inl (un h)
    refine .inr (un ((FiniteImageExtension.ob _).antisymm (not_lt.1 fun h' => ?_)))
    have := IsUltrametricDist.norm_add_le_max ((1 - a : PadicAlgClosureIntegers₅ l) : PadicAlgClosure₃ l) a
    exact (this.trans_lt (max_lt h' h)).ne (by simp)
  have : Nontrivial (IntegersModPrimePower l j) := ⟨_, _, fun e => (pow_lt_one₀ (norm_nonneg _) nl j.succ_ne_zero).not_ge (by simpa using (eqj (x := 1) (y := 0)).1 e)⟩
  exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
theorem lim {x y : PadicAlgClosureIntegers₅ l} (h : ∀ j, algebraMap _ (IntegersModPrimePower l j) x = algebraMap _ _ y) : x = y := by
  by_contra e
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 fun z => e (Subtype.ext z))) (nl (l := l))
  exact hj.not_ge ((eqj.1 (h j)).trans (pow_le_pow_of_le_one (norm_nonneg _) nl.le j.le_succ))
def mp (φ : R →+* R') (f : MatrixValuedFunction (GK K) R d) : MatrixValuedFunction (GK K) R' d := fun g => (f g).map φ
theorem cpm {ι : Type} [Fintype ι] [DecidableEq ι] (φ : R →+* R') (A : Matrix ι ι R) : (A.map φ).charpolyRev = A.charpolyRev.map φ := by
  unfold Matrix.charpolyRev
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1; ext1 i j; by_cases h : i = j <;> simp [h]
theorem k1m (φ : R →+* R') (f : MatrixValuedFunction (GK K) R d) : k1 (mp φ f) = fun g => (k1 f g).map φ := funext fun _ => cpm _ _
theorem k2m (φ : R →+* R') (f : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R d') : k2 (mp φ f) (mp φ W) = fun g => (k2 f W g).map φ := funext fun g => by
  rw [k2, k2, ← cpm]; congr 1; ext i j; simp [mp]
theorem k1t (f : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R d') : k1 (ProductFormulaTraceTheory.tn f W) = k2 f W := funext fun g => by
  unfold k1 k2 Matrix.charpolyRev
  rw [← Matrix.det_reindex_self finProdFinEquiv]
  congr 1; ext1 i j; simp [ProductFormulaTraceTheory.tn, Matrix.one_apply, -finProdFinEquiv_symm_apply]
theorem hmm (φ : R →+* R') {f : MatrixValuedFunction (GK K) R d} (h : IsMultiplicativeOn₄ H f) : IsMultiplicativeOn₄ H (mp φ f) :=
  ⟨by simp [mp, h.1], fun a ha b hb => by simp only [mp, h.2 a ha b hb, Matrix.map_mul]⟩
theorem m1 {f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d} {g} (h : rd (PadicAlgClosure₃ l) f g = 1) : f g = 1 :=
  Matrix.map_injective (f := algebraMap _ (PadicAlgClosure₃ l)) Subtype.val_injective (h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
theorem hmi {f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d} (h : IsMultiplicativeOn₄ H (rd (PadicAlgClosure₃ l) f)) : IsMultiplicativeOn₄ H f :=
  ⟨m1 h.1, fun a ha b hb => Matrix.map_injective (f := algebraMap _ (PadicAlgClosure₃ l)) Subtype.val_injective ((h.2 a ha b hb).trans Matrix.map_mul.symm)⟩
theorem cf1 {f : MatrixValuedFunction (GK K) R d} (h : IsMultiplicativeOn₄ H f) (h1 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → f g = 1) : IsNormalizedPolynomialClassFunction H Z (k1 f) := by
  have := cf_k2_of_trivial_on_iz h (FiniteQuotientRepresentations.hm_o1_one H) h1 fun _ _ _ => o1_one.2 rfl
  rwa [k2_o1, show sc 1 f = f from funext fun g => one_smul _ _] at this
theorem divisor_value_map_ringHom (φ : R →+* R') {W : MatrixValuedFunction (GK K) R d} (h : W 1 = 1) {c : ClosureValuationSubring K → ℤ} (hc : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite) : dv p H (mp φ W) c = φ (dv p H W c) := by
  refine Eq.trans (finprod_congr fun o => (φ.map_det _).symm) (φ.toMonoidHom.map_finprod (hc.subset fun o ho e => ho ?_)).symm
  simp [e, h]
section
variable (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (φ : R →+* R') {κ : GK K → R[X]} {P Q : R[X]}
include hB hH
theorem eum (n : ℕ) : P.map φ * (∏ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out < n), expand R' (dg p H o.out) ((κ (fr p H o.out)⁻¹).map φ)) - Q.map φ =
    (P * (∏ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out < n), expand R (dg p H o.out) (κ (fr p H o.out)⁻¹)) - Q).map φ := by
  have F := fin hB hH Z n
  show _ * (∏ᶠ o ∈ {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out < n}, _) - _ = Polynomial.map φ (_ * (∏ᶠ o ∈ {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out < n}, _) - _)
  simp only [finprod_mem_eq_finite_toFinset_prod _ F, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod, map_expand]
theorem isLFunctionQuotient_of_map_injective (i : Function.Injective φ) (h : IsLFunctionQuotient p H Z (fun g => (κ g).map φ) (P.map φ) (Q.map φ)) : IsLFunctionQuotient p H Z κ P Q :=
  ⟨i (by simpa using h.1), fun n => (map_dvd_map φ i (monic_X_pow n)).1 (by rw [← eum hB hH]; simpa using h.2 n)⟩
theorem topTerm_map_ringHom [Nontrivial R'] {n t} (h : HasLFunctionTopTerm p H Z κ n t) : HasLFunctionTopTerm p H Z (fun g => (κ g).map φ) n (φ t) := by
  obtain ⟨P, Q, h, a, b, c, e⟩ := h
  have a' := (a.map φ).ne_zero
  have b' := (b.map φ).ne_zero
  refine ⟨P.map φ, Q.map φ, ⟨by simp [h.1], fun n => by rw [eum hB hH]; simpa using Polynomial.map_dvd φ (h.2 n)⟩, ?_⟩
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ a', leadingCoeff_map_of_leadingCoeff_ne_zero _ b', natDegree_map_of_leadingCoeff_ne_zero _ a',
    natDegree_map_of_leadingCoeff_ne_zero _ b']
  exact ⟨a.map φ, b.map φ, c, by rw [e, map_mul]⟩
theorem topTermTwistingFormula_map [Nontrivial R'] {f : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R d'} (h1 : W 1 = 1) {c : ClosureValuationSubring K → ℤ} (hc : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite) (h : TopTermTwistingFormula p H Z f W c) :
    TopTermTwistingFormula p H Z (mp φ f) (mp φ W) c := by
  obtain ⟨n, t, a, b⟩ := h
  exact ⟨n, φ t, k1m φ f ▸ topTerm_map_ringHom hB hH φ a, by rw [k2m, divisor_value_map_ringHom φ h1 hc, ← map_pow, ← map_mul]; exact topTerm_map_ringHom hB hH φ b⟩
end
set_option synthInstance.maxSize 640 in
theorem tmp (B : Multiset (PadicAlgClosure₃ l)) (h : 0 ∉ B) : Tm (pp B) B.card ((-1) ^ B.card * B.prod) := by
  induction B using Multiset.induction_on with
  | empty => simpa [pp] using RankOneTwistsPart01.tm0
  | cons a B ih =>
    rw [Multiset.mem_cons, not_or] at h
    convert (RankOneTwistsPart01.tm1 1 le_rfl a (Ne.symm h.1)).mul (ih h.2) using 1
    · simp [pp]
    · simp [add_comm]
    · simp; ring
theorem exists_integral_topTerm_eq_neg_one_pow_mul_prod (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) {κ : GK K → (PadicAlgClosureIntegers₅ l)[X]} {B : Multiset (PadicAlgClosure₃ l)} (h : ∀ b ∈ B + 0, ‖b‖ = 1)
    (L : IsLFunctionQuotient p H Z (fun g => (κ g).map (algebraMap _ _)) (pp B) (pp 0)) : ∃ t : PadicAlgClosureIntegers₅ l, (t : PadicAlgClosure₃ l) = (-1) ^ B.card * B.prod ∧ HasLFunctionTopTerm p H Z κ B.card t := by
  rw [add_zero] at h
  have T := tmp B fun e => by simpa using h 0 e
  have i : Function.Injective (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l)) := Subtype.val_injective
  obtain ⟨P, e⟩ : pp B ∈ (mapRingHom (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l))).range := multiset_prod_mem _ fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨1 - C ⟨b, MaximalDeterminant.int (h b hb).le⟩ * X, by simp⟩
  rw [← e, coe_mapRingHom] at T L
  have t := (leadingCoeff_map_of_injective i P).symm.trans T.2.1
  refine ⟨_, t, P, 1, isLFunctionQuotient_of_map_injective hB hH _ i (by simpa [pp] using L), un (Eq.trans (congrArg norm t) ?_), by simp, ?_, by simp⟩
  · simpa using Multiset.prod_induction (‖·‖ = 1) B (fun a b ha hb => by rw [norm_mul, ha, hb, one_mul]) norm_one h
  · simp [← T.1, natDegree_map_eq_of_injective i]
theorem isOpenKernelRepresentation_mod_primePower (hH : IsOpenGaloisSubgroup₂ H) {f : MatrixValuedFunction (GK K) (PadicAlgClosureIntegers₅ l) d} (h : IsEllAdicRepUnramifiedOff H Z (rd (PadicAlgClosure₃ l) f)) (j : ℕ) : IsOpenKernelRepresentation H (InertiaOff₂ Z) (rd (IntegersModPrimePower l j) f) := by
  refine ⟨hmm _ (hmi h.1), ?_, fun g a b => by simp [rd, m1 (h.2.2.2 g a b)]⟩
  convert h.2.1.isOpen_inter_preimage hH (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    (IsUltrametricDist.isOpen_closedBall (((1 : Matrix _ _ (PadicAlgClosureIntegers₅ l)) a b : PadicAlgClosureIntegers₅ l) : PadicAlgClosure₃ l) (pow_ne_zero (j + 1) (norm_ne_zero_iff.2 (l0 (l := l))))).preimage
      (continuous_apply_apply a b)) using 1
  ext g
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, mem_closedBall_iff_norm, Set.mem_setOf_eq, SetLike.mem_coe]
  rw [← Matrix.map_one (algebraMap (PadicAlgClosureIntegers₅ l) (IntegersModPrimePower l j)) (map_zero _) (map_one _), ← Matrix.ext_iff]
  exact and_congr_right fun _ => forall_congr' fun a => ⟨fun h => Set.mem_iInter.2 fun b => mem_closedBall_iff_norm.2 (eqj.1 (h b)),
    fun h b => eqj.2 (mem_closedBall_iff_norm.1 (Set.mem_preimage.1 (Set.mem_iInter.1 h b)))⟩
theorem rc2 {e e' : ℕ} {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {f' : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) e} {F : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) e'} (h : IsEllAdicRepUnramifiedOff H Z f) (h' : IsEllAdicRepUnramifiedOff H Z f') (a : IsMultiplicativeOn₄ H F)
    (Φ) (c : Continuous Φ) (hF : ∀ g, F g = Φ (f g, f' g))
    (b : ∀ (E : IntermediateField ℚ_[l] (PadicAlgClosure₃ l)) g, (∀ i j, f g i j ∈ E) → (∀ i j, f' g i j ∈ E) → ∀ i j, F g i j ∈ E) : IsEllAdicRepUnramifiedOff H Z F := by
  obtain ⟨E, _, e⟩ := h.2.2.1
  obtain ⟨E', _, e'⟩ := h'.2.2.1
  refine ⟨a, funext hF ▸ c.comp_continuousOn (h.2.1.prodMk h'.2.1), ⟨E ⊔ E', inferInstance, fun g hg => b _ g (fun i j => le_sup_left (a := E) (e g hg i j))
    fun i j => le_sup_right (a := E) (e' g hg i j)⟩, fun g x y => ?_⟩
  rw [← a.1, hF, hF, h.2.2.2 g x y, h'.2.2.2 g x y, h.1.1, h'.1.1]
theorem isEllAdicRepUnramifiedOff_tensor {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {f' : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d'} (h : IsEllAdicRepUnramifiedOff H Z f) (h' : IsEllAdicRepUnramifiedOff H Z f') : IsEllAdicRepUnramifiedOff H Z (ProductFormulaTraceTheory.tn f f') :=
  rc2 h h' ⟨by simp [ProductFormulaTraceTheory.tn, h.1.1, h'.1.1], fun a ha b hb => by
      simp only [ProductFormulaTraceTheory.tn, h.1.2 a ha b hb, h'.1.2 a ha b hb, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]⟩
    (fun x => Matrix.reindex finProdFinEquiv finProdFinEquiv (x.1 ⊗ₖ x.2))
    (continuous_matrix fun _ _ => (continuous_fst.matrix_elem _ _).mul (continuous_snd.matrix_elem _ _)) (fun _ => rfl) fun E _ a b _ _ => E.mul_mem (a _ _) (b _ _)
theorem p3 : ProductFormulaInductionImplication := by
  intro _ h2 hp l p _ ka K _ _ _ hB
  refine ⟨lj, fun H Z d σ hH hσ => ⟨isOpenKernelRepresentation_mod_primePower hH hσ, fun d' W c B B' hW hc a b hF => ?_⟩⟩
  obtain ⟨t, t1, t2⟩ := exists_integral_topTerm_eq_neg_one_pow_mul_prod (κ := k1 σ) hB hH a.1 (by rw [← k1m]; exact hp l p ka K hB H Z _ _ hH hσ _ _ a)
  obtain ⟨t', t1', t2'⟩ := exists_integral_topTerm_eq_neg_one_pow_mul_prod (κ := k2 σ W) hB hH b.1 (by rw [← k2m, ← k1t]; exact hp l p ka K hB H Z _ _ hH (isEllAdicRepUnramifiedOff_tensor hσ hW) _ _ b)
  have e : ∀ j, (B'.card : ℤ) = d' * B.card ∧ algebraMap _ (IntegersModPrimePower l j) t' = algebraMap _ _ (t ^ d' * dv p H W c) := fun j => by
    have := lj (l := l) j
    obtain ⟨n, u, a, b⟩ := hF j
    have s := isOpenKernelRepresentation_mod_primePower hH hσ j
    have w := isOpenKernelRepresentation_mod_primePower hH hW j
    have c1 := cf1 s.1 s.2.2
    have c2 := cf_k2_of_trivial_on_iz s.1 w.1 s.2.2 w.2.2
    have x := topTerm_map_ringHom hB hH (algebraMap _ (IntegersModPrimePower l j)) t2
    have y := topTerm_map_ringHom hB hH (algebraMap _ (IntegersModPrimePower l j)) t2'
    rw [← k1m] at x
    rw [← k2m] at y
    obtain ⟨rfl, rfl⟩ := ((h2 l p ka K hB _ H Z _ _ hH).1 _ _ _ _ c1 c1 a).1 x
    rw [map_mul, map_pow, ← divisor_value_map_ringHom _ (m1 hW.1.1) hc]
    exact ((h2 l p ka K hB _ H Z _ _ hH).1 _ _ _ _ c2 c2 b).1 y
  have e1 : B'.card = d' * B.card := by exact_mod_cast (e 0).1
  refine ⟨e1, mul_left_cancel₀ (pow_ne_zero B'.card (neg_ne_zero.2 one_ne_zero)) ?_⟩
  rw [← t1', lim fun j => (e j).2, e1, pow_mul', ← mul_assoc, ← mul_pow, ← t1]
  exact congrArg ((t : PadicAlgClosure₃ l) ^ d' * ·) (divisor_value_map_ringHom (algebraMap _ (PadicAlgClosure₃ l)) (m1 hW.1.1) hc).symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart05
