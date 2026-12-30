module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Normalisation

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial

variable {τ : Type*}

private noncomputable def weightedLift (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma weightedLift_monomial (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    weightedLift W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [weightedLift, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma coeff_weightedLift (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (weightedLift W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [weightedLift_monomial, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma weightedLift_of_isWeightedHomogeneous (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    weightedLift W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [coeff_weightedLift, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma eval_one_weightedLift (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (weightedLift W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (weightedLift W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [weightedLift]) (fun i => by simp [weightedLift])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev toFraction :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma toFraction_eq_zero_iff (P : MvPolynomial σ ℚ) : toFraction 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def quotientTwist :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (toFraction 𝔭)).comp (weightedLift w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, coeff_weightedLift,
        (toFraction_eq_zero_iff 𝔭 _).mpr (hhom P hP m)]

private lemma quotientTwist_mk (P : MvPolynomial σ ℚ) :
    quotientTwist w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (weightedLift w P).map (toFraction 𝔭) :=
  rfl

private lemma quotientTwist_injective : Function.Injective (quotientTwist w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [quotientTwist_mk, Polynomial.eval_map, Polynomial.eval₂_at_one, eval_one_weightedLift,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((toFraction_eq_zero_iff 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def fractionTwist : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotientTwist w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (quotientTwist_injective w 𝔭 hhom))

private lemma fractionTwist_algebraMap (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    fractionTwist w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (quotientTwist w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma fractionTwist_of_isWeightedHomogeneous {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    fractionTwist w 𝔭 hhom (toFraction 𝔭 F) =
      algebraMap _ _ (Polynomial.C (toFraction 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, fractionTwist_algebraMap, quotientTwist_mk,
    weightedLift_of_isWeightedHomogeneous w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma weight_le_of_isIntegral
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hh𝔭 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (toFraction 𝔭 s / toFraction 𝔭 h))
    (hs𝔭 : toFraction 𝔭 s ≠ 0) : d ≤ m := by
  set G := fractionTwist w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (quotientTwist w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (fractionTwist_algebraMap w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have hh0 : toFraction 𝔭 h ≠ 0 := fun h0 => hh𝔭 ((toFraction_eq_zero_iff 𝔭 h).mp h0)
  have hd0 : Polynomial.C (toFraction 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hh0) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom hs,
    fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (toFraction 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (toFraction 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact hs𝔭 this

private lemma fractionTwist_div
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hh𝔭 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (toFraction 𝔭 s / toFraction 𝔭 h)) :
    fractionTwist w 𝔭 hhom (toFraction 𝔭 s / toFraction 𝔭 h) = algebraMap _ _
      (Polynomial.C (toFraction 𝔭 s / toFraction 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases hs𝔭 : toFraction 𝔭 s = 0
  · simp [hs𝔭]
  have hh0 : toFraction 𝔭 h ≠ 0 := fun h0 => hh𝔭 ((toFraction_eq_zero_iff 𝔭 h).mp h0)
  have hd0 : Polynomial.C (toFraction 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hh0) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom hs,
    fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ hh0, ← pow_add,
    Nat.sub_add_cancel (weight_le_of_isIntegral hhom hs hh hh𝔭 hint hs𝔭)]

end Weights

private lemma component_mem_ker {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (weightedLift W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have hGP := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at hGP
  have : (weightedLift W P).map f = 0 := hι (by rw [← hGP, map_zero])
  rw [← coeff_weightedLift, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (piece : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def presentation : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) piece)

private lemma presentation_rename_inl (P : MvPolynomial σ ℚ) :
    presentation 𝔭 piece (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, presentation, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [presentation, eval₂Hom_X', Sum.elim_inl]

private lemma coe_presentation_C (a : ℚ) :
    (presentation 𝔭 piece (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = toFraction 𝔭 (C a) := by
  rw [← rename_C Sum.inl, presentation_rename_inl, Subalgebra.coe_algebraMap]
  rfl

private lemma coe_presentation_inl (i : σ) :
    (presentation 𝔭 piece (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      toFraction 𝔭 (X i) := by
  rw [← rename_X Sum.inl, presentation_rename_inl, Subalgebra.coe_algebraMap]
  rfl

private lemma presentation_inr (y : η) : presentation 𝔭 piece (X (Sum.inr y)) = piece y := by
  simp only [presentation, eval₂Hom_X', Sum.elim_inr]

private lemma comap_ker_presentation :
    (RingHom.ker (presentation 𝔭 piece)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, presentation_rename_inl, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact toFraction_eq_zero_iff 𝔭 P

private lemma integral_mem_ker_presentation (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (presentation 𝔭 piece) := by
  obtain ⟨p, hpm, hpe⟩ := (piece y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) hpm
  refine ⟨q, hqm, ?_⟩
  have hcomp : (presentation 𝔭 piece).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (presentation_rename_inl 𝔭 piece)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    presentation_inr, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma fraction_mem_ker_presentation [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (piece y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = toFraction 𝔭 P / toFraction 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (presentation 𝔭 piece) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, presentation_inr,
    presentation_rename_inl, presentation_rename_inl, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((toFraction_eq_zero_iff 𝔭 Q).mp h0))

private lemma presentation_surjective {gens : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (hgens : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (gens : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ gens, g ∈ (presentation 𝔭 piece).range) :
    Function.Surjective (presentation 𝔭 piece) := by
  intro x
  have hx := hgens ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, presentation_rename_inl, Algebra.smul_def]⟩

private lemma component_mem_ker_presentation [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (htwist : ∀ y, fractionTwist w 𝔭 hhom (piece y) = algebraMap _ _
      (Polynomial.C (piece y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (presentation 𝔭 piece)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (presentation 𝔭 piece) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (presentation 𝔭 piece)
  have hG : (fractionTwist w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (weightedLift (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weightedLift_of_isWeightedHomogeneous _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [coe_presentation_C,
        fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weightedLift_of_isWeightedHomogeneous _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [coe_presentation_inl,
          fractionTwist_of_isWeightedHomogeneous w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [presentation_inr, htwist, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact component_mem_ker _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem graded_normalisation_of_holds : GradedNormalisationOf := by
  intro hfin hfrac σ _ w 𝔭 h𝔭 hhom
  obtain ⟨hmod, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨gens, hgens⟩ := hmod.fg_top
  choose h d hh hh𝔭 T s hs hsum hint using fun g : gens => hfrac σ w 𝔭 hhom (g : _) g.1.2
  let piece (y : Σ g : gens, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨toFraction 𝔭 (s y.1 y.2) / toFraction 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (presentation 𝔭 piece) := by
    refine presentation_surjective 𝔭 piece hgens fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [presentation_inr, piece]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : gens, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (presentation 𝔭 piece), RingHom.ker_isPrime _, comap_ker_presentation 𝔭 piece,
    fun P hP m => component_mem_ker_presentation 𝔭 piece w _ hhom
      (fun y => fractionTwist_div hhom (hs y.1 y.2) (hh y.1) (hh𝔭 y.1) (hint y.1 y.2 y.2.2)) hP m,
    integral_mem_ker_presentation 𝔭 piece,
    fun y => ⟨s y.1 y.2, h y.1, hh𝔭 y.1, fraction_mem_ker_presentation 𝔭 piece (hh𝔭 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end AbcNumberFields.ThetaHeights.Ring
