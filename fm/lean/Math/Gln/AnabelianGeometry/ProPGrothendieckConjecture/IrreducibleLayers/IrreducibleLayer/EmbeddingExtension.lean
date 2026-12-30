import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.PrimeOfEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Cardinal NumberField
theorem exists_padicUnits_hom_ker_isOfFinOrder (p : ℕ) [Fact p.Prime] : ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u := by
  obtain ⟨lg, l⟩ := (padic_log_existence p).1
  obtain ⟨f, c, e⟩ := NumberFieldCase₂.exists_continuous_log_hom_padicInt_units l
  refine ⟨f, c, fun u => ⟨fun o => ?_, fun o => (f.isOfFinOrder o).eq_one'⟩⟩
  have := (((padic_log_existence p).2 lg l).2.1 _ ((NumberFieldCase₂.norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units u))).1 (by rw [← e, o, toAdd_one, map_zero])
  exact (Function.Injective.isOfFinOrder_iff (f := (NumberFieldCase₂.padicIntToPadicComplex₆ p).toMonoidHom.comp (Units.coeHom _)) (NumberFieldCase₂.isometry_padicIntToPadicComplex.injective.comp Units.val_injective)).1 this
theorem hp_loc (p : ℕ) [Fact p.Prime] {A : Type} [Field A] [CharZero A] [IsAlgClosure ℚ A] (w : Ideal (𝓞 A)) (m : w.IsMaximal) (o : (p : 𝓞 A) ∈ w) (u : A ≃ₐ[ℚ] A) (h : u ∈ w.inertia (A ≃ₐ[ℚ] A)) :
    ∃ (ι : A →+* PadicAlgCl p) (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), (∀ z, ι (u z) = τ (ι z)) ∧ ∀ y, ‖y‖ ≤ 1 → ‖τ y - y‖ < 1 := by
  obtain ⟨ι, rfl⟩ := exists_primeOfEmbedding_eq p w o
  obtain ⟨τ, e⟩ := exists_galois_lift_of_primeOfEmbedding_eq p ι u.toRingEquiv (by
    ext x
    have t : u • x - x ∈ jsW p ι := h x
    change x ∈ jsW p ι ↔ u • x ∈ jsW p ι
    exact ⟨fun v => by simpa using add_mem t v, fun v => by simpa using sub_mem v t⟩)
  have n : ∀ y, ‖τ y‖ = ‖y‖ := fun y => (spectralNorm_eq_of_equiv τ y).symm
  have U := IsUltrametricDist.norm_add_le_max (S := PadicAlgCl p)
  have I : ∀ a, IsIntegral ℤ a → ‖τ (ι a) - ι a‖ < 1 := fun a i => by
    have t : ‖ι (u a - a)‖ < 1 := h ⟨a, i⟩
    rwa [map_sub, show ι (u a) = _ from e a] at t
  have G : ∀ z s, ‖ι z‖ ≤ 1 → IsIntegral ℤ s → IsIntegral ℤ (z * s) → ¬ ‖ι s‖ < 1 → ‖τ (ι z) - ι z‖ < 1 := fun z s a b c d => by
    refine (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 d)).trans_lt ?_
    rw [← norm_mul, show (τ (ι z) - ι z) * ι s = (τ (ι (z * s)) - ι (z * s)) + -(τ (ι z) * (τ (ι s) - ι s)) by simp only [map_mul]; ring]
    refine (U _ _).trans_lt (max_lt (I _ c) ?_)
    rw [norm_neg, norm_mul, n]
    exact mul_lt_one_of_nonneg_of_lt_one_right a (norm_nonneg _) (I s b)
  refine ⟨ι, τ, e, fun y q => ?_⟩
  obtain ⟨b, ba, bn⟩ := HyperbolicCurves.exists_isAlgebraic_norm_sub_lt₄ y one_pos
  have := IsAlgClosure.isAlgClosed ℚ (K := A)
  obtain ⟨z, rfl⟩ : ∃ z, ι z = b := by
    let _ := ι.toAlgebra
    exact minpoly.mem_range_of_degree_eq_one A b (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible (ba.tower_top A).isIntegral))
  have zo : ‖ι z‖ ≤ 1 := by
    rw [show ι z = y + -(y - ι z) by ring]
    exact (U _ _).trans (max_le q (by rw [norm_neg]; exact bn.le))
  have zi : ‖τ (ι z) - ι z‖ < 1 := by
    obtain ⟨a, s, ha, hs, hn, k | k⟩ := exists_isIntegral_mul_eq_of_isAlgebraic_embedding p ι (IsAlgClosure.isAlgebraic.isAlgebraic z)
    · refine G z a zo ha (k ▸ hs) fun t => hn ?_
      rw [← k, map_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right zo (norm_nonneg _) t
    · exact G z s zo hs (k ▸ ha) hn
  rw [show τ y - y = τ (y - ι z) + ((τ (ι z) - ι z) + -(y - ι z)) by rw [map_sub]; ring]
  exact (U _ _).trans_lt (max_lt ((n _).trans_lt bn) ((U _ _).trans_lt (max_lt zi (by rwa [norm_neg]))))
theorem hp_pow {p : ℕ} [Fact p.Prime] {τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (h : ∀ y, ‖y‖ ≤ 1 → ‖τ y - y‖ < 1) (n : ℕ) (y) (o : ‖y‖ ≤ 1) : ‖(τ ^ n) y - y‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((τ ^ n) y)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h _ ((spectralNorm_eq_of_equiv (τ ^ n) y).symm.trans_le o)) ih)
theorem hp_ext {A I Ω C : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Field Ω] [CharZero Ω] [Algebra A Ω] [Field C] [CharZero C] [IsAlgClosed C] {u : I → Ω} (b : IsTranscendenceBasis ℚ u) {v : I → C} (i : AlgebraicIndependent ℚ v)
    (e : A →+* C) : ∃ ι : Ω →+* C, (∀ z, ι (algebraMap A Ω z) = e z) ∧ ∀ t, ι (u t) = v t := by
  let _ := e.toAlgebra
  have hu := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ A).1 b
  have hv := i.extendScalars A
  let j : Algebra.adjoin A (Set.range u) →ₐ[A] C := (MvPolynomial.aeval v).comp hu.1.aevalEquiv.symm.toAlgHom
  let _ := j.toRingHom.toAlgebra
  have : FaithfulSMul (Algebra.adjoin A (Set.range u)) C := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ h => hu.1.aevalEquiv.symm.injective (hv h)
  have := hu.isAlgebraic
  let θ : Ω →ₐ[Algebra.adjoin A (Set.range u)] C := IsAlgClosed.lift
  refine ⟨θ, fun z => (θ.commutes (algebraMap _ _ z)).trans (j.commutes z), fun t => ?_⟩
  have := θ.commutes (hu.1.aevalEquiv (.X t))
  rw [hu.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X] at this
  exact this.trans ((congrArg (MvPolynomial.aeval v) (hu.1.aevalEquiv.symm_apply_apply _)).trans (MvPolynomial.aeval_X _ _))
theorem hp_fin {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharZero K] {T : Set K} [FiniteDimensional (adjoin ℚ T) K] (j : K →+* PadicAlgCl p) (h : ∀ t ∈ T, ∃ x : ℚ_[p], algebraMap _ _ x = j t) :
    FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range j)) := by
  obtain ⟨s, e⟩ := Module.Finite.fg_top (R := adjoin ℚ T) (M := K)
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (j '' s)) := finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have l : adjoin ℚ T ≤ ((adjoin ℚ_[p] (j '' s)).restrictScalars ℚ).comap j.toRatAlgHom := adjoin_le_iff.2 fun t m => (h t m).elim fun x k => (k ▸ _root_.algebraMap_mem _ x : j t ∈ adjoin ℚ_[p] (j '' s))
  have l2 : adjoin ℚ_[p] (Set.range j) ≤ adjoin ℚ_[p] (j '' s) := adjoin_le_iff.2 (by
    rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction (p := fun x _ => j x ∈ adjoin ℚ_[p] (j '' s)) (fun y m => subset_adjoin _ _ ⟨y, m, rfl⟩) (by simp) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
      (fun c y _ a => ?_) (e.ge (Submodule.mem_top (x := x)))
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (l c.2) a)
  exact .of_injective (inclusion l2).toLinearMap (inclusion_injective l2)
theorem hp_idx {A K Ω : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra A Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] {T : Set K} [FiniteDimensional (adjoin ℚ T) K]
    (b : IsTranscendenceBasis ℚ (algebraMap K Ω ∘ ((↑) : T → K))) (r : (Ω ≃ₐ[K] Ω) →* (A ≃ₐ[ℚ] A)) (hr : ∀ g z, algebraMap A Ω (r g z) = g (algebraMap A Ω z)) : r.range.FiniteIndex := by
  have : Algebra.IsAlgebraic (adjoin ℚ T) Ω := .trans _ K Ω
  have k : ∀ σ : A ≃ₐ[ℚ] A, ∃ s : Ω ≃ₐ[adjoin ℚ T] Ω, ∀ z, s (algebraMap A Ω z) = algebraMap A Ω (σ z) := fun σ => by
    obtain ⟨ι, a, c⟩ := hp_ext b b.1 ((algebraMap _ Ω).comp σ.toRingEquiv.toRingHom)
    have := adjoin_algHom_ext ℚ (φ₁ := ι.toRatAlgHom.comp (IsScalarTower.toAlgHom ℚ (adjoin ℚ T) Ω)) (φ₂ := IsScalarTower.toAlgHom ℚ (adjoin ℚ T) Ω) fun x m => c ⟨x, m⟩
    let s : Ω →ₐ[adjoin ℚ T] Ω := ⟨ι, DFunLike.congr_fun this⟩
    exact ⟨.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s), a⟩
  choose s hs using k
  have : Finite (_ ⧸ r.range) := .of_injective (fun q => (s q.out).toAlgHom.comp (IsScalarTower.toAlgHom (adjoin ℚ T) K Ω)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨.ofRingEquiv (f := ((s q.out)⁻¹ * s q'.out).toRingEquiv) fun x => (s q.out).symm_apply_eq.2 (DFunLike.congr_fun e x).symm, AlgEquiv.ext fun z => (algebraMap A Ω).injective ?_⟩
    rw [hr]
    refine (s q.out).symm_apply_eq.2 ((hs _ _).trans ?_)
    rw [hs]
    simp
  exact Subgroup.finiteIndex_of_finite_quotient
theorem hp_of (ab : CharacterFiniteOrderOverAlgebraic) : RamifiedPlaceExists := by
  intro p _ K Ω _ _ _ _ _ _ ψ p2 c P g₀ n₀
  replace ab := ab p K Ω ψ p2 c P
  obtain ⟨-, T, i, f⟩ := P
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsGalois K Ω := {}
  obtain ⟨A, _, _, _, _, sA⟩ : ∃ (A : Type) (_ : Field A) (_ : CharZero A) (_ : Algebra A Ω) (_ : IsAlgClosure ℚ A), ∀ z, IsAlgebraic ℚ z → ∃ y, algebraMap A Ω y = z :=
    ⟨algebraicClosure ℚ Ω, _, inferInstance, inferInstance, algebraicClosure.isAlgClosure ℚ Ω, fun z a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩
  have : Algebra.IsAlgebraic ℚ A := IsAlgClosure.isAlgebraic
  have b : IsTranscendenceBasis ℚ (algebraMap K Ω ∘ ((↑) : T → K)) :=
    (i.isTranscendenceBasis_iff_isAlgebraic.2 (by rw [Subtype.range_coe]; exact isAlgebraic_adjoin_iff_top.1 inferInstance)).algebraMap_comp
  obtain ⟨r, hr⟩ : ∃ r : (Ω ≃ₐ[K] Ω) →* (A ≃ₐ[ℚ] A), ∀ g z, algebraMap A Ω (r g z) = g (algebraMap A Ω z) :=
    ⟨(AlgEquiv.restrictNormalHom A).comp (AlgEquiv.restrictScalarsHom ℚ), fun g z => (g.restrictScalars ℚ).restrictNormal_commutes A z⟩
  have cr : Continuous r := MarkedExtensions₂.B.kf_cont r fun z => by
    simp only [← (algebraMap A Ω).injective.eq_iff, hr]
    exact stabilizer_isOpen_of_isIntegral (K := K) (algebraMap A Ω z)
  have := hp_idx b r hr
  obtain ⟨l, cl, hl⟩ := exists_padicUnits_hom_ker_isOfFinOrder p
  obtain ⟨q, cq, hq⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift r.rangeRestrict (l.comp ψ.toMonoidHom) (cr.subtype_mk _) r.rangeRestrict_surjective (cl.comp ψ.continuous) fun g e =>
    (hl _).2 (ab g fun z a => by
      obtain ⟨y, rfl⟩ := sA z a
      rw [← hr, show r g = 1 from congrArg Subtype.val e]; rfl)
  have := mt ((places_lemma_one_holds p ℚ A).2.2 ⟨r.range, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isCompact_range cr).isClosed⟩ q cq) fun e => n₀ ((hl _).1 ((hq g₀).symm.trans (DFunLike.congr_fun e _)))
  push Not at this
  obtain ⟨w, u, m, n⟩ := this
  obtain ⟨e, τ, e1, e2⟩ := hp_loc p w.1 w.2.1 w.2.2 u m
  obtain ⟨φ, iφ, -⟩ := MarkedExtensions₂.M.exists_injective_ringHom_padicInt_toZMod_eq_eval p (ι := T) ((mk_subtype_le T).trans c) 0
  let j : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have iv : AlgebraicIndependent ℤ fun t => j (φ (.X t)) := fun x y h => by
    have := DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval fun t => j (φ (.X t))).toRingHom) (g := j.comp φ) (by simp) (by simp))
    exact iφ (Subtype.val_injective ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ((this x).symm.trans (h.trans (this y)))))
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨ι, i1, i2⟩ := hp_ext b (iv.extendScalars ℚ) e
  have fd := hp_fin (T := T) (ι.comp (algebraMap K Ω)) fun t m => ⟨_, (i2 ⟨t, m⟩).symm⟩
  have := Subgroup.quotient_finite_of_isOpen _ (adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K Ω)))).fixingSubgroup_isOpen
  obtain ⟨k, k0, -, km⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := (adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K Ω)))).fixingSubgroup)) τ
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  let σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := .ofRingEquiv (f := (τ ^ k).toRingEquiv) fun x => (mem_fixingSubgroup_iff _ _).1 km _ (subset_adjoin _ _ ⟨x, rfl⟩)
  have hg : ∀ y, ι (σ.restrictNormal Ω y) = (τ ^ k) (ι y) := σ.restrictNormal_commutes Ω
  have ek : ∀ (k : ℕ) z, e ((u.1 ^ k) z) = (τ ^ k) (e z) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro z; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, e1]
  refine ⟨ι, σ.restrictNormal Ω, fd, fun y o => hg y ▸ hp_pow e2 k _ o, fun o => n ?_⟩
  have : r.rangeRestrict (σ.restrictNormal Ω) = (show r.range from u) ^ k := Subtype.ext (AlgEquiv.ext fun z => e.injective (((i1 _).symm.trans (congrArg ι (hr _ z))).trans (by rw [hg, i1]; exact (ek k z).symm)))
  have t := (hq _).trans ((hl _).2 o)
  rw [this, map_pow] at t
  exact (pow_eq_one_iff_left k0.ne').1 t
end ProPGrothendieck.IR.SingleIrreducibleLayer
