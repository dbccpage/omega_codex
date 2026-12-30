import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower.M
section
variable {K N : Type} [Field K] [Field N] [Algebra K N] {d : ℕ}
theorem mem_integralElements_iff (t : Fin d → N) (z : N) : z ∈ CoordinateIntegralClosure K t ↔ (MvPolynomial.aeval (R := K) t).toRingHom.IsIntegralElem z := by
  let φ : MvPolynomial (Fin d) K →ₐ[K] Algebra.adjoin K (Set.range t) :=
    (MvPolynomial.aeval t).codRestrict _ fun q => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩
  have hs : Function.Surjective φ.toRingHom := fun ⟨y, hy⟩ => by
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, rfl⟩
  have e : (algebraMap (Algebra.adjoin K (Set.range t)) N).comp φ.toRingHom = (MvPolynomial.aeval (R := K) t).toRingHom := rfl
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨q, rfl, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := φ.toRingHom) (p := P)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hs _) hP
    exact ⟨q, hm, by rw [← e, ← Polynomial.eval₂_map]; exact h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q.map φ.toRingHom, hq.map _, by rw [Polynomial.eval₂_map, e]; exact h⟩
variable {K' N' : Type} [Field K'] [Field N'] [Algebra K' N']
theorem map_mem_integralElements_of_eq (g : K →+* K') (f : N →+* N') (h : ∀ c, f (algebraMap K N c) = algebraMap K' N' (g c)) {t : Fin d → N} {t' : Fin d → N'}
    (ht : ∀ i, f (t i) = t' i) {z : N} (hz : z ∈ CoordinateIntegralClosure K t) : f z ∈ CoordinateIntegralClosure K' t' := by
  obtain ⟨q, hq, e⟩ := (mem_integralElements_iff t z).1 hz
  refine (mem_integralElements_iff t' _).2 ⟨q.map (MvPolynomial.map g), hq.map _, ?_⟩
  have : (MvPolynomial.aeval (R := K') t').toRingHom.comp (MvPolynomial.map g) = f.comp (MvPolynomial.aeval (R := K) t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [h]) fun i => by simp [ht]
  rw [Polynomial.eval₂_map, this, ← Polynomial.hom_eval₂, e, map_zero]
theorem mem_integralElements_of_map_mem [Algebra K N'] (f : N →ₐ[K] N') {t : Fin d → N} {t' : Fin d → N'}
    (ht : ∀ i, f (t i) = t' i) {z : N} (hz : f z ∈ CoordinateIntegralClosure K t') : z ∈ CoordinateIntegralClosure K t := by
  obtain ⟨q, hq, e⟩ := (mem_integralElements_iff t' _).1 hz
  refine (mem_integralElements_iff t _).2 ⟨q, hq, f.toRingHom.injective ?_⟩
  have : (MvPolynomial.aeval (R := K) t').toRingHom = f.toRingHom.comp (MvPolynomial.aeval (R := K) t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [ht]
  rw [Polynomial.hom_eval₂, ← this, map_zero]
  exact e
theorem algHom_mem_algebraicClosure_of_generators [Algebra K N'] {t : Fin d → N} (φ : CoordinateIntegralClosure K t →ₐ[K] N') (h : ∀ i, φ (tA K t i) ∈ algebraicClosure K N') (z : CoordinateIntegralClosure K t) :
    φ z ∈ algebraicClosure K N' := by
  obtain ⟨q, hq, e⟩ := (mem_integralElements_iff t _).1 z.2
  have e1 : Polynomial.eval₂ (MvPolynomial.aeval (R := K) (tA K t)).toRingHom z q = 0 := by
    apply Subtype.val_injective
    have : (MvPolynomial.aeval (R := K) t).toRingHom = (CoordinateIntegralClosure K t).val.toRingHom.comp (MvPolynomial.aeval (R := K) (tA K t)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [tA]
    rw [this] at e
    exact (Polynomial.hom_eval₂ q _ (CoordinateIntegralClosure K t).val.toRingHom z).trans e
  let ψ := (MvPolynomial.aeval (R := K) fun i => (⟨_, h i⟩ : algebraicClosure K N')).toRingHom
  have : φ.toRingHom.comp (MvPolynomial.aeval (R := K) (tA K t)).toRingHom = (algebraMap _ N').comp ψ :=
    MvPolynomial.ringHom_ext (fun c => by simp [ψ]) fun i => by simp [ψ]
  have hi : IsIntegral (algebraicClosure K N') (φ z) := ⟨q.map ψ, hq.map _, by
    rw [Polynomial.eval₂_map, ← this]
    exact (Polynomial.hom_eval₂ q _ φ.toRingHom z).symm.trans (by rw [e1, map_zero])⟩
  exact mem_algebraicClosure_iff.2 (hi.isAlgebraic.restrictScalars K)
theorem isTranscendenceBasis_of_comp_algebraicIndependent [Algebra K N'] (f : N →ₐ[K] N') {t : Fin d → N} (hi : AlgebraicIndependent K (f ∘ t))
    (ha : ∀ z, IsAlgebraic (adjoin K (Set.range (f ∘ t))) (f z)) : IsTranscendenceBasis K t := by
  refine (hi.of_comp f).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩
  have h1 := IntermediateField.isAlgebraic_adjoin_iff.1 (ha z)
  rw [Set.range_comp, ← AlgHom.map_adjoin] at h1
  exact h1.of_ringHom_of_comp_eq (f.subalgebraMap _).toRingHom f.toRingHom (f.subalgebraMap_surjective _) f.toRingHom.injective rfl
theorem exists_countable_relatively_closed_subfield [Algebra.IsAlgebraic K N] (c : Set K) (hc : c.Countable) (A : Set N) (hA : A.Countable) : ∃ K₀ : Subfield K, Countable K₀ ∧ c ⊆ K₀ ∧
    (∀ y : K, IsAlgebraic K₀ y → ∃ z, algebraMap K₀ K z = y) ∧ ∀ a ∈ A, a ∈ algebraicClosure K₀ N := by
  let P : Set K := c ∪ ⋃ a ∈ A, Set.range (minpoly K a).coeff
  have hP : P.Countable := hc.union (hA.biUnion fun a _ => Set.countable_range _)
  let F0 := Subfield.closure P
  let K0 : Subfield K := (algebraicClosure F0 K).toSubfield
  have h1 : Cardinal.mk F0 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max P).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 hP) le_rfl)
  have h0 : P ⊆ K0 := fun y hy => (algebraicClosure F0 K).algebraMap_mem ⟨_, Subfield.subset_closure hy⟩
  refine ⟨K0, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max F0 (algebraicClosure F0 K)).trans (max_le h1 le_rfl)), fun y hy => h0 (Or.inl hy), fun y hy => ?_, fun a ha => ?_⟩
  · have hy' : IsAlgebraic (algebraicClosure F0 K) y := hy
    exact ⟨⟨y, mem_algebraicClosure_iff.2 (hy'.restrictScalars F0)⟩, rfl⟩
  refine mem_algebraicClosure_iff.2 ?_
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap K0 K) (p := minpoly K a)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h0 (Or.inr (Set.mem_biUnion ha ⟨n, rfl⟩))⟩, rfl⟩) (minpoly.monic hi)
  exact ⟨q, hm.ne_zero, by rw [← Polynomial.aeval_map_algebraMap K, hq, minpoly.aeval]⟩
theorem adjoin_image_adjoin_eq_adjoin_image (g : K →+* K') (f : N →+* N') (h : ∀ c, f (algebraMap K N c) = algebraMap K' N' (g c)) (S : Set N) :
    adjoin K' (f '' adjoin K S) = adjoin K' (f '' S) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.image_mono (subset_adjoin _ _)))
  rintro _ ⟨z, hz, rfl⟩
  let E : IntermediateField K N := ((adjoin K' (f '' S)).toSubfield.comap f).toIntermediateField fun c => by
    show f _ ∈ adjoin K' (f '' S)
    rw [h]; exact IntermediateField.algebraMap_mem _ _
  exact (adjoin_le_iff (T := E)).2 (fun y hy => subset_adjoin K' (f '' S) ⟨y, hy, rfl⟩) hz
def restrictActionToSubfield {E : Type} [Group E] (Φ : E →* (N ≃ₐ[K] N)) {K₀ : Subfield K} (N₀ : IntermediateField K₀ N) (h : ∀ z ∈ N₀, ∀ e, Φ e z ∈ N₀) :
    E →* (N₀ ≃ₐ[K₀] N₀) := MonoidHom.mk' (fun e =>
  { toFun z := ⟨Φ e z, h _ z.2 e⟩
    invFun z := ⟨Φ e⁻¹ z, h _ z.2 _⟩
    left_inv z := Subtype.ext (by simp)
    right_inv z := Subtype.ext (by simp)
    map_mul' x y := Subtype.ext (by simp)
    map_add' x y := Subtype.ext (by simp)
    commutes' c := Subtype.ext ((Φ e).commutes c.1) }) fun a b => AlgEquiv.ext fun z => Subtype.ext (by simp)
end
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
