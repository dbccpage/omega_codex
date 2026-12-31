import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Steinitz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Specialise
open ProP.Count

variable {G G' : Set ℂ} {c : ℂ} {ψ : ℂ → ℂ}

theorem mem_hull_of_mem_adjoin (h : c ∈ Algebra.adjoin ℚ G) : c ∈ hull G :=
  isIntegral_algebraMap (x := (⟨c, h⟩ : Algebra.adjoin ℚ G))

theorem subset_hull (h : c ∈ G) : c ∈ hull G := mem_hull_of_mem_adjoin (Algebra.subset_adjoin h)

theorem mem_hull_of_isAlgebraic (h : IsAlgebraic ℚ c) : c ∈ hull G :=
  h.isIntegral.tower_top (A := Algebra.adjoin ℚ G)

theorem mem_of_isIntegralElem {R : Type} [CommRing R] {f : R →+* ℂ} (h : f.IsIntegralElem c)
    (V : ValuationSubring ℂ) (hV : ∀ r, f r ∈ V) : c ∈ V := by
  obtain ⟨P, hP, e⟩ := h
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (show IsIntegral V c from ⟨_, hP.map (f.codRestrict V hV), (P.eval₂_map ..).trans e⟩)
  exact y.2

theorem mem_of_mem_hull (h : c ∈ hull G) (V : ValuationSubring ℂ) (hQ : ∀ q : ℚ, (q : ℂ) ∈ V)
    (hG : G ⊆ V) : c ∈ V :=
  mem_of_isIntegralElem h V fun r => Algebra.adjoin_le (S := ⟨V.toSubsemiring, hQ⟩) hG r.2

theorem mem_hull_of_forall (h : ∀ V : ValuationSubring ℂ, (∀ x ∈ hull G, x ∈ V) → c ∈ V) :
    c ∈ hull G := by
  by_contra hc
  have : IsIntegrallyClosedIn (hull G) ℂ :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin ℚ G) ℂ) ℂ)
  obtain ⟨V, hV, k⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hc
  exact k (h V hV)

theorem hull_le (h : G ⊆ hull G') : hull G ≤ hull G' := fun _ hc => mem_hull_of_forall fun V hV =>
  mem_of_mem_hull hc V (fun q => hV _ (mem_hull_of_isAlgebraic (isAlgebraic_algebraMap q))) (h.trans hV)

theorem hull_mono (h : G ⊆ G') : hull G ≤ hull G' := hull_le fun _ k => subset_hull (h k)

theorem mem_algebraicOver_of_mem_hull (h : c ∈ hull G) : c ∈ algebraicOver G :=
  IntermediateField.isAlgebraic_adjoin_iff.2 (IsIntegral.isAlgebraic h)

theorem algebraicOver_subset (h : G ⊆ algebraicOver G') : algebraicOver G ⊆ algebraicOver G' := by
  let L := algebraicClosure (IntermediateField.adjoin ℚ G') ℂ
  have le : IntermediateField.adjoin ℚ G ≤ L.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 fun _ k => mem_algebraicClosure_iff.2 (h k)
  let f : IntermediateField.adjoin ℚ G →+* L := (IntermediateField.inclusion le).toRingHom
  exact fun z hz => (hz.out.ringHom_of_comp_eq f (RingHom.id ℂ) f.injective rfl).restrictScalars _

theorem countable_hull (hG : G.Finite) : Countable (hull G) := by
  have := Algebra.FiniteType.adjoin_of_finite (R := ℚ) hG
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  have : Countable (MvPolynomial (Fin n) ℚ) := Cardinal.mk_le_aleph0_iff.1 <|
    MvPolynomial.cardinalMk_le_max.trans (by simp)
  have := hf.countable
  exact (Algebraic.countable (Algebra.adjoin ℚ G) ℂ).mono (s₁ := hull G) fun _ => IsIntegral.isAlgebraic

def toRingHom (h : IsSpecialisation G ψ) : hull G →+* ℂ :=
  .mk' ⟨⟨fun c => ψ c, h.fixesAlgebraic _ isAlgebraic_one⟩, fun a b => h.map_mul _ a.2 _ b.2⟩
    fun a b => h.map_add _ a.2 _ b.2

theorem isSpecialisation_of_le (h : IsSpecialisation G' ψ) (le : hull G ≤ hull G') :
    IsSpecialisation G ψ :=
  ⟨h.1, fun _ a _ b => h.2 _ (le a) _ (le b), fun _ a _ b => h.3 _ (le a) _ (le b)⟩

theorem exists_algebraicIndependent (hG : G.Finite) : ∃ (n : ℕ) (t : Fin n → ℂ),
    AlgebraicIndependent ℚ t ∧ Set.range t ⊆ Algebra.adjoin ℚ G ∧ hull (Set.range t) = hull G := by
  have := Algebra.FiniteType.adjoin_of_finite (R := ℚ) hG
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg ℚ (Algebra.adjoin ℚ G)
  have e := MvPolynomial.aeval_unique ((Subalgebra.val _).comp f)
  have ht : Set.range ((Subalgebra.val _).comp f ∘ MvPolynomial.X) ⊆ Algebra.adjoin ℚ G :=
    Set.range_subset_iff.2 fun _ => (f _).2
  refine ⟨n, _, ?_, ht, (hull_le fun _ k => mem_hull_of_mem_adjoin (ht k)).antisymm
    (hull_le fun c hc => mem_hull_of_forall fun V hV => mem_of_isIntegralElem
      ((hi ⟨c, Algebra.subset_adjoin hc⟩).map (Subalgebra.val _).toRingHom) V fun r =>
        hV _ (mem_hull_of_mem_adjoin ?_))⟩
  · rw [AlgebraicIndependent, ← e]
    exact Subtype.val_injective.comp hf
  · rw [Algebra.adjoin_range_eq_range_aeval, ← e]
    exact ⟨r, rfl⟩

theorem mem_range_of_fixed {K : Type} [Field K] [Algebra K ℂ] (hc : IsIntegral K c)
    (h : ∀ σ : ℂ ≃ₐ[K] ℂ, σ c = c) : c ∈ (algebraMap K ℂ).range := by
  have := (algebraMap K ℂ).charZero
  exact minpoly.natDegree_eq_one_iff.1 <| le_antisymm
    (by simpa using Bound.Weight.natDegree_minpoly_le_encard hc (S := {c}) h) (minpoly.natDegree_pos hc)

section
variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R ℂ] [FaithfulSMul R ℂ]

theorem exists_algebraMap_eq_of_fixed (hc : IsIntegral R c) (h : ∀ σ : ℂ ≃ₐ[R] ℂ, σ c = c) :
    ∃ r, algebraMap R ℂ r = c := by
  let _ := FractionRing.liftAlgebra R ℂ
  obtain ⟨y, rfl⟩ := mem_range_of_fixed (K := FractionRing R) hc.tower_top fun σ => h (σ.restrictScalars R)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc.tower_bot_of_field
  exact ⟨r, IsScalarTower.algebraMap_apply ..⟩

theorem exists_finset_span [IsNoetherianRing R] (hG : G.Finite) (hi : ∀ c ∈ G, IsIntegral R c) :
    ∃ T : Finset ℂ, (∀ c ∈ T, IsIntegral R c) ∧ ∀ c, IsIntegral R c →
      (∀ σ : ℂ ≃ₐ[R] ℂ, (∀ x ∈ G ∪ T, σ x = x) → σ c = c) → c ∈ Submodule.span R (T : Set ℂ) := by
  let _ := FractionRing.liftAlgebra R ℂ
  have := (algebraMap (FractionRing R) ℂ).charZero
  have := hG.to_subtype
  obtain ⟨L, _, hL⟩ : ∃ L : IntermediateField (FractionRing R) ℂ,
      FiniteDimensional (FractionRing R) L ∧ G ⊆ L :=
    ⟨_, IntermediateField.finiteDimensional_adjoin (S := G) fun c k => (hi c k).tower_top,
      IntermediateField.subset_adjoin _ _⟩
  have := IsIntegralClosure.finite R (FractionRing R) L (integralClosure R L)
  have : IsScalarTower R L ℂ := .of_algebraMap_eq fun _ => rfl
  let f := (L.val.restrictScalars R).comp (integralClosure R L).val
  obtain ⟨T, hT⟩ := Submodule.fg_range f.toLinearMap
  have hf (c) (k : c ∈ T) : IsIntegral R c ∧ c ∈ L := by
    obtain ⟨y, rfl⟩ := hT.le (Submodule.subset_span k)
    exact ⟨IsIntegral.map (L.val.restrictScalars R) y.2, y.1.2⟩
  refine ⟨T, fun c k => (hf c k).1, fun c hc h => hT.ge ?_⟩
  obtain ⟨y, rfl⟩ := mem_range_of_fixed (K := L) hc.tower_top fun σ =>
    h (σ.restrictScalars R) fun x k => σ.commutes ⟨x, k.elim (hL ·) fun k => (hf x k).2⟩
  exact ⟨⟨y, hc.tower_bot_of_field⟩, rfl⟩

end

def IsNormal (G : Set ℂ) : Prop :=
  ∀ c ∈ hull G, (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ G, σ x = x) → σ c = c) → c ∈ Algebra.adjoin ℚ G

theorem isNormal_range {n : ℕ} {t : Fin n → ℂ} (ht : AlgebraicIndependent ℚ t) :
    IsNormal (Set.range t) := fun c hc h => by
  have := IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_fixed (R := Algebra.adjoin ℚ (Set.range t)) hc fun σ =>
    h σ.toRingEquiv fun x k => σ.commutes ⟨x, Algebra.subset_adjoin k⟩
  exact r.2

theorem exists_isNormal (G₀ : Finset ℂ) :
    ∃ G : Finset ℂ, G₀ ⊆ G ∧ (G : Set ℂ) ⊆ hull G₀ ∧ IsNormal G := by
  obtain ⟨n, t, ht, le, e⟩ := exists_algebraicIndependent G₀.finite_toSet
  have := IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv
  have := isNoetherianRing_of_ringEquiv _ ht.aevalEquiv.toRingEquiv
  obtain ⟨T, hT, H⟩ := exists_finset_span (R := Algebra.adjoin ℚ (Set.range t)) G₀.finite_toSet
    fun c k => e.ge (subset_hull k)
  have hG : (G₀ ∪ T : Set ℂ) ⊆ hull G₀ := fun c k => k.elim subset_hull fun k => e.le (hT c k)
  refine ⟨G₀ ∪ T, Finset.subset_union_left, ?_⟩
  rw [Finset.coe_union]
  exact ⟨hG, fun c hc h => Submodule.span_induction (p := fun c _ => c ∈ Algebra.adjoin ℚ (G₀ ∪ T : Set ℂ))
    (fun _ k => Algebra.subset_adjoin (.inr k)) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun r _ _ => Subalgebra.mul_mem _ (Algebra.adjoin_mono Set.subset_union_left (Algebra.adjoin_le le r.2)))
    (H c (e.ge (hull_le hG hc)) fun σ => h σ.toRingEquiv)⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Specialise
