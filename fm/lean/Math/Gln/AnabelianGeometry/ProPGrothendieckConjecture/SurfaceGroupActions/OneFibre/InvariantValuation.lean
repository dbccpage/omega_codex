import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
section
open MvPolynomial
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} (u : Fin d → Ω)
def lexDegreeSyn (P : MvPolynomial (Fin d) k) : (MonomialOrder.lex (σ := Fin d)).syn := MonomialOrder.lex.toSyn (MonomialOrder.lex.degree P)
variable (k) in
def isRatioOfLexDegreeLe (x : Ω) : Prop := ∃ P Q : MvPolynomial (Fin d) k, Q ≠ 0 ∧ x * aeval u Q = aeval u P ∧ lexDegreeSyn P ≤ lexDegreeSyn Q
theorem lexDegreeSyn_mul {P Q : MvPolynomial (Fin d) k} (h : P ≠ 0) (h' : Q ≠ 0) : lexDegreeSyn (P * Q) = lexDegreeSyn P + lexDegreeSyn Q := by rw [lexDegreeSyn, MonomialOrder.degree_mul h h', map_add]; rfl
theorem lexDegreeSyn_mul_le (P Q : MvPolynomial (Fin d) k) : lexDegreeSyn (P * Q) ≤ lexDegreeSyn P + lexDegreeSyn Q := by
  have := MonomialOrder.degree_mul_le (m := MonomialOrder.lex) (f := P) (g := Q)
  rwa [map_add] at this
theorem lexDegreeSyn_C_le (a : k) (Q : MvPolynomial (Fin d) k) : lexDegreeSyn (C a : MvPolynomial (Fin d) k) ≤ lexDegreeSyn Q := by
  rw [lexDegreeSyn, MonomialOrder.degree_C, map_zero]; exact MonomialOrder.zero_le _ _
variable {u} (hu : AlgebraicIndependent k u)
include hu
theorem eq_zero_or_not_isRatioOfLexDegreeLe_inv {x : Ω} {P Q : MvPolynomial (Fin d) k} (q : Q ≠ 0) (e : x * aeval u Q = aeval u P) (l : P = 0 ∨ lexDegreeSyn P < lexDegreeSyn Q) : x = 0 ∨ ¬ isRatioOfLexDegreeLe k u x⁻¹ := by
  have n : ∀ {Q : MvPolynomial (Fin d) k}, Q ≠ 0 → aeval u Q ≠ 0 := fun h e => h (hu.eq_zero_of_aeval_eq_zero _ e)
  refine or_iff_not_imp_left.2 fun x0 ⟨P', Q', q', e', l'⟩ => ?_
  have E : P * P' = Q * Q' := hu (by
    show aeval u _ = aeval u _
    rw [map_mul, map_mul, ← e, ← e']; field_simp)
  have n0 := E ▸ mul_ne_zero q q'
  have := congrArg lexDegreeSyn E
  rw [lexDegreeSyn_mul (left_ne_zero_of_mul n0) (right_ne_zero_of_mul n0), lexDegreeSyn_mul q q'] at this
  exact (add_lt_add_of_lt_of_le (l.resolve_left (left_ne_zero_of_mul n0)) l').ne this
theorem exists_valuationSubring_isRatioOfLexDegreeLe : ∃ W : ValuationSubring (adjoin k (Set.range u)), (∀ x, x ∈ W ↔ isRatioOfLexDegreeLe k u x.1) := by
  have n : ∀ {Q : MvPolynomial (Fin d) k}, Q ≠ 0 → aeval u Q ≠ 0 := fun h e => h (hu.eq_zero_of_aeval_eq_zero _ e)
  refine ⟨{
    carrier := {x | isRatioOfLexDegreeLe k u x.1}
    mul_mem' := fun {x y} ⟨P, Q, q, e, l⟩ ⟨P', Q', q', e', l'⟩ => ⟨P * P', Q * Q', mul_ne_zero q q', by rw [map_mul, map_mul, ← e, ← e', MulMemClass.coe_mul]; ring,
      (lexDegreeSyn_mul_le _ _).trans ((add_le_add l l').trans (lexDegreeSyn_mul q q').ge)⟩
    one_mem' := ⟨1, 1, one_ne_zero, by simp, le_rfl⟩
    add_mem' := fun {x y} ⟨P, Q, q, e, l⟩ ⟨P', Q', q', e', l'⟩ => ⟨P * Q' + Q * P', Q * Q', mul_ne_zero q q', by
      rw [map_add, map_mul, map_mul, map_mul, ← e, ← e', AddMemClass.coe_add]; ring, MonomialOrder.degree_add_le.trans (sup_le
        ((lexDegreeSyn_mul_le _ _).trans ((add_le_add l le_rfl).trans (lexDegreeSyn_mul q q').ge)) ((lexDegreeSyn_mul_le _ _).trans ((add_le_add le_rfl l').trans (lexDegreeSyn_mul q q').ge)))⟩
    zero_mem' := ⟨C 0, 1, one_ne_zero, by simp, lexDegreeSyn_C_le _ _⟩
    neg_mem' := fun {x} ⟨P, Q, q, e, l⟩ => ⟨-P, Q, q, by rw [map_neg, ← e, NegMemClass.coe_neg, neg_mul], by rwa [lexDegreeSyn, MonomialOrder.degree_neg]⟩
    mem_or_inv_mem' := fun x => ?_ }, fun _ => Iff.rfl⟩
  obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k u x.1).1 x.2
  by_cases x0 : x.1 = 0
  · exact .inl ⟨C 0, 1, one_ne_zero, by simp [x0], lexDegreeSyn_C_le _ _⟩
  have p : P ≠ 0 := by rintro rfl; simp [e] at x0
  have q : Q ≠ 0 := by rintro rfl; simp [e] at x0
  exact (le_total (lexDegreeSyn P) (lexDegreeSyn Q)).imp (fun l => ⟨P, Q, q, by rw [e, div_mul_cancel₀ _ (n q)], l⟩) fun l => ⟨Q, P, p, by
    show x.1⁻¹ * _ = _
    rw [e, inv_div, div_mul_cancel₀ _ (n p)], l⟩
theorem exists_residue_of_isRatioOfLexDegreeLe {x : Ω} (h : isRatioOfLexDegreeLe k u x) : ∃ a, x - algebraMap k Ω a = 0 ∨ ¬ isRatioOfLexDegreeLe k u (x - algebraMap k Ω a)⁻¹ := by
  obtain ⟨P, Q, q, e, l⟩ := h
  let a := coeff (MonomialOrder.lex.degree Q) P / MonomialOrder.lex.leadingCoeff Q
  refine ⟨a, eq_zero_or_not_isRatioOfLexDegreeLe_inv hu (P := P - C a * Q) q (by rw [sub_mul, e, map_sub, map_mul, aeval_C]) (or_iff_not_imp_left.2 fun n => lt_of_le_of_ne ?_ fun E => n ?_)⟩
  · refine MonomialOrder.degree_sub_le.trans (sup_le l ((lexDegreeSyn_mul_le _ _).trans ?_))
    rw [lexDegreeSyn, MonomialOrder.degree_C, map_zero, zero_add]
  · rw [← MonomialOrder.leadingCoeff_eq_zero_iff (m := MonomialOrder.lex), MonomialOrder.leadingCoeff, MonomialOrder.lex.toSyn.injective E, coeff_sub, coeff_C_mul]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ (MonomialOrder.leadingCoeff_ne_zero_iff.2 q)).symm
theorem not_isRatioOfLexDegreeLe_generator (i : Fin d) : ¬ isRatioOfLexDegreeLe k u (u i) := by
  have n : u i ≠ 0 := hu.ne_zero i
  have := eq_zero_or_not_isRatioOfLexDegreeLe_inv hu (x := (u i)⁻¹) (P := C 1) (Q := X i) (X_ne_zero i) (by simp [n]) (.inr (lt_of_le_of_ne (lexDegreeSyn_C_le _ _) fun E => by
    have := MonomialOrder.lex.toSyn.injective E
    rw [MonomialOrder.degree_C, MonomialOrder.degree_X] at this
    simp [eq_comm] at this))
  simpa [n] using this
omit hu in
theorem isRatioOfLexDegreeLe_map (σ : k →+* k) (s : Ω →+* Ω) (h : ∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) (e : ∀ i, s (u i) = u i) {x : Ω} : isRatioOfLexDegreeLe k u x → isRatioOfLexDegreeLe k u (s x) := by
  rintro ⟨P, Q, q, E, l⟩
  have a : ∀ P : MvPolynomial (Fin d) k, aeval u (map σ P) = s (aeval u P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [h]
    | add p p' a b => simp only [map_add, a, b]
    | mul_X p i a => simp only [map_mul, a, map_X, aeval_X, e]
  have b : ∀ P : MvPolynomial (Fin d) k, lexDegreeSyn (map σ P) = lexDegreeSyn P := fun P => by simp only [lexDegreeSyn, MonomialOrder.degree, support_map_of_injective P σ.injective]
  exact ⟨map σ P, map σ Q, (map_ne_zero_iff _ (map_injective σ σ.injective)).2 q, by rw [a, a, ← map_mul, E], by rwa [b, b]⟩
end
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
open Polynomial in
theorem exists_valuation_sub_lt_one_of_isAlgebraic [IsAlgClosed k] (L : IntermediateField k Ω) [Algebra.IsAlgebraic L Ω] (V : ValuationSubring Ω) (hc : ∀ a, algebraMap k Ω a ∈ V)
    (h : ∀ x ∈ L, x ∈ V → ∃ a, V.valuation (x - algebraMap k Ω a) < 1) (y : Ω) (hy : y ∈ V) : ∃ a, V.valuation (y - algebraMap k Ω a) < 1 := by
  let φ : k →+* V := (algebraMap k Ω).codRestrict V.toSubring hc
  let _ : Algebra k (IsLocalRing.ResidueField V) := ((IsLocalRing.residue V).comp φ).toAlgebra
  have iff : ∀ (z : V) a, IsLocalRing.residue V z = algebraMap k _ a ↔ V.valuation (z.1 - algebraMap k Ω a) < 1 := fun z a => by
    show _ = IsLocalRing.residue V (φ a) ↔ _
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
  obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) y
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => V.valuation (p.coeff i).1) (support_nonempty.2 p0)
  have j0 : (p.coeff j).1 ≠ 0 := fun e => mem_support_iff.1 hj (Subtype.ext e)
  have hA : ∀ i, (p.coeff i).1 / (p.coeff j).1 ∈ V := fun i => by
    rw [← V.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    by_cases hi : i ∈ p.support
    · exact hm i hi
    · rw [notMem_support_iff.1 hi]; simp
  choose a ha using fun i => h _ (div_mem (p.coeff i).2 (p.coeff j).2) (hA i)
  have al : IsAlgebraic k (IsLocalRing.residue V ⟨y, hy⟩) := ⟨∑ i ∈ p.support, monomial i (a i), fun e => by
    have := congrArg (coeff · j) e
    simp [coeff_monomial, hj] at this
    have k := ha j
    simp [this, div_self j0] at k, by
    simp only [map_sum, aeval_monomial, ← (iff ⟨_, hA _⟩ _).2 (ha _), ← map_pow, ← map_mul]
    rw [← map_sum, show ∑ i ∈ p.support, (⟨_, hA i⟩ : V) * ⟨y, hy⟩ ^ i = 0 from Subtype.ext (by
      rw [aeval_def, eval₂_eq_sum, sum_def] at hp
      push_cast
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_eq_zero_iff.2 (.inl hp)), map_zero]⟩
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible al.isIntegral))
  exact ⟨c, (iff _ c).1 e.symm⟩
theorem exists_residue_ringHom_to_base (V : ValuationSubring Ω) (hc : ∀ a, algebraMap k Ω a ∈ V) (h : ∀ y ∈ V, ∃ a, V.valuation (y - algebraMap k Ω a) < 1) :
    ∃ π : V →+* k, ∀ y a, π y = a ↔ V.valuation (y.1 - algebraMap k Ω a) < 1 := by
  let φ : k →+* V := (algebraMap k Ω).codRestrict V.toSubring hc
  have iff : ∀ (z : V) a, IsLocalRing.residue V z = IsLocalRing.residue V (φ a) ↔ V.valuation (z.1 - algebraMap k Ω a) < 1 := fun z a => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
  let e := RingEquiv.ofBijective ((IsLocalRing.residue V).comp φ) ⟨RingHom.injective _, fun z => by
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, ha⟩ := h z z.2
    exact ⟨a, ((iff z a).2 ha).symm⟩⟩
  exact ⟨e.symm.toRingHom.comp (IsLocalRing.residue V), fun y a => e.symm_apply_eq.trans (iff y a)⟩
theorem exists_finset_fixing_of_mem_adjoin (T : Set Ω) {x : Ω} (h : x ∈ adjoin k T) : ∃ c : Finset k, ∀ s : Ω →+* Ω, (∀ a ∈ c, s (algebraMap k Ω a) = algebraMap k Ω a) → (∀ z ∈ T, s z = z) → s x = x := by
  classical
  induction h using adjoin_induction with
  | mem x hx => exact ⟨∅, fun s _ h => h x hx⟩
  | algebraMap a => exact ⟨{a}, fun s h _ => h a (by simp)⟩
  | add x y _ _ a b =>
    obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
    exact ⟨c ∪ c', fun s h e => by rw [map_add, a s (fun z m => h z (by simp [m])) e, b s (fun z m => h z (by simp [m])) e]⟩
  | mul x y _ _ a b =>
    obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
    exact ⟨c ∪ c', fun s h e => by rw [map_mul, a s (fun z m => h z (by simp [m])) e, b s (fun z m => h z (by simp [m])) e]⟩
  | inv x _ a => exact a.imp fun c a s h e => by rw [map_inv₀, a s h e]
variable [CharZero k] [IsAlgClosed Ω]
theorem isGalois_of_isAlgebraic_intermediateField (L : IntermediateField k Ω) [Algebra.IsAlgebraic L Ω] : IsGalois L Ω := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact {}
theorem isAlgebraic_adjoin_of_subset {S T : Set Ω} (h : S ⊆ T) [Algebra.IsAlgebraic (adjoin k S) Ω] : Algebra.IsAlgebraic (adjoin k T) Ω :=
  ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := adjoin k S) x).tower_top_of_subalgebra_le (A := (adjoin k S).toSubalgebra) (B := (adjoin k T).toSubalgebra) (adjoin.mono _ _ _ h)⟩
theorem exists_extension_of_constants_fixing_finset {d : ℕ} {t : Fin d → Ω} (ht : AlgebraicIndependent k t) [Algebra.IsAlgebraic (adjoin k (Set.range t)) Ω] (C : Finset Ω) : ∃ c : Finset k, ∀ σ : k ≃+* k, (∀ a ∈ c, σ a = a) →
    ∃ s : RingAut Ω, (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) ∧ ∀ z ∈ Set.range t ∪ C, s z = z := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun σ _ => ?_⟩
    have : IsAlgClosure (Algebra.adjoin k (Set.range t)) Ω := ⟨inferInstance, isAlgebraic_adjoin_iff_top.1 inferInstance⟩
    let e := ht.aevalEquiv
    let g := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv _ σ).trans e.toRingEquiv))
    have h : ∀ q, g (MvPolynomial.aeval t q) = MvPolynomial.aeval t (MvPolynomial.map σ.toRingHom q) := fun q => by
      rw [← ht.algebraMap_aevalEquiv, ← ht.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap]; simp [e]
    exact ⟨g, fun a => by simpa using h (MvPolynomial.C a), by simpa using fun i => by simpa using h (MvPolynomial.X i)⟩
  | insert y C _ ih =>
    obtain ⟨c, hc⟩ := ih
    have := isAlgebraic_adjoin_of_subset (k := k) (Set.subset_union_left (s := Set.range t) (t := C))
    have := isGalois_of_isAlgebraic_intermediateField (adjoin k (Set.range t ∪ C))
    let q := minpoly (adjoin k (Set.range t ∪ C)) y
    choose f hf using fun i => exists_finset_fixing_of_mem_adjoin _ (q.coeff i).2
    refine ⟨c ∪ q.support.biUnion f, fun σ h => ?_⟩
    obtain ⟨s, s1, s2⟩ := hc σ fun a m => h a (by simp [m])
    obtain ⟨g, e⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R := adjoin k (Set.range t ∪ C)) y) (x := s y) (by
      have := congrArg s (minpoly.aeval (adjoin k (Set.range t ∪ C)) y)
      rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
      rw [← this, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, map_pow]
      exact congrArg (· * _) (hf i s.toRingHom (fun a m => (s1 a).trans (congrArg _ (h a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, m⟩))))) s2).symm)
    refine ⟨s.trans g.toRingEquiv, fun a => (congrArg g (s1 a)).trans (g.commutes (algebraMap k _ _)), fun z hz => ?_⟩
    rw [Finset.coe_insert, Set.union_insert] at hz
    rcases hz with rfl | hz
    · exact e
    · exact (congrArg g (s2 z hz)).trans (g.commutes ⟨z, subset_adjoin _ _ hz⟩)
end
def InvariantValuationAtPoint : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (d : ℕ) (t : Fin d → Ω) (R : Subring Ω) (x : R →+* k),
  AlgebraicIndependent k t → Algebra.IsAlgebraic (adjoin k (Set.range t)) Ω → (∀ y, y ∈ R ↔ IsIntegral (Algebra.adjoin k (Set.range t)) y) → (∀ (y : R) a, y.1 = algebraMap k Ω a → x y = a) →
  ∃ (V : ValuationSubring Ω) (π : Ω → k), NodalCurveReduction.IsResidueMap₂ V π ∧ (∀ y : R, y.1 ∈ V ∧ π y = x y) ∧ ∀ C : Finset Ω, ∃ c : Finset k, ∀ σ : k ≃+* k, (∀ a ∈ c, σ a = a) →
    ∃ s : RingAut Ω, (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) ∧ (∀ i, s (t i) = t i) ∧ (∀ z ∈ C, s z = z) ∧ ∀ z, s z ∈ V ↔ z ∈ V
open scoped Pointwise algebraAdjoinAdjoin in
theorem exists_algEquiv_mapping_point_kernel {k Ω : Type} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} (ht : AlgebraicIndependent k t) [Algebra.IsAlgebraic (adjoin k (Set.range t)) Ω]
    {R : Subring Ω} (hR : ∀ y, y ∈ R ↔ IsIntegral (Algebra.adjoin k (Set.range t)) y) (x x' : R →+* k) (e : ∀ y : R, y.1 ∈ Algebra.adjoin k (Set.range t) → x y = x' y) :
    ∃ g : Ω ≃ₐ[adjoin k (Set.range t)] Ω, ∀ y z : R, z.1 = g y → x y = 0 → x' z = 0 := by
  have := isGalois_of_isAlgebraic_intermediateField (adjoin k (Set.range t))
  have : IsInvariantSubring (Ω ≃ₐ[adjoin k (Set.range t)] Ω) R := ⟨fun g _ hx => (hR _).2 (((hR _).1 hx).map (g.restrictScalars (Algebra.adjoin k (Set.range t))).toAlgHom)⟩
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[adjoin k (Set.range t)] Ω) R := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := adjoin k (Set.range t)) (x : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have := RingHom.ker_isPrime x
  have := RingHom.ker_isPrime x'
  have : Algebra.IsInvariant (FixedPoints.subring R (Ω ≃ₐ[adjoin k (Set.range t)] Ω)) R (Ω ≃ₐ[adjoin k (Set.range t)] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) := IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subring R (Ω ≃ₐ[adjoin k (Set.range t)] Ω)) (G := Ω ≃ₐ[adjoin k (Set.range t)] Ω)
    (RingHom.ker x) (RingHom.ker x') (by
      ext ⟨b, hb⟩
      change x b = 0 ↔ x' b = 0
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := adjoin k (Set.range t)) (b : Ω)).2 fun g => congrArg Subtype.val (hb g)
      obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (adjoin k (Set.range t)) Ω).injective).1 (ha ▸ (hR _).1 b.2))
      rw [e b (by rw [← ha, ← hc]; exact c.2)])
  refine ⟨g, fun y z h y0 => ?_⟩
  have := (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := RingHom.ker x) (x := y)).2 y0
  rw [← hg] at this
  rwa [show z = g • y from Subtype.ext h]
theorem oneFibre_LX_holds : InvariantValuationAtPoint := by
  classical
  intro k Ω _ _ _ _ _ _ d t R x ht al hR hx
  have mR : ∀ y ∈ Algebra.adjoin k (Set.range t), y ∈ R := fun y h => (hR y).2 (isIntegral_algebraMap (x := (⟨y, h⟩ : Algebra.adjoin k (Set.range t))))
  have mt : ∀ i, t i ∈ Algebra.adjoin k (Set.range t) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  let a : Fin d → k := fun i => x ⟨t i, mR _ (mt i)⟩
  let u : Fin d → Ω := fun i => (t i - algebraMap k Ω (a i))⁻¹
  have E : adjoin k (Set.range u) = adjoin k (Set.range t) := le_antisymm
    (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact inv_mem (sub_mem (subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.algebraMap_mem _ _))))
    (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      simpa [u] using add_mem (inv_mem (subset_adjoin k (Set.range u) ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ (a i))))
  have hu : AlgebraicIndependent k u := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) Ω := isAlgebraic_adjoin_iff_top.1 (E ▸ al)
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u ht.cardinalMk_le_trdeg).1
  obtain ⟨W, hW⟩ := exists_valuationSubring_isRatioOfLexDegreeLe hu
  have mn : ∀ V : ValuationSubring Ω, (∀ z ∈ adjoin k (Set.range t), z ∈ V ↔ isRatioOfLexDegreeLe k u z) → ∃ (π : V →+* k) (h : R ≤ V.toSubring), (∀ y c, π y = c ↔ V.valuation (y.1 - algebraMap k Ω c) < 1) ∧
      ∀ y : R, y.1 ∈ Algebra.adjoin k (Set.range t) → x y = π ⟨y, h y.2⟩ := fun V hV => by
    have hc : ∀ c, algebraMap k Ω c ∈ V := fun c => (hV _ (IntermediateField.algebraMap_mem _ c)).2 ⟨MvPolynomial.C c, 1, one_ne_zero, by simp, lexDegreeSyn_C_le _ _⟩
    obtain ⟨π, hπ⟩ := exists_residue_ringHom_to_base V hc (exists_valuation_sub_lt_one_of_isAlgebraic (adjoin k (Set.range t)) V hc fun z m h => (exists_residue_of_isRatioOfLexDegreeLe hu ((hV z m).1 h)).imp fun c h => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (h.imp id fun h k =>
      h ((hV _ (inv_mem (sub_mem m (IntermediateField.algebraMap_mem _ c)))).1 k)))
    have lt : ∀ i, V.valuation (t i - algebraMap k Ω (a i)) < 1 := fun i => (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (.inr fun h => not_isRatioOfLexDegreeLe_generator hu i ((hV _ (E ▸ subset_adjoin k (Set.range u) ⟨i, rfl⟩)).1 h))
    have k1 : ∀ y (m : y ∈ Algebra.adjoin k (Set.range t)), ∃ h : y ∈ V, x ⟨y, mR y m⟩ = π ⟨y, h⟩ := fun y m => by
      induction m using Algebra.adjoin_induction with
      | mem y h =>
        obtain ⟨i, rfl⟩ := h
        exact ⟨by simpa using add_mem ((V.valuation_le_one_iff _).1 (lt i).le) (hc (a i)), ((hπ _ _).2 (lt i)).symm⟩
      | algebraMap c => exact ⟨hc c, (hx _ c rfl).trans ((hπ _ _).2 (by simp)).symm⟩
      | add y z m m' b c => exact ⟨add_mem b.1 c.1, (map_add x ⟨y, mR y m⟩ ⟨z, mR z m'⟩).trans (by rw [b.2, c.2, ← map_add]; rfl)⟩
      | mul y z m m' b c => exact ⟨mul_mem b.1 c.1, (map_mul x ⟨y, mR y m⟩ ⟨z, mR z m'⟩).trans (by rw [b.2, c.2, ← map_mul]; rfl)⟩
    refine ⟨π, fun y hy => ?_, hπ, fun y m => (k1 y m).2⟩
    let ψ : Algebra.adjoin k (Set.range t) →+* V := (Algebra.adjoin k (Set.range t)).val.toRingHom.codRestrict V fun z => (k1 z z.2).1
    obtain ⟨c, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 (((hR y).1 hy).map_of_comp_eq ψ (RingHom.id Ω) rfl)
    exact (show (c : Ω) = y from e) ▸ c.2
  obtain ⟨V0, h0⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap _ Ω) W
  have v0 : ∀ z ∈ adjoin k (Set.range t), z ∈ V0 ↔ isRatioOfLexDegreeLe k u z := fun z m => (SetLike.ext_iff.1 h0 ⟨z, E.ge m⟩).trans (hW _)
  obtain ⟨π0, r0, p0, q0⟩ := mn V0 v0
  obtain ⟨g, hg⟩ := exists_algEquiv_mapping_point_kernel ht hR x (π0.comp (Subring.inclusion r0)) q0
  let V := V0.comap (g : Ω →+* Ω)
  have v : ∀ z ∈ adjoin k (Set.range t), z ∈ V ↔ isRatioOfLexDegreeLe k u z := fun z m => by rw [← v0 z m]; exact iff_of_eq (congrArg (· ∈ V0) (g.commutes ⟨z, m⟩))
  obtain ⟨π, r, p, -⟩ := mn V v
  have mc := fun c => mR _ (Subalgebra.algebraMap_mem _ c)
  have px : ∀ y : R, π ⟨y, r y.2⟩ = x y := fun y => (p _ _).2 (by
    have m : g (y - algebraMap k Ω (x y)) ∈ R := (hR _).2 (((hR _).1 (sub_mem y.2 (mc _))).map_of_comp_eq (RingHom.id _) (g : Ω →+* Ω)
      (RingHom.ext fun z => (g.commutes ⟨z.1, algebra_adjoin_le_adjoin _ _ z.2⟩).symm))
    have := (p0 _ _).1 (hg (y - ⟨_, mc (x y)⟩) ⟨_, m⟩ rfl (by rw [map_sub, hx ⟨_, mc (x y)⟩ _ rfl, sub_self]))
    rw [map_zero, sub_zero, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
    exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (this.imp (fun h => g.injective (h.trans (map_zero g).symm)) fun h k => h ((map_inv₀ g _) ▸ k)))
  refine ⟨V, fun y => if h : y ∈ V then π ⟨y, h⟩ else 0, ⟨fun y h z h' => by rw [dif_pos h, dif_pos h', dif_pos (add_mem h h'), ← map_add]; rfl,
    fun y h z h' => by rw [dif_pos h, dif_pos h', dif_pos (mul_mem h h'), ← map_mul]; rfl, fun y h => by rw [dif_pos h, p]; simp,
    fun c => ⟨_, r (mc c), (dif_pos (r (mc c))).trans ((p _ _).2 (by simp))⟩⟩, fun y => ⟨r y.2, (dif_pos (r y.2)).trans (px y)⟩, fun C => ?_⟩
  have := isGalois_of_isAlgebraic_intermediateField (adjoin k (Set.range t))
  let N := adjoin (adjoin k (Set.range t)) (C : Set Ω)
  have : FiniteDimensional (adjoin k (Set.range t)) N := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have sep : ∀ φ : N →ₐ[adjoin k (Set.range t)] Ω, ∃ z : N, (φ z ∈ V ↔ z.1 ∈ V) → ∀ w, φ w ∈ V ↔ w.1 ∈ V := fun φ => by
    by_cases h : ∀ w, φ w ∈ V ↔ w.1 ∈ V
    · exact ⟨0, fun _ => h⟩
    · exact (not_forall.1 h).imp fun z n e => absurd e n
  choose z hz using sep
  obtain ⟨c, hc⟩ := exists_extension_of_constants_fixing_finset ht (C ∪ Finset.univ.image fun φ => (z φ).1)
  refine ⟨c ∪ Finset.univ.image a, fun σ h => ?_⟩
  obtain ⟨s, s1, s2⟩ := hc σ fun b m => h b (by simp [m])
  have st : ∀ i, s (t i) = t i := fun i => s2 _ (.inl ⟨i, rfl⟩)
  have su : ∀ i, s (u i) = u i := fun i => by simp only [u, map_inv₀, map_sub, st, s1, h (a i) (by simp)]
  have sL : ∀ w ∈ adjoin k (Set.range t), s w ∈ adjoin k (Set.range t) := fun w m => by
    induction m using adjoin_induction with
    | mem y h => rw [s2 y (.inl h)]; exact subset_adjoin _ _ h
    | algebraMap b => rw [s1]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ b c => rw [map_add]; exact add_mem b c
    | mul _ _ _ _ b c => rw [map_mul]; exact mul_mem b c
    | inv _ _ b => rw [map_inv₀]; exact inv_mem b
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := adjoin k (Set.range t)) (V.comap s.toRingHom) V (SetLike.ext fun w => ((v _ (sL _ w.2)).trans ⟨fun e => by
    simpa using isRatioOfLexDegreeLe_map σ.symm.toRingHom s.symm.toRingHom (fun b => s.symm_apply_eq.2 (by simp [s1])) (fun i => s.symm_apply_eq.2 (su i).symm) e,
      isRatioOfLexDegreeLe_map σ.toRingHom s.toRingHom s1 su⟩).trans (v _ w.2).symm)
  obtain ⟨δ, hδ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := N) V (V.comap s.toRingHom) (SetLike.ext fun w : N => ((hγ w.1).symm.trans (hz (γ.toAlgHom.comp N.val) ((hγ _).trans
    (iff_of_eq (congrArg (· ∈ V) (s2 _ (.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))))) w)).symm)
  have fx : ∀ w ∈ adjoin k (Set.range t), δ w = w := fun w m => δ.commutes (algebraMap (adjoin k (Set.range t)) N ⟨w, m⟩)
  exact ⟨δ.toRingEquiv.trans s, fun b => (congrArg s (fx _ (IntermediateField.algebraMap_mem _ b))).trans (s1 b), fun i => (congrArg s (fx _ (subset_adjoin _ _ ⟨i, rfl⟩))).trans (st i),
    fun w m => (congrArg s (δ.commutes ⟨w, subset_adjoin _ _ m⟩)).trans (s2 w (.inr (Finset.mem_union_left _ m))), hδ⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
