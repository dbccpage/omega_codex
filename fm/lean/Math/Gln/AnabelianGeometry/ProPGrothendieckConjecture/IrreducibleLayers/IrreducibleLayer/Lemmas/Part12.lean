import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField MvPolynomial ProPGrothendieck.SurfaceActionLimitTower.M
open scoped IntermediateField.algebraAdjoinAdjoin
theorem exists_algHom_extending_of_isIntegral {K P B L : Type} [Field K] [CommRing P] [CommRing B] [Field L] [IsAlgClosed L] [Algebra K P] [Algebra K B] [Algebra K L] [Algebra P B] [IsScalarTower K P B] [Algebra.IsIntegral P B]
    (i : Function.Injective (algebraMap P B)) (ε : P →ₐ[K] K) : ∃ r : B →ₐ[K] L, ∀ z, r (algebraMap P B z) = algebraMap K L (ε z) := by
  have := RingHom.ker_isPrime ε
  obtain ⟨Q, -, q1, q2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker ε) ⊥ ((Ideal.comap_bot_of_injective _ i).le.trans bot_le)
  have e : ∀ z, algebraMap K (_ ⧸ Q) (ε z) = Ideal.Quotient.mk Q (algebraMap _ _ z) := fun z => Ideal.Quotient.eq.2 (by
    have : algebraMap K _ (ε z) - z ∈ RingHom.ker ε := by simp [RingHom.mem_ker]
    have := q2.ge this
    rwa [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply] at this)
  have : Algebra.IsAlgebraic K (_ ⧸ Q) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun b =>
    (IsIntegral.map_of_comp_eq ε.toRingHom (Ideal.Quotient.mk Q) (RingHom.ext e) (Algebra.IsIntegral.isIntegral b)).isAlgebraic⟩
  let f : (B ⧸ Q) →ₐ[K] L := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ K Q), fun z => (congrArg f (e z).symm).trans (f.commutes _)⟩
theorem isIntegral_of_algebraMap_eq {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (x : R) {z : Ω} (e : algebraMap R Ω x = z) : IsIntegral R z := e ▸ isIntegral_algebraMap
theorem exists_lift_compatible_with_specialization {K Ω ι : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {y : ι → Ω} (hy : AlgebraicIndependent K y) [Algebra.IsAlgebraic (adjoin K (Set.range y)) Ω] (a : ι → K)
    (s : algebraicClosure K Ω ≃+* algebraicClosure K Ω) (hs : ∀ c, s (algebraMap K _ c) = algebraMap K _ c) : ∃ (B : Subring Ω) (r : B →+* algebraicClosure K Ω) (g : Ω ≃+* Ω), (∀ z, IsIntegral B z → z ∈ B) ∧
      (∀ z : algebraicClosure K Ω, g z = s z ∧ ∃ m, r ⟨z, m⟩ = z) ∧ (∀ i, g (y i) = y i ∧ ∃ m, r ⟨y i, m⟩ = algebraMap K _ (a i)) ∧ ∀ b : B, ∃ m, r ⟨g b, m⟩ = s (r b) := by
  have : IsIntegrallyClosed (Algebra.adjoin K (Set.range y)) := .of_equiv hy.aevalEquiv.toRingEquiv
  have := algebraicClosure.isAlgClosure K Ω
  have := IsAlgClosure.isAlgClosed K (K := algebraicClosure K Ω)
  have : IsAlgClosure (adjoin K (Set.range y)) Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois (adjoin K (Set.range y)) Ω := {}
  obtain ⟨ε, hε⟩ : ∃ ε : Algebra.adjoin K (Set.range y) →ₐ[K] K, ∀ i, ε ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = a i := ⟨(aeval a).comp hy.aevalEquiv.symm.toAlgHom, fun i =>
    (congrArg (aeval a) (hy.aevalEquiv.symm_apply_eq.2 (Subtype.ext ((hy.algebraMap_aevalEquiv (X i)).trans (aeval_X _ _)).symm))).trans (aeval_X _ _)⟩
  obtain ⟨r0, e⟩ := exists_algHom_extending_of_isIntegral (B := integralClosure (Algebra.adjoin K (Set.range y)) Ω) (L := algebraicClosure K Ω) (fun u w o => by have := congrArg Subtype.val o; exact SetCoe.ext this) ε
  have mL : ∀ z : algebraicClosure K Ω, z.1 ∈ integralClosure (Algebra.adjoin K (Set.range y)) Ω := fun z => (mem_algebraicClosure_iff'.1 z.2).tower_top
  let i : algebraicClosure K Ω →ₐ[K] integralClosure (Algebra.adjoin K (Set.range y)) Ω := ⟨(algebraMap _ Ω).codRestrict _ mL, fun _ => rfl⟩
  let θ := AlgEquiv.ofBijective _ (Algebra.IsAlgebraic.algHom_bijective (r0.comp i))
  obtain ⟨B, hB⟩ : ∃ B : Subring Ω, B = (integralClosure (Algebra.adjoin K (Set.range y)) Ω).toSubring := ⟨_, rfl⟩
  obtain ⟨r, r1, r2⟩ : ∃ r : B →+* algebraicClosure K Ω, (∀ (z : algebraicClosure K Ω) m, r ⟨z, m⟩ = z) ∧ ∀ (z : Algebra.adjoin K (Set.range y)) m, r ⟨z, m⟩ = algebraMap K _ (ε z) := by
    subst hB
    refine ⟨(θ.symm.toAlgHom.comp r0).toRingHom, fun z _ => θ.symm_apply_apply z, fun z _ => ?_⟩
    exact (congrArg θ.symm (e z)).trans (θ.symm.commutes _)
  replace hB : ∀ z, z ∈ B ↔ IsIntegral (Algebra.adjoin K (Set.range y)) z := fun z => hB ▸ Iff.rfl
  have : IsInvariantSubring (Ω ≃ₐ[adjoin K (Set.range y)] Ω) B := ⟨fun g _ h => (hB _).2 (((hB _).1 h).map (g.toAlgHom.restrictScalars (Algebra.adjoin K (Set.range y))))⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[adjoin K (Set.range y)] Ω) B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := adjoin K (Set.range y)) (x : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  obtain ⟨g, hg⟩ := HigherDimensionalSources.exists_smul_inducing_residue_aut (G := Ω ≃ₐ[adjoin K (Set.range y)] Ω) r (fun z => ⟨_, r1 z ((hB _).2 (mL z))⟩) s fun ⟨b, m⟩ h => by
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := adjoin K (Set.range y)) b).2 fun g => congrArg Subtype.val (h g)
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (adjoin K (Set.range y)) Ω).injective).1 ((hB _).1 m))
    exact (congrArg s (r2 z m)).trans ((hs _).trans (r2 z m).symm)
  refine ⟨B, r, g, fun z h => (hB _).2 (isIntegral_of_forall_isIntegral_algebraMap (fun b => (hB _).1 b.2) h), fun z => ⟨?_, _, r1 z ((hB _).2 (mL z))⟩,
    fun j => ⟨g.commutes ⟨y j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (hB _).2 (isIntegral_of_algebraMap_eq ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ rfl), hε j ▸ r2 ⟨y j, _⟩ _⟩, fun b => ⟨(g • b).2, hg b⟩⟩
  have := hg ⟨z, (hB _).2 (mL z)⟩
  rw [r1] at this
  exact congrArg Subtype.val ((r1 ⟨g z, mem_algebraicClosure_iff'.2 ((mem_algebraicClosure_iff'.1 z.2).map (g.toAlgHom.restrictScalars K))⟩ _).symm.trans this)
theorem exists_shear_eval_cons_ne_zero {k : Type} [Field k] [Infinite k] {n : ℕ} {h : MvPolynomial (Fin (n + 2)) k} (h0 : h ≠ 0) : ∃ c, ∀ u, ∃ b : Fin (n + 1) → k, eval (Fin.cons (u - c * b 0) b) h ≠ 0 := by
  by_contra o
  push Not at o
  choose u hu using o
  have ex : ∀ q : MvPolynomial (Fin (n + 2)) k, q ≠ 0 → ∃ b, eval b q ≠ 0 := fun q e => by_contra fun o => e (MvPolynomial.funext fun b => by_contra fun f => o ⟨b, by simpa using f⟩)
  have fi : ∀ b, eval b h ≠ 0 → {t | eval (Fin.cons t (Fin.tail b)) h = 0}.Finite := fun b e => by
    simp only [eval_eq_eval_mv_eval']
    refine Polynomial.finite_setOfPred_isRoot fun z => e ?_
    rw [← Fin.cons_self_tail b, eval_eq_eval_mv_eval', z, Polynomial.eval_zero]
  obtain ⟨b, hb⟩ := ex h h0
  obtain ⟨b', hb'⟩ := ex (h * (X 1 - C (b 1))) (mul_ne_zero h0 fun z => by simpa using congrArg (eval fun _ => b 1 + 1) z)
  rw [map_mul, mul_ne_zero_iff, map_sub, eval_X, eval_C] at hb'
  refine Set.infinite_of_injective_forall_mem (f := fun c => (u c - c * b 1, u c - c * b' 1)) (fun c c' e => mul_right_cancel₀ hb'.2 ?_) (fun c => Set.mk_mem_prod (hu c (Fin.tail b)) (hu c (Fin.tail b'))) ((fi b hb).prod (fi b' hb'.1))
  linear_combination (Prod.mk.inj e).1 - (Prod.mk.inj e).2
theorem exists_ne_zero_eq_conjugate_sub_mul_isIntegral {P Ω : Type} [CommRing P] [IsDomain P] [Field Ω] [Algebra P Ω] [FaithfulSMul P Ω] (A : Finset Ω) (h : ∀ a ∈ A, IsIntegral P a) :
    ∃ r : P, r ≠ 0 ∧ ∀ a ∈ A, ∀ g : Ω →ₐ[P] Ω, g a ≠ a → ∃ c, IsIntegral P c ∧ algebraMap P Ω r = (g a - a) * c := by
  have fi : {δ : integralClosure P Ω | δ ≠ 0 ∧ δ.1 ∈ ⋃ a ∈ A, (· - a) '' (minpoly P a).rootSet Ω}.Finite :=
    ((A.finite_toSet.biUnion fun a _ => ((minpoly P a).rootSet_finite Ω).image _).preimage Subtype.val_injective.injOn).subset fun _ m => m.2
  obtain ⟨r, r0, d⟩ := (Algebra.IsIntegral.isIntegral (R := P) (∏ δ ∈ fi.toFinset, δ)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.2 fun δ m => (fi.mem_toFinset.1 m).1))
  refine ⟨r, r0, fun a m g n => ?_⟩
  obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem _ (fi.mem_toFinset.2 (show (⟨g a - a, ((h a m).map g).sub (h a m)⟩ : integralClosure P Ω) ∈ _ from ⟨fun z => n (sub_eq_zero.1 (congrArg Subtype.val z)),
    Set.mem_iUnion₂.2 ⟨a, m, g a, Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (h a m), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩, rfl⟩⟩))).trans d
  exact ⟨c, c.2, congrArg Subtype.val e⟩
section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : ValuationSubring L} (hV : IsPlaceTrivialOnConstants k V)
include hV
theorem exists_valuation_sub_algebraMap_lt_one₃ [IsAlgClosed k] {v : L} [Algebra.IsAlgebraic k⟮v⟯ L] (m : v ∈ V) : ∃ u, V.valuation (v - algebraMap k L u) < 1 := by
  by_contra o
  simp only [not_exists, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not] at o
  have c : ∀ u, algebraMap k L u ∈ V := fun u => hV.2 _ (isAlgebraic_algebraMap u)
  let M : Submonoid L := ⟨⟨{z | z ∈ V ∧ z⁻¹ ∈ V}, fun a b => ⟨mul_mem a.1 b.1, mul_inv (α := L) _ _ ▸ mul_mem a.2 b.2⟩⟩, one_mem _, by simp⟩
  have e : ∀ q : Polynomial k, Polynomial.aeval v q ∈ M := fun q => by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
    refine mul_mem ⟨by simpa using c _, by simpa using c q.leadingCoeff⁻¹⟩ (multiset_prod_mem _ fun z h => ?_)
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨by simpa using sub_mem m (c u), by simpa using (o u).2⟩
  refine hV.1 (eq_top_iff.2 fun z _ => HigherDimensionalSources.mem_valuationSubring_of_isIntegral₄ (isIntegral_of_forall_isIntegral_algebraMap (A := k⟮v⟯) (fun a => ?_) (Algebra.IsIntegral.isIntegral z)))
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff _ _).1 a.2
  exact isIntegral_algebraMap (R := V) (x := ⟨a.1, by rw [h, div_eq_mul_inv]; exact mul_mem (e r).1 (e s).2⟩)
theorem valuation_aeval_sub_eval_lt_one₇ {ι : Type} {w : ι → L} {a : ι → k} (h : ∀ i, V.valuation (w i - algebraMap k L (a i)) < 1) (q : MvPolynomial ι k) : V.valuation (aeval w q - algebraMap k L (eval a q)) < 1 := by
  have c : ∀ u, V.valuation (algebraMap k L u) ≤ 1 := fun u => (V.valuation_le_one_iff _).2 (hV.2 _ (isAlgebraic_algebraMap u))
  induction q using MvPolynomial.induction_on with
  | C u => simp
  | add _ _ e f => simpa only [map_add, add_sub_add_comm] using V.valuation.map_add_lt e f
  | mul_X q i e =>
    have w1 : V.valuation (w i) ≤ 1 := by simpa using V.valuation.map_add_le (h i).le (c (a i))
    rw [map_mul, map_mul, aeval_X, eval_X, map_mul, show ∀ x y z t : L, x * y - z * t = (x - z) * y + z * (y - t) from fun _ _ _ _ => by ring]
    refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    exacts [lt_of_le_of_lt (mul_le_of_le_one_right' w1) e, lt_of_le_of_lt (mul_le_of_le_one_left' (c _)) (h i)]
end
theorem transcendental_add_smul_and_tail_independent {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} {x : Fin (n + 2) → Ω} (hx : AlgebraicIndependent k x) (c : k) :
    Transcendental k (x 0 + c • x 1) ∧ AlgebraicIndependent k⟮x 0 + c • x 1⟯ (Fin.tail x) := by
  have i : AlgebraicIndependent k (Sum.elim (Fin.tail x) fun _ : Unit => x 0 + c • x 1) := by
    let α : MvPolynomial (Fin (n + 1) ⊕ Unit) k →ₐ[k] MvPolynomial (Fin (n + 2)) k := aeval (Sum.elim (fun i => X i.succ) fun _ => X 0 + c • X (Fin.succ 0))
    let β : MvPolynomial (Fin (n + 2)) k →ₐ[k] MvPolynomial (Fin (n + 1) ⊕ Unit) k := aeval (Fin.cons (X (.inr ()) - c • X (.inl 0)) fun i => X (.inl i))
    have e : β.comp α = .id _ _ := algHom_ext (by rintro (i | i) <;> simp [α, β])
    have f : aeval (Sum.elim (Fin.tail x) fun _ : Unit => x 0 + c • x 1) = (aeval x).comp α := algHom_ext (by rintro (i | i) <;> simp [α, Fin.tail])
    rw [algebraicIndependent_iff_injective_aeval, f]
    rw [AlgHom.coe_comp]
    exact Function.Injective.comp hx (Function.LeftInverse.injective (g := β) (DFunLike.congr_fun e))
  have := (AlgebraicIndependent.sumElim_iff.1 i).2
  refine ⟨i.transcendental (.inr ()), algebraicIndependent_adjoin_iff.2 ?_⟩
  rwa [Set.range_const] at this
theorem integralNormalization_loc {k Ω L ι : Type} [Field k] [Field Ω] [Algebra k Ω] [Field L] [Algebra k L] {V : ValuationSubring L} (hV : IsPlaceTrivialOnConstants k V) {x : ι → Ω} {A : Finset Ω} {h : MvPolynomial ι k}
    (hA : ∀ z : Ω, IsIntegral (Algebra.adjoin k (A : Set Ω)) z → IsIntegral (aeval (R := k) x).range z)
    (hh : ∀ a ∈ A, ∀ g : Ω →ₐ[(aeval (R := k) x).range] Ω, g a ≠ a → ∃ c, IsIntegral (aeval (R := k) x).range c ∧ aeval x h = (g a - a) * c) {B : Subring Ω} {r : B →+* L} {g : Ω ≃+* Ω} {s : L → L} (ie : MarkedExtensions₂.M.IsInertiaMap V s)
    (b1 : ∀ z, IsIntegral B z → z ∈ B) (b4 : ∀ b : B, ∃ m, r ⟨g b, m⟩ = s (r b)) (gk : ∀ a, g (algebraMap k Ω a) = algebraMap k Ω a) (gx : ∀ i, g (x i) = x i) (kB : ∀ a, ∃ m, r ⟨algebraMap k Ω a, m⟩ = algebraMap k L a)
    {a0 : ι → k} (xB : ∀ i, ∃ m, V.valuation (r ⟨x i, m⟩ - algebraMap k L (a0 i)) < 1) (hb : eval a0 h ≠ 0) : (∀ z ∈ adjoin k (A : Set Ω), g z = z) ∧
      ∃ M : Ideal (integralClosure (Algebra.adjoin k (A : Set Ω)) Ω), M.IsMaximal ∧ ∀ y z : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω, z.1 = g y → z - y ∈ M := by
  have iA : ∀ a ∈ A, IsIntegral (aeval (R := k) x).range a := fun a m => hA a (isIntegral_of_algebraMap_eq ⟨a, Algebra.subset_adjoin m⟩ rfl)
  choose xm xv using xB
  have pB : ∀ q : MvPolynomial _ k, ∃ m, g (aeval x q) = aeval x q ∧ r ⟨aeval x q, m⟩ = aeval (fun i => r ⟨x i, xm i⟩) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simpa only [aeval_C, gk, true_and] using kB a
    | add _ _ e f => simp only [map_add]; exact ⟨add_mem e.1 f.1, by rw [e.2.1, f.2.1], (map_add r ⟨_, e.1⟩ ⟨_, f.1⟩).trans (congrArg₂ (· + ·) e.2.2 f.2.2)⟩
    | mul_X _ i e => simp only [map_mul, aeval_X]; exact ⟨mul_mem e.1 (xm i), by rw [e.2.1, gx], (map_mul r ⟨_, e.1⟩ ⟨_, xm i⟩).trans (congrArg (· * _) e.2.2)⟩
  choose p1 p2 p3 using pB
  have p4 : ∀ q, V.valuation (r ⟨aeval x q, p1 q⟩ - algebraMap k _ (eval a0 q)) < 1 := fun q => p3 q ▸ valuation_aeval_sub_eval_lt_one₇ hV xv q
  have iB : ∀ z : Ω, IsIntegral (aeval (R := k) x).range z → ∃ m, r ⟨z, m⟩ ∈ V := fun z o => by
    let φ : (aeval (R := k) x).range →+* B := (algebraMap _ Ω).codRestrict B (by rintro ⟨_, q, rfl⟩; exact p1 q)
    let _ := φ.toAlgebra
    have : IsScalarTower (aeval (R := k) x).range B Ω := .of_algebraMap_eq fun _ => rfl
    refine ⟨b1 z o.tower_top, HigherDimensionalSources.mem_valuationSubring_of_isIntegral₄ (IsIntegral.map_of_comp_eq ((r.comp φ).codRestrict V ?_) r rfl ((CompatibilityTheory.isIntegral_algebraMap_iff (B := Ω) Subtype.val_injective).1 o))⟩
    rintro ⟨_, q, rfl⟩
    have := add_mem ((V.valuation_le_one_iff _).1 (p4 q).le) (hV.2 _ (isAlgebraic_algebraMap (eval a0 q)))
    rwa [sub_add_cancel] at this
  choose i1 i2 using iB
  have mv : ∀ z o, V.valuation (r (⟨g z, (b4 ⟨z, i1 z o⟩).1⟩ - ⟨z, i1 z o⟩)) < 1 := fun z o => by
    rw [map_sub r, show r ⟨g z, _⟩ = _ from (b4 ⟨z, i1 z o⟩).2]
    exact ie _ (i2 z o)
  have gA : ∀ a ∈ A, g a = a := fun a o => by_contra fun ne => by
    obtain ⟨t, t1, t2⟩ := hh a o ⟨g.toRingHom, by rintro ⟨_, q, rfl⟩; exact p2 q⟩ ne
    have e := p4 h
    rw [show (⟨aeval x h, p1 h⟩ : B) = (⟨g a, (b4 ⟨a, i1 a (iA a o)⟩).1⟩ - ⟨a, i1 a (iA a o)⟩) * ⟨t, i1 t t1⟩ from Subtype.ext t2, map_mul r] at e
    have f := lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (i2 t t1))) (mv a (iA a o))
    rw [← map_mul] at f
    have := V.valuation.map_sub_lt f e
    rw [sub_sub_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀] at this
    exact this.elim (fun z => hb ((map_eq_zero _).1 z)) fun z => z (hV.2 _ (isAlgebraic_algebraMap _))
  have gF : ∀ z ∈ adjoin k (A : Set Ω), g z = z := fun z o => by
    induction o using adjoin_induction with
    | mem a o => exact gA a o
    | algebraMap a => exact gk a
    | add _ _ _ _ e f => rw [map_add, e, f]
    | mul _ _ _ _ e f => rw [map_mul, e, f]
    | inv _ _ e => rw [map_inv₀, e]
  let f : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω →+* V := (r.comp ((algebraMap _ Ω).codRestrict B fun z => i1 _ (hA _ z.2))).codRestrict V fun z => i2 _ (hA _ z.2)
  obtain ⟨M, M1, M2⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top f (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
  refine ⟨gF, M, M1, fun y z e => M2 ((V.valuation_lt_one_iff _).2 ?_)⟩
  exact (congrArg (fun t => V.valuation (r t)) (Subtype.ext (congrArg (· - y.1) e))).trans_lt (mv y.1 (hA _ y.2))
theorem exists_closed_subgroup_mem_iff_lifts_to_ker {F K Ω L G : Type} [Field F] [Field K] [Field Ω] [Field L] [Algebra F Ω] [IsGalois F Ω] [Algebra K L] [Algebra.IsAlgebraic K L] [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (ρ : (Ω ≃ₐ[F] Ω) →ₜ* G) (i : L → Ω) :
    ∃ N : Subgroup (L ≃ₐ[K] L), IsClosed (N : Set (L ≃ₐ[K] L)) ∧ ∀ s, s ∈ N ↔ ∃ g, ρ g = 1 ∧ ∀ z, g (i z) = i (s z) := by
  refine ⟨⟨⟨⟨{s | ∃ g, ρ g = 1 ∧ ∀ z, g (i z) = i (s z)}, fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨g * g', by rw [map_mul, a, a', one_mul], fun z => (congrArg g (b' z)).trans (b _)⟩⟩, 1, map_one _, fun _ => rfl⟩,
    fun {s} ⟨g, a, b⟩ => ⟨g⁻¹, by rw [map_inv, a, inv_one], fun z => g.symm_apply_eq.2 ((b _).trans (congrArg i (s.apply_symm_apply z))).symm⟩⟩, ?_, fun _ => .rfl⟩
  have : IsClosed ({q : (Ω ≃ₐ[F] Ω) × (L ≃ₐ[K] L) | ρ q.1 = 1} ∩ ⋂ z, {q | q.1 (i z) = i (q.2 z)}) := by
    refine (isClosed_eq (ρ.continuous.comp continuous_fst) continuous_const).inter (isClosed_iInter fun z => ?_)
    have l1 : IsLocallyConstant fun g : Ω ≃ₐ[F] Ω => g (i z) := fun T => (HigherDimensionalSources.isClopen_apply_mem _ T).isOpen
    have l2 : IsLocallyConstant fun g : L ≃ₐ[K] L => g z := fun T => (HigherDimensionalSources.isClopen_apply_mem _ T).isOpen
    exact ⟨((l1.comp_continuous continuous_fst).prodMk (l2.comp_continuous continuous_snd)) {t | t.1 = i t.2}ᶜ⟩
  convert isClosedMap_snd_of_compactSpace _ this using 1
  exact Set.ext fun s => ⟨fun ⟨g, o⟩ => ⟨(g, s), ⟨o.1, Set.mem_iInter.2 o.2⟩, rfl⟩, by rintro ⟨⟨g, s⟩, o, rfl⟩; exact ⟨g, o.1, Set.mem_iInter.1 o.2⟩⟩
theorem exists_restrict_algebraicClosure {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (g : Ω ≃ₐ[K] Ω) : ∃ s : algebraicClosure K Ω ≃+* algebraicClosure K Ω, ∀ z, (s z).1 = g z := by
  have := algebraicClosure.isAlgClosure K Ω
  have := IsAlgClosure.normal K (algebraicClosure K Ω)
  exact ⟨(g.restrictNormal (algebraicClosure K Ω)).toRingEquiv, g.restrictNormal_commutes _⟩
theorem exists_noether_normalization_adjoin_finset {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω] (d2 : 2 ≤ Algebra.trdeg k (adjoin k (A : Set Ω))) :
    ∃ (n : ℕ) (x : Fin (n + 2) → Ω), (∀ i, x i ∈ Algebra.adjoin k (A : Set Ω)) ∧ AlgebraicIndependent k x ∧ (∀ z : Ω, IsIntegral (Algebra.adjoin k (A : Set Ω)) z → IsIntegral (aeval (R := k) x).range z) ∧
      ∀ (K : Type) [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω], (∀ i, IsIntegral K (x i)) → Algebra.IsAlgebraic K Ω := by
  have : Algebra.FiniteType k (Algebra.adjoin k (A : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset A)
  obtain ⟨d, x, xA, hx, hA⟩ : ∃ (d : ℕ) (x : Fin d → Ω), (∀ i, x i ∈ Algebra.adjoin k (A : Set Ω)) ∧ AlgebraicIndependent k x ∧ ∀ z : Ω, IsIntegral (Algebra.adjoin k (A : Set Ω)) z → IsIntegral (aeval (R := k) x).range z := by
    obtain ⟨d, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (A : Set Ω))
    have hG : (Algebra.adjoin k (A : Set Ω)).val.comp g = aeval fun i => (g (X i)).1 := by ext i; simp
    refine ⟨d, _, fun i => (g (X i)).2, algebraicIndependent_iff_injective_aeval.2 (hG ▸ Subtype.val_injective.comp hg), fun z => isIntegral_of_forall_isIntegral_algebraMap fun a => ?_⟩
    let _ := g.toRingHom.toAlgebra
    exact IsIntegral.map_of_comp_eq (R := MvPolynomial (Fin d) k) (AlgHom.rangeRestrict _).toRingHom _ (RingHom.ext fun f => (DFunLike.congr_fun hG f).symm) (hi a)
  have iA : ∀ a ∈ A, IsIntegral (aeval (R := k) x).range a := fun a m => hA a (isIntegral_of_algebraMap_eq ⟨a, Algebra.subset_adjoin m⟩ rfl)
  have al : ∀ (K : Type) [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω], (∀ i, IsIntegral K (x i)) → Algebra.IsAlgebraic K Ω := fun K _ _ _ _ h => ⟨fun z => by
    have l : (aeval (R := k) x).range ≤ (integralClosure K Ω).restrictScalars k := Algebra.adjoin_range_eq_range_aeval k x ▸ Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)
    have l' : adjoin k (A : Set Ω) ≤ (algebraicClosure K Ω).restrictScalars k := adjoin_le_iff.2 fun a m => mem_algebraicClosure_iff'.2 (isIntegral_of_forall_isIntegral_algebraMap (fun b => l b.2) (iA a m))
    exact (isIntegral_of_forall_isIntegral_algebraMap (A := adjoin k (A : Set Ω)) (fun b => mem_algebraicClosure_iff'.1 (l' b.2)) (Algebra.IsIntegral.isIntegral z)).isAlgebraic⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := by
    have := isAlgebraic_adjoin_iff_top.1 (al (adjoin k (Set.range x)) fun i => isIntegral_of_algebraMap_eq ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ rfl)
    have := d2.trans ((trdeg_le_of_injective (val _) Subtype.val_injective).trans ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans Cardinal.mk_range_le))
    rw [Cardinal.mk_fin] at this
    exact ⟨d - 2, by norm_cast at this; omega⟩
  exact ⟨n, x, xA, hx, hA, al⟩
set_option maxHeartbeats 600000 in
theorem genericFibreSurjective_of (sc : LineHasNoCover) : GenericFibreSurjective := by
  rintro k Ω G _ _ _ _ _ _ _ _ A _ _ _ ρ hk rfl un d2
  obtain ⟨n, x, xA, hx, hA, al⟩ := exists_noether_normalization_adjoin_finset A d2
  obtain ⟨⟨_, h, rfl⟩, h0, hh⟩ := exists_ne_zero_eq_conjugate_sub_mul_isIntegral A fun a m => hA a (isIntegral_of_algebraMap_eq ⟨a, Algebra.subset_adjoin m⟩ rfl)
  obtain ⟨c, hc⟩ := exists_shear_eval_cons_ne_zero (h := h) fun z => h0 (Subtype.ext (by simp [z]))
  obtain ⟨tr, hy⟩ := transcendental_add_smul_and_tail_independent hx c
  have vF : x 0 + c • x 1 ∈ adjoin k (A : Set Ω) := algebra_adjoin_le_adjoin _ _ (add_mem (xA 0) (Subalgebra.smul_mem _ (xA 1) c))
  obtain ⟨v, hv⟩ : ∃ v, v = x 0 + c • x 1 := ⟨_, rfl⟩
  rw [← hv] at tr hy vF
  replace hv : x 0 = v - algebraMap k Ω c * x 1 := by rw [hv, Algebra.smul_def, add_sub_cancel_right]
  have : Algebra.IsAlgebraic (adjoin k⟮v⟯ (Set.range (Fin.tail x))) Ω := by
    have t : ∀ i, IsIntegral (adjoin k⟮v⟯ (Set.range (Fin.tail x))) (x (Fin.succ i)) := fun i => isIntegral_of_algebraMap_eq ⟨Fin.tail x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ rfl
    have : IsScalarTower k (adjoin k⟮v⟯ (Set.range (Fin.tail x))) Ω := .of_algebraMap_eq fun _ => rfl
    refine al _ (Fin.cases ?_ t)
    rw [hv]
    exact (isIntegral_algebraMap (R := k⟮v⟯) (x := AdjoinSimple.gen k v)).tower_top.sub ((isIntegral_algebraMap (R := k)).tower_top.mul (t 0))
  have := algebraicClosure.isAlgClosure k⟮v⟯ Ω
  have := IsAlgClosure.isAlgClosed k⟮v⟯ (K := algebraicClosure k⟮v⟯ Ω)
  obtain ⟨v', hv'⟩ : ∃ v' : algebraicClosure k⟮v⟯ Ω, v'.1 = v := ⟨algebraMap k⟮v⟯ _ (AdjoinSimple.gen k v), rfl⟩
  have mp : ∀ z : algebraicClosure k⟮v⟯ Ω, z ∈ k⟮v'⟯ ↔ z.1 ∈ k⟮v⟯ := fun z => by
    have := adjoin_map k {v'} ((val _).restrictScalars k)
    rw [Set.image_singleton, show (val _).restrictScalars k v' = v from hv'] at this
    exact ⟨fun m => this.le ⟨z, m, rfl⟩, fun m => let ⟨w, a, b⟩ := this.ge m; (Subtype.ext b : w = z) ▸ a⟩
  have : Algebra.IsAlgebraic k⟮v'⟯ (algebraicClosure k⟮v⟯ Ω) := ⟨fun z => (isIntegral_of_forall_isIntegral_algebraMap (A := k⟮v⟯) (fun a => isIntegral_of_algebraMap_eq ⟨algebraMap _ _ a, (mp _).2 a.2⟩ rfl) ((algebraicClosure.isAlgebraic k⟮v⟯ Ω).isAlgebraic z).isIntegral).isAlgebraic⟩
  have : IsAlgClosure (adjoin k (A : Set Ω)) Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois (adjoin k (A : Set Ω)) Ω := {}
  obtain ⟨N, cN, hN⟩ := exists_closed_subgroup_mem_iff_lifts_to_ker (K := k⟮v'⟯) (L := algebraicClosure k⟮v⟯ Ω) ρ Subtype.val
  have top := sc k _ v' N hk cN fun V hV m s ie => by
    obtain ⟨u, hu⟩ := exists_valuation_sub_algebraMap_lt_one₃ hV m
    obtain ⟨b, hb⟩ := hc u
    obtain ⟨B, r, g, b1, b2, b3, b4⟩ := exists_lift_compatible_with_specialization hy (fun i => algebraMap k _ (b i)) s.toRingEquiv fun a => s.commutes ⟨algebraMap _ _ a, (mp _).2 a.2⟩
    have gk : ∀ a, g (algebraMap k Ω a) = algebraMap k Ω a := fun a => (b2 (algebraMap k _ a)).1.trans (congrArg Subtype.val ((s.restrictScalars k).commutes a))
    have gv : g v = v := hv' ▸ (b2 v').1.trans (congrArg Subtype.val (s.commutes (AdjoinSimple.gen k v')))
    have gx : ∀ i, g (x i) = x i := Fin.cases (by rw [hv, map_sub, map_mul, gk, gv]; exact congrArg (v - _ * ·) (b3 0).1) fun i => (b3 i).1
    have kB : ∀ a, ∃ m, r ⟨algebraMap k Ω a, m⟩ = algebraMap k _ a := fun a => (b2 (algebraMap k _ a)).2
    have xB : ∀ i, ∃ m, V.valuation (r ⟨x i, m⟩ - algebraMap k _ (Fin.cons (α := fun _ => k) (u - c * b 0) b i)) < 1 := Fin.cases (by
      obtain ⟨m1, e1⟩ := (b2 v').2
      obtain ⟨m2, e2⟩ := kB c
      obtain ⟨m3, e3⟩ := (b3 0).2
      have e : x 0 = (⟨_, m1⟩ - ⟨_, m2⟩ * ⟨_, m3⟩ : B).1 := hv.trans (congrArg (· - _) hv'.symm)
      refine ⟨e ▸ Subtype.prop _, ?_⟩
      rw [show (⟨x 0, _⟩ : B) = _ from Subtype.ext e, map_sub r, map_mul r, e1, e2, e3, Fin.cons_zero, map_sub (algebraMap k _), map_mul (algebraMap k _), ← IsScalarTower.algebraMap_apply, sub_sub_sub_cancel_right]
      exact hu) fun i => ⟨(b3 i).2.1, by rw [show r ⟨x i.succ, _⟩ = _ from (b3 i).2.2, Fin.cons_succ, ← IsScalarTower.algebraMap_apply, sub_self, map_zero]; exact zero_lt_one⟩
    obtain ⟨gF, M, M1, M2⟩ := integralNormalization_loc hV hA hh ie b1 b4 gk gx kB xB hb
    exact (hN _).2 ⟨.ofRingEquiv (f := g) fun z => gF _ z.2, un M M1 _ M2, fun z => (b2 z).1⟩
  refine ⟨v, vF, tr, fun g => ?_⟩
  let g1 : Ω ≃ₐ[k⟮v⟯] Ω := .ofRingEquiv (f := g.toRingEquiv) fun a => g.commutes ⟨a.1, adjoin_simple_le_iff.2 vF a.2⟩
  obtain ⟨g2, hg⟩ := exists_restrict_algebraicClosure g1
  obtain ⟨t, t1, t2⟩ := (hN _).1 <| top.ge (Subgroup.mem_top (AlgEquiv.ofRingEquiv (f := g2) fun a => SetCoe.ext ((hg a.1).trans (g1.commutes ⟨a.1.1, (mp _).1 a.2⟩))))
  refine ⟨t⁻¹ * g, by rw [map_mul, map_inv, t1, inv_one, one_mul], fun z o => t.symm_apply_eq.2 ?_⟩
  exact ((t2 ⟨z, mem_algebraicClosure_iff.2 o⟩).trans (hg _)).symm
end ProPGrothendieck.IR.SingleIrreducibleLayer
