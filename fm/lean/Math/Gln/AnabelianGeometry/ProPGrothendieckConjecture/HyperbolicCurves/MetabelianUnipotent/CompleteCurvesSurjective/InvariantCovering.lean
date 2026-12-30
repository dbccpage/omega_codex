import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.CompleteCurvesSurjective
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.TwistExample

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SurfaceGroupOuterActions
theorem exists_covering_models_over_finite_extension (k : Type) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω]
    {L L' : IntermediateField K Ω} (c : ProPGrothendieck.Cv L ∅) (c' : ProPGrothendieck.Cv L' ∅) (l : L ≤ L') : ∃ (A : IntermediateField k Ω) (M M' : IntermediateField A Ω), Module.Finite k A ∧ M ≤ M' ∧ ProPGrothendieck.Cv M ∅ ∧ ProPGrothendieck.Cv M' ∅ ∧
      adjoin K (M : Set Ω) = L ∧ adjoin K (M' : Set Ω) = L' := by
  classical
  obtain ⟨⟨S, hS⟩, d, -, _, -⟩ := c
  obtain ⟨B, hB, sb⟩ : ∃ B : Finset Ω, adjoin K (B : Set Ω) = L' ∧ S ⊆ B := by
    obtain ⟨B, hB⟩ := c'.1
    exact ⟨S ∪ B, by rw [Finset.coe_union, adjoin_union, hS, hB, sup_eq_right.2 l], Finset.subset_union_left⟩
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ adjoin k (B : Set Ω), Algebra.IsAlgebraic k A ∧ ∀ x ∈ adjoin k (B : Set Ω), IsAlgebraic k x → x ∈ A := ⟨adjoin k (B : Set Ω) ⊓ algebraicClosure k Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  have : Algebra.EssFiniteType k (extendScalars le) := essFiniteType_iff.2 (show ((extendScalars le).restrictScalars k).FG from ⟨B, rfl⟩)
  obtain ⟨x, xb, ht⟩ : ∃ x ∈ S, Transcendental K x := by
    by_contra! hn
    have : Algebra.IsAlgebraic K L := hS ▸ isAlgebraic_adjoin fun y o => (not_not.1 (hn y o) : IsAlgebraic _ _).isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans d)
  have t1 : Algebra.trdeg A Ω = 1 := by
    have e1 := trdeg_add_eq k A (A := Ω)
    have e2 := trdeg_add_eq k K (A := Ω)
    rw [trdeg_eq_zero (R := k), zero_add] at e1 e2
    rw [e1, ← e2, ← klT (L := L), d]
  have q : ∀ T ⊆ B, x ∈ T → ProPGrothendieck.Cv (adjoin A (T : Set Ω)) ∅ := fun T s m => by
    obtain ⟨t2, t3⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem t1 (adjoin A (T : Set Ω)) (subset_adjoin _ _ m) fun o => ht ((o.restrictScalars k).tower_top K)
    exact ⟨⟨T, rfl⟩, t2, bot_unique fun y u => ⟨⟨y, a _ ((adjoin_le_iff.2 fun z o => subset_adjoin k (B : Set Ω) (s o) : adjoin A (T : Set Ω) ≤ extendScalars le) y.2)
      ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars k)⟩, rfl⟩, t3, Set.finite_empty⟩
  have ak : ∀ y : A, y.1 ∈ (⊥ : IntermediateField K Ω) := fun y => by
    have m : y.1 ∈ L' := (le.trans (adjoin_le_iff.2 fun z o => hB.le (subset_adjoin _ _ o) : _ ≤ L'.restrictScalars k)) y.2
    obtain ⟨z, e⟩ := mem_bot.1 (c'.2.2.1.le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 ((isAlgebraic_iff.1 (al.1 y)).tower_top K)) : (⟨_, m⟩ : L') ∈ _))
    exact mem_bot.2 ⟨z, congrArg Subtype.val e⟩
  have r : ∀ T : Set Ω, adjoin K (adjoin A T : Set Ω) = adjoin K T := fun T => le_antisymm (adjoin_le_iff.2 (adjoin_le_iff.2 (subset_adjoin K T) :
    adjoin A T ≤ (adjoin K T).toSubfield.toIntermediateField fun y => (bot_le : ⊥ ≤ adjoin K T) (ak y))) (adjoin.mono _ _ _ (subset_adjoin _ _))
  exact ⟨A, _, _, finite_of_isAlgebraic_of_essFiniteType k A (extendScalars le), adjoin.mono _ _ _ sb, q S sb xb, q B le_rfl (sb xb), (r _).trans hS, (r _).trans hB⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem nonhyperelliptic_model_transfer {L : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {h : Ge L →* Q} (G : IsProPCurveGroup p ∅ h) {A : IntermediateField ℚ_[p] X.Ω} [Module.Finite ℚ_[p] A] {M : IntermediateField A X.Ω}
    (cw : ProPGrothendieck.Cv M ∅) (eL : adjoin (Qb p) (M : Set X.Ω) = L) : ∃ k : Ge M →* Q, Continuous k ∧ Function.Surjective k ∧ k.ker = MaxProPUnramifiedKernel M ∅ p ∧ ((∀ t : L, Module.finrank (Qb p)⟮t⟯ L ≠ 2) →
      ∀ t ∈ M ⊔ algebraicClosure A X.Ω, (adjoin A {t} ⊔ algebraicClosure A X.Ω).relfinrank (M ⊔ algebraicClosure A X.Ω) ≠ 2) ∧ ∀ v : Ge M, ∃ u : Ge L, (∀ x, v.1 x = u.1 x) ∧ k v = h u := by
  have := G.1.2.2.2.1
  have := cw.2.2.2.1
  have := charZero_ambientField (X := X)
  have al : ∀ x : X.Ω, IsAlgebraic (Qb p) x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars ℚ_[p]).tower_top A, fun o => (o.restrictScalars ℚ_[p]).tower_top _⟩
  have pl : ∀ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants (Qb p) V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M X.Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : X.Ω ≃ₐ[M] X.Ω, (∀ a, s (algebraMap (Qb p) X.Ω a) = algebraMap _ X.Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id X.Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := ∅) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ t, ρ t ∈ MaxProPUnramifiedKernel M ∅ p ↔ t ∈ MaxProPUnramifiedKernel L ∅ p := fun t => by
    have r3 : ρ ⁻¹' klJ M ∅ = klJ L ∅ := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' Iff.rfl
    rw [klP, klP]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  let e := MulEquiv.ofBijective ρ ⟨r2, r5⟩
  have ke : ∀ u, h.comp e.symm.toMonoidHom (ρ u) = h u := fun u => congrArg h (e.symm_apply_apply u)
  refine ⟨h.comp e.symm.toMonoidHom,
    G.2.1.comp (r1.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)), G.2.2.1.comp e.symm.surjective,
    Subgroup.ext (r5.forall.2 fun t => by rw [nu, MonoidHom.mem_ker, ke, ← G.2.2.2, MonoidHom.mem_ker]), fun nh t m o => ?_, r5.forall.2 fun u => ⟨u, r0 u, ke u⟩⟩
  have b : (M ⊔ algebraicClosure A X.Ω).toSubfield = L.toSubfield := by rw [← eL, ← adjoin_sup_algebraicClosure_toSubfield A al, adjoin_self]
  have m' : t ∈ L := b.le m
  refine nh ⟨t, m'⟩ ?_
  rw [← relfinrank_top_right, ← relfinrank_map_map _ _ L.val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← o, relfinrank, relfinrank, b, adjoin_sup_algebraicClosure_toSubfield A al]
  rfl
theorem covering_unipotent_invariant {K Ω P Q : Type} [Field K] [Field Ω] [Algebra K Ω] {L L' : IntermediateField K Ω} (l : L' ≤ L) [Group P] [Group Q] [TopologicalSpace Q] {h : Ge L →* P} {h' : Ge L' →* Q} (su : Function.Surjective h)
    (ψ : P →* Q) (f : ∀ (u : Ge L) (u' : Ge L'), (∀ x, u.1 x = u'.1 x) → ψ (h u) = h' u') (s : Ω ≃ₐ[L] Ω) (s' : Ω ≃ₐ[L'] Ω) (κ : MulAut P) (κ' : MulAut Q) (a : ∀ x, IsAlgebraic K x → s x = s' x)
    (b : ∀ u v : Ge L, v.1 = s * u.1 * s⁻¹ → h v = κ (h u)) (c : ∀ u v : Ge L', v.1 = s' * u.1 * s'⁻¹ → h' v = κ' (h' u)) :
    ∃ γ, ∀ x, ∃ w d, (∀ f f' : MetabelianPolynomialFunctions (PadicAlgCl p) Q, f'.1 = f.1 ∘ κ' → w f = muE (ψ x) f') ∧ IsUnipotentPointProduct (muE (ψ (κ x))) γ d ∧ IsUnipotentPointProduct γ w d := by
  have n := Ge_normal₃ L
  have n' := Ge_normal₃ L'
  let j : (Ω ≃ₐ[L] Ω) → Ω ≃ₐ[L'] Ω := fun t => .ofRingEquiv (f := t.toRingEquiv) fun x => t.commutes ⟨x, l x.2⟩
  have g : j s * s'⁻¹ ∈ Ge L' := by
    have : s'⁻¹ * j s ∈ Ge L' := (mem_Ge_iff_fixes_algebraic L' _).2 fun x o => (congrArg _ (a x o)).trans (s'.symm_apply_apply x)
    simpa [mul_assoc] using n'.conj_mem _ this s'
  refine ⟨muE (h' ⟨_, g⟩), su.forall.2 fun u => ⟨muE (κ' (ψ (h u))), _, fun l l' o => ?_, mu_mu rfl, mu_mu ?_⟩⟩
  · show l.1 _ = l'.1 _
    rw [o]; rfl
  · have m : j u ∈ Ge L' := (mem_Ge_iff_fixes_algebraic L' _).2 ((mem_Ge_iff_fixes_algebraic L _).1 u.2)
    rw [← b u ⟨_, n.conj_mem _ u.2 s⟩ rfl, f u ⟨_, m⟩ fun _ => rfl, f ⟨_, n.conj_mem _ u.2 s⟩ ⟨_, n'.conj_mem _ m (j s)⟩ fun _ => rfl, ← c ⟨_, m⟩ ⟨_, n'.conj_mem _ m s'⟩ rfl, ← map_mul, ← map_mul]
    exact congrArg h' (Subtype.ext (by simp [mul_assoc]))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem properCoveringExample_holds : ProPGrothendieck.HyperbolicCurves.ProperCoveringExample := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨Ω, _, _, _, -, M, -, -, -, cv, -⟩ := curveWithInvolutionExists_holds (Qb p) 0
    obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
    let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
    have := cv.2.2.2.1
    have d : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), cv.2.1, trdeg_eq_zero (R := M), add_zero]
    exact ⟨{ Ω := Ω, dim := d, ζ := ζ, ep := hζ }, (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental⟩
  obtain ⟨M, _, g6, gn, nh⟩ := exists_genus_ge_six_not_hyperelliptic hw
  obtain ⟨Y, h, rfl, G⟩ := f2_grp hp (by omega) gn
  obtain ⟨L, li, la, lx⟩ := mu_co Y
  have tw : ∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 12) (β := Ix Y.g) (by simp; omega)
    exact ⟨L ∘ e, li.comp e e.injective, fun _ => la _⟩
  have := G.1.2.2.2.1
  have := charZero_ambientField (X := X)
  intro H
  obtain ⟨u, r, n⟩ : ∃ (u : Ge M) (r : X.Ω), u.1 r ≠ r := by
    by_contra! n
    obtain ⟨u, e⟩ := G.2.2.1 (Y.a ⟨0, by omega⟩)
    rw [show u = 1 from Subtype.ext (AlgEquiv.ext (n u)), map_one] at e
    have a := la (.inl ⟨0, by omega⟩) 1 1
    rw [mul_one, e, show (L _).1 (Y.a _) = _ from lx _ (.inl _)] at a
    simp at a
  let U := (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) r).comap (Ge M).subtype
  have o : IsOpen (U : Set (Ge M)) := (isOpen_stabilizer_algEquiv _ r).preimage continuous_subtype_val
  obtain ⟨N, le, cv, hN⟩ := exists_curve_field_of_open_subgroup G.1 U o
  obtain ⟨_, gn'⟩ := exists_genus_of_curve cv
  obtain ⟨m, m1, m2, m3⟩ := (genusBasicProperties_holds _ N M _ gn').2 (inclusion le) fun e => by
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (G.1.2.1 ▸ one_ne_zero : Algebra.trdeg (Qb p) M ≠ 0)).transcendental
    exact notMem_bot_of_transcendental (fun a => ht ((isAlgebraic_algHom_iff _ (inclusion le).injective).1 a)) (e ▸ ⟨t, rfl⟩)
  obtain rfl := genus_unique₂ gn m2
  obtain ⟨Z, k, rfl, G'⟩ := f2_grp hp (by omega) gn'
  have := cv.2.2.2.1
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := N) (M' := M) 1 le
  obtain ⟨ψ, cψ, f⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G' (h.comp Γ) (G.2.1.comp c) fun t ht => G.2.2.2.ge (Subgroup.mem_sInf.2 fun V ⟨u1, u2, ⟨_, u3⟩, u4⟩ => Subgroup.mem_sInf.1 ht (V.comap Γ)
    ⟨u1.comap Γ, u2.preimage c, by rw [V.index_comap]; exact exists_eq_pow_of_dvd_prime_pow hq (u3 ▸ V.relIndex_dvd_index_of_normal _), fun W a b s d => u4 W a id _ fun x y => (show s.1 x = (Γ s).1 x from e s x) ▸ d x y⟩)
  obtain ⟨E, M', N', fin, le', c1, c2, e1, e2⟩ := exists_covering_models_over_finite_extension ℚ_[p] G.1 cv le
  obtain ⟨h', a1, a2, a3, a4, a5⟩ := nonhyperelliptic_model_transfer G c1 e1
  obtain ⟨k', b1, b2, b3, -, b5⟩ := nonhyperelliptic_model_transfer G' c2 e2
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have R := H p E X.Ω Z.Q Y.Q N' M' k' h' (fun x => muE (ψ x)) hp (vs_holds₂ p ℚ_[p] E (fg_top_iff.2 inferInstance) subPadic_self) c2 c1 b1 b2 b3 a1 a2 a3 (a4 nh) tw (fun _ _ => mu_mu (map_mul ψ _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp cψ) (fun l a z => Subtype.ext (funext (G.2.2.1.forall.2 fun v => by
    have := compactSpace_Ge M
    have := U.quotient_finite_of_isOpen o
    obtain ⟨j, j0, -, b⟩ := U.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite v
    obtain ⟨t, ht⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := N) (v ^ j).1.toRingEquiv ((hN _).1 b)
    have d : l.1 (ψ (k t)) = 0 := z _
    rw [f, MonoidHom.comp_apply, show Γ t = v ^ j from Subtype.ext (AlgEquiv.ext fun x => (e t x).symm.trans (ht x)), map_pow] at d
    have := (congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l.1 x)) a) (h v) j)).symm.trans d
    exact (smul_eq_zero.1 this).resolve_left j0.ne'))) rfl (covering_unipotent_invariant le' b2 ψ fun v v' q => by
      obtain ⟨t, t1, t2⟩ := b5 v
      obtain ⟨t', t3, t4⟩ := a5 v'
      rw [t2, t4, f, MonoidHom.comp_apply, show Γ t = t' from Subtype.ext (AlgEquiv.ext fun x => (e t x).symm.trans ((t1 x).symm.trans ((q x).trans (t3 x))))])
  obtain ⟨K, ki, ka, -⟩ := mu_co Z
  choose l l1 l2 using fun j => R _ (continuous_metabelianPolynomialFunctions (K j)) (ka j)
  have : LinearIndependent (PadicAlgCl p) fun j i => (l j).1 (Sum.elim Y.a Y.b i) := Fintype.linearIndependent_iff.2 fun a b => Fintype.linearIndependent_iff.1 ki a (Subtype.ext (funext fun q => by
    have := A.additive_ext_generators (proP_su_group Y) Y.sf (f := fun y => ∑ j, a j * (l j).1 y) (f' := 0) (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_metabelianPolynomialFunctions _)) continuous_zero
      (fun x y => by simp only [l1 _ x y, mul_add, Finset.sum_add_distrib]) (by simp) (fun i => (Finset.sum_apply i _ _).symm.trans (congrFun b i)) (ψ q)
    refine (map_sum (muE q) _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this)
    exact congrArg (a j * ·) (l2 j q).symm))
  have := this.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  refine n ((hN u).2 fun z hz => ?_)
  obtain ⟨y, b⟩ := m3 (by omega) (by omega) ⟨z, hz⟩
  obtain rfl : y.1 = z := congrArg Subtype.val b
  exact u.1.commutes y
end ProPGrothendieck.HyperbolicCurves
