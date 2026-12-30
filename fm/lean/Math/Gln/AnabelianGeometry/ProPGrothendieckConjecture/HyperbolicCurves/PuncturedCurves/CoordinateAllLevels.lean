import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CoordinateOneLevel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
theorem u1_x {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (P : Place k F) {S : Set (Place k F)} (fS : S.Finite) (n : P ∉ S) : ∃ (x : F) (B : Finset k), ord P x = 1 ∧ 0 ∉ B ∧
      ∀ Q : Place k F, ∀ c ∉ B, 1 ≤ ord Q (x - algebraMap k F c) → ord Q (x - algebraMap k F c) = 1 ∧ Q ∉ S := by
  classical
  have := infinite_places (k := k) (F := F)
  obtain ⟨T, t1, t2⟩ := (fS.insert P).infinite_compl.exists_subset_card_eq (2 * gen k F)
  obtain ⟨D, d, e⟩ : ∃ D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F, deg D = T.card ∧ ∀ R, D R = if R ∈ T then 1 else 0 :=
    ⟨_, PadicSimpsonCocycles.deg_sum_single_one_eq_card T id, fun R => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]⟩
  have d' : deg (D + Finsupp.single P 1) = T.card + 1 := by rw [deg_add, deg_single, d]
  have a := (riemann_roch_of_large_deg (D := D) (by omega)).2
  have b := (riemann_roch_of_large_deg (D := D + Finsupp.single P 1) (by omega)).2
  have := riemannRochSpace_finiteDimensional D
  obtain ⟨r, m, o⟩ := SetLike.not_le_iff_exists.1 fun l : RiemannRochSubspace₄ (D + Finsupp.single P 1) ≤ RiemannRochSubspace₄ D => by
    have := Submodule.finrank_mono l
    rw [dim_eq_finrank_riemannRochSpace] at a b
    omega
  rw [mem_riemannRochSpace_iff₆] at m o
  push Not at o
  obtain ⟨r0, R, o⟩ := o
  have m := m.resolve_left r0
  simp only [Finsupp.add_apply, Finsupp.single_apply, e] at m o
  have t3 : ∀ Q ∈ T, Q ≠ P ∧ Q ∉ S := fun Q h => by simpa using t1 h
  have x1 : ord P r⁻¹ = 1 := by rw [ord_inv]; have := m R; have := t3 R; grind
  have fB : {c | c ≠ 0 ∧ ∃ Q ∈ S ∪ Function.support fun V : Place k F => formOrder₂ V (dx k F r⁻¹), Q.1.valuation (r⁻¹ - algebraMap k F c) < 1}.Finite :=
    ((fS.union (finite_support_ordw _)).biUnion fun Q _ => Set.Subsingleton.finite (s := {c | Q.1.valuation (r⁻¹ - algebraMap k F c) < 1}) fun c u c' u' => by
      have := Q.1.valuation.map_sub_lt u' u
      rw [sub_sub_sub_cancel_left, ← map_sub, val_lt_one_iff, ord_const, map_eq_zero, sub_eq_zero] at this
      exact this.resolve_right (by omega)).subset fun c ⟨_, Q, a, b⟩ => Set.mem_biUnion a b
  refine ⟨r⁻¹, fB.toFinset, x1, by simp, fun Q c u l => ?_⟩
  by_cases c0 : c = 0
  · rw [c0, map_zero, sub_zero, ord_inv] at l ⊢
    have := m Q
    have := t3 Q
    grind
  · have q := fun h => u (fB.mem_toFinset.2 ⟨c0, Q, h, (val_lt_one_iff _ _).2 (.inr l)⟩)
    have z : formOrder₂ Q (dx k F r⁻¹) = 0 := by_contra fun h => q (.inr h)
    have := (ordw_dx_eq_ord_sub_one Q (f := r⁻¹ - algebraMap k F c) (by omega)).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    exact ⟨by omega, fun h => q (.inl h)⟩
theorem u1_int {A Ω Ω' : Type} [Field A] [Field Ω] [Field Ω'] [Algebra A Ω] [Algebra.IsAlgebraic A Ω] (E : Subfield Ω') (j : Ω →+* Ω') (h : ∀ a, j (algebraMap A Ω a) ∈ E) (f : Ω) :
    IsIntegral E (j f) := (Algebra.IsIntegral.isIntegral (R := A) f).map_of_comp_eq ((j.comp (algebraMap A Ω)).codRestrict E h) j (by ext; rfl)
theorem u1_rng {A Ω Ω' : Type} [Field A] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra A Ω] [Algebra.IsAlgebraic A Ω] (j j' : Ω →+* Ω') (h : ∀ a, j' (algebraMap A Ω a) = j (algebraMap A Ω a)) :
    ∃ σ : Ω →+* Ω, ∀ f, j (σ f) = j' f := by
  have : IsAlgClosed j.fieldRange := .of_ringEquiv _ _ j.rangeRestrictFieldEquiv
  have m : ∀ f, j' f ∈ j.fieldRange := fun f => by
    have i := u1_int j.fieldRange j' (fun a => ⟨_, (h a).symm⟩) f
    obtain ⟨b, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))
    exact e ▸ b.2
  exact ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp (j'.codRestrict _ m), fun f => congrArg Subtype.val (j.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m f⟩)⟩
theorem continuous_commutator_left {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (u : Γ) : Continuous fun θ => θ * u * θ⁻¹ * u⁻¹ := by fun_prop
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] {y : Ω'}
theorem u1_set (ht : Transcendental Ω y) [Algebra.IsAlgebraic Ω⟮y⟯ Ω'] (s : Ω ≃+* Ω) : ∃ (_ : Algebra (RatFunc Ω) Ω') (_ : IsScalarTower Ω (RatFunc Ω) Ω') (_ : Algebra.IsAlgebraic (RatFunc Ω) Ω')
    (τ : Ω' ≃+* Ω'), algebraMap (RatFunc Ω) Ω' RatFunc.X = y ∧ (∀ a, τ (algebraMap Ω Ω' a) = algebraMap Ω Ω' (s a)) ∧ τ y = y := by
  let φ := RatFunc.algEquivOfTranscendental y ht
  let i : Algebra (RatFunc Ω) Ω' := ((algebraMap Ω⟮y⟯ Ω').comp φ.toRingEquiv.toRingHom).toAlgebra
  have l : IsScalarTower Ω (RatFunc Ω) Ω' := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap Ω⟮y⟯ Ω' (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have a : Algebra.IsAlgebraic (RatFunc Ω) Ω' := ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := Ω⟮y⟯) z).map_of_comp_eq φ.symm.toRingEquiv.toRingHom (.id _)
    (RingHom.ext fun u => congrArg (algebraMap Ω⟮y⟯ Ω') (φ.apply_symm_apply u))).isAlgebraic⟩
  have : IsAlgClosure (RatFunc Ω) Ω' := ⟨inferInstance, a⟩
  have hy : algebraMap (RatFunc Ω) Ω' RatFunc.X = y := RatFunc.algEquivOfTranscendental_X ..
  let σ : RatFunc Ω ≃+* RatFunc Ω := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv s)
  have e : ∀ q : Polynomial Ω, σ (algebraMap _ _ q) = algebraMap (Polynomial Ω) _ (q.map (s : Ω →+* Ω)) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  refine ⟨i, l, a, IsAlgClosure.equivOfEquiv Ω' Ω' σ, hy, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply Ω (RatFunc Ω) Ω', IsScalarTower.algebraMap_apply Ω (RatFunc Ω) Ω', IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg _ (by simpa using e (.C c))
  · rw [← hy, IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg _ (by simpa using e .X)
theorem u1_core [CharZero Ω] [IsAlgClosed Ω] (r1 : R1') (ht : Transcendental Ω y) (A : Subfield Ω) [Algebra.IsAlgebraic A Ω] {E : Subfield Ω'} (hE : E = Subfield.closure (insert y (algebraMap Ω Ω' '' A)))
    [Algebra.IsAlgebraic E Ω'] (V : ValuationSubring Ω) (q : ∀ n : ℕ, (n : Ω)⁻¹ ∈ V) (B : Finset Ω) (hB : ∀ b ∈ B, b ∈ V ∧ ∀ b' ∈ B, V.valuation (b - b') < 1 → b = b') (bA : ∀ b ∈ B, b ∈ A)
    (s : Ω ≃+* Ω) (hs : ∀ a ∈ V, V.valuation (s a - a) < 1) (sA : ∀ a ∈ A, s a = a) (T : Set Ω') (hT : ∀ R : ValuationSubring Ω', (∀ a ∈ V, algebraMap Ω Ω' a ∈ R ∧ ¬ R.valuation (y - algebraMap Ω Ω' a) < 1) →
      y ∈ R → ∀ z ∈ T, z ∈ R ∧ ∀ σ : Ω' ≃ₐ[E] Ω', R.valuation (σ z - z) < 1 → σ z = z) : ∃ τ : Ω' ≃+* Ω', (∀ a, τ (algebraMap Ω Ω' a) = algebraMap Ω Ω' (s a)) ∧ ∀ z, unramifiedOverPuncturedLine y B z →
      (z ∈ T → τ z = z) ∧ ∀ δ : Ω' ≃+* Ω', (∀ a, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) → δ y = y → τ (δ (τ.symm (δ.symm z))) = z := by
  classical
  have le : ∀ F : Subfield Ω', y ∈ F → (∀ a ∈ A, algebraMap Ω Ω' a ∈ F) → E ≤ F := fun F a b => hE ▸ Subfield.closure_le.2 (Set.insert_subset a (by rintro _ ⟨x, m, rfl⟩; exact b x m))
  have mk : ∀ δ : Ω' ≃+* Ω', (∀ a ∈ A, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) → δ y = y → ∃ σ : Ω' ≃ₐ[E] Ω', σ.toRingEquiv = δ := fun δ a b =>
    ⟨.ofRingEquiv (f := δ) fun z => le (RingHom.eqLocusField δ.toRingHom (.id _)) b a z.2, rfl⟩
  have fy : ∀ σ : Ω' ≃ₐ[E] Ω', σ y = y := fun σ => σ.commutes ⟨y, hE ▸ Subfield.subset_closure (.inl rfl)⟩
  have fA : ∀ σ : Ω' ≃ₐ[E] Ω', ∀ a ∈ A, σ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a := fun σ a m => σ.commutes ⟨_, hE ▸ Subfield.subset_closure (.inr ⟨a, m, rfl⟩)⟩
  have kp : ∀ (σ : Ω' ≃ₐ[E] Ω') a, ∃ b, algebraMap Ω Ω' b = σ (algebraMap Ω Ω' a) := fun σ a =>
    let ⟨u, h⟩ := u1_rng (A := A) (algebraMap Ω Ω') ((σ : Ω' →+* Ω').comp (algebraMap Ω Ω')) fun a => fA σ a a.2; ⟨_, h a⟩
  have : Algebra.IsAlgebraic Ω⟮y⟯ Ω' := isAlgebraic_intermediateField_of_algebraMap_mem (A := E) _ fun z => le Ω⟮y⟯.toSubfield (mem_adjoin_simple_self _ _) (fun a _ => Ω⟮y⟯.algebraMap_mem a) z.2
  obtain ⟨_, _, _, τ, hy, t1, t2⟩ := u1_set ht s
  obtain ⟨τ, rfl⟩ := mk τ (fun a m => by rw [t1, sA a m]) t2
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω Ω').injective
  have := (isGalois_and_compactSpace_of_isAlgClosed E Ω').2
  have cl : ∀ (F : (Ω' ≃ₐ[E] Ω') → Ω' ≃ₐ[E] Ω') z, Continuous F → IsClosed {σ | F σ z = z} := fun F z c =>
    ((MulAction.stabilizer (Ω' ≃ₐ[E] Ω') z).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral z)).preimage c
  let Z : Finset {z // unramifiedOverPuncturedLine y B z} → Set (Ω' ≃ₐ[E] Ω') := fun S => (⋂ a, {σ | (τ⁻¹ * σ) (algebraMap Ω Ω' a) = algebraMap Ω Ω' a}) ∩ ⋂ z ∈ S, ((⋂ _ : z.1 ∈ T, {σ | σ z.1 = z.1}) ∩
    ⋂ δ : Ω' ≃ₐ[E] Ω', ⋂ _ : ∀ a, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a, {σ | (σ * δ * σ⁻¹ * δ⁻¹) z.1 = z.1})
  have cZ : ∀ S, IsClosed (Z S) := fun S => (isClosed_iInter fun a => cl _ _ (continuous_const_mul _)).inter (isClosed_iInter fun z => isClosed_iInter fun _ =>
    (isClosed_iInter fun _ => cl id _ continuous_id).inter (isClosed_iInter fun δ => isClosed_iInter fun _ => cl _ _ (continuous_commutator_left δ)))
  suffices ne : ∀ S, (Z S).Nonempty by
    obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z (fun S S' => ⟨S ∪ S', Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left Finset.subset_union_left),
      Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left Finset.subset_union_right)⟩) ne (fun S => (cZ S).isCompact) cZ
    simp only [Z, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hθ
    refine ⟨θ.toRingEquiv, fun a => (τ.symm_apply_eq.1 ((hθ ∅).1 a)).trans (t1 a), fun z u => ?_⟩
    obtain ⟨a, b⟩ := (hθ {⟨z, u⟩}).2 _ (Finset.mem_singleton_self _)
    refine ⟨a, fun δ d1 d2 => ?_⟩
    obtain ⟨δ, rfl⟩ := mk δ (fun a _ => d1 a) d2
    exact b δ d1
  intro S
  have fO : (⋃ x ∈ S, Set.range fun σ : Ω' ≃ₐ[E] Ω' => σ x.1).Finite := S.finite_toSet.biUnion fun x _ => ((minpoly E x.1).rootSet_finite Ω').subset (by
    rintro _ ⟨σ, rfl⟩
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
  have st : ∀ σ : Ω' ≃ₐ[E] Ω', ∀ z ∈ ⋃ x ∈ S, Set.range fun σ : Ω' ≃ₐ[E] Ω' => σ x.1, σ z ∈ ⋃ x ∈ S, Set.range fun σ : Ω' ≃ₐ[E] Ω' => σ x.1 := fun σ z m => by
    obtain ⟨x, o, ρ, rfl⟩ := Set.mem_iUnion₂.1 m
    exact Set.mem_biUnion o ⟨σ * ρ, rfl⟩
  have gm : ∀ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∃ σ : Ω' ≃ₐ[E] Ω', σ.toRingEquiv = γ.toRingEquiv := fun γ => mk _ (fun a _ => (γ.restrictScalars Ω).commutes a) (hy ▸ γ.commutes _)
  obtain ⟨g, R, a1, a2, a3⟩ := u1_lev hy r1 V q B hB s hs τ.toRingEquiv t1 t2 fO (fun z m W w1 c w2 w3 δ d1 d2 d3 => by
      obtain ⟨x, -, σ, rfl⟩ := Set.mem_iUnion₂.1 m
      obtain ⟨c', e⟩ := kp σ⁻¹ c
      replace e : σ (algebraMap Ω Ω' c') = algebraMap Ω Ω' c := σ.eq_symm_apply.1 e
      refine σ.symm_apply_eq.1 (x.2 (W.comap (σ : Ω' →+* Ω')) (fun a => let ⟨b, h⟩ := kp σ a; show σ _ ∈ W from h ▸ w1 b) c'
        (fun o => w2 ((algebraMap Ω Ω').injective ((fA σ c' (bA c' o)).symm.trans e) ▸ o)) ((u1_cm _ _ _).2 (by rwa [← e, ← fy σ, ← map_sub] at w3))
        (σ.symm.toRingEquiv * δ * σ.toRingEquiv) (fun a => σ.symm_apply_eq.2 (let ⟨b, h⟩ := kp σ a; show δ (σ _) = _ from h ▸ d1 b))
        (σ.symm_apply_eq.2 (show δ (σ y) = _ by rw [fy, d2])) fun w => show σ (σ.symm (δ (σ w))) ∈ W ↔ σ w ∈ W by rw [σ.apply_symm_apply, d3]))
    (fun z m => ⟨st τ z m, st τ⁻¹ z m⟩) fun γ z m => let ⟨σ, e⟩ := gm γ; (RingEquiv.congr_fun e z : σ z = γ z) ▸ st σ z m
  obtain ⟨g', e⟩ := gm g
  have e1 : ∀ z, g' z = g z := RingEquiv.congr_fun e
  have e2 : ∀ z, g'.symm z = g.symm z := fun z => g'.symm_apply_eq.2 (by rw [e1, g.apply_symm_apply])
  refine ⟨g' * τ, Set.mem_iInter.2 fun a => τ.symm_apply_eq.2 ((e1 _).trans ?_), Set.mem_iInter₂.2 fun z m => ?_⟩
  · exact (congrArg g (t1 a)).trans (((g.restrictScalars Ω).commutes _).trans (t1 a).symm)
  obtain ⟨b1, b2⟩ := a3 z (Set.mem_biUnion m ⟨1, rfl⟩)
  refine ⟨Set.mem_iInter.2 fun o => (hT R a1 a2 z o).2 _ (show R.valuation (g' (τ z) - z) < 1 from e1 _ ▸ b1 (hT R a1 a2 z o).1), Set.mem_iInter₂.2 fun δ d => ?_⟩
  obtain ⟨γ, h⟩ := u1_lin hy δ.toRingEquiv d (fy δ)
  show g' (τ (δ (τ.symm (g'.symm (δ.symm z.1))))) = z.1
  rw [e1, e2, show δ.symm z.1 = γ.symm z.1 from δ.symm_apply_eq.2 ((γ.apply_symm_apply _).symm.trans (h _))]
  exact (congrArg (fun w => g (τ w)) (h _).symm).trans (b2 γ)
end ProPGrothendieck.HyperbolicCurves
