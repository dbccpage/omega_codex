import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial IntermediateField
theorem eval_mem_and_valuation_sub_lt_one {σ A Ω : Type} [CommRing A] [Field Ω] {W : ValuationSubring Ω} {u v : A →+* Ω} {x : σ → Ω} (m : ∀ i, x i ∈ W) (a : ∀ q, u q ∈ W) (h : ∀ q, W.valuation (u q - v q) < 1) (r : MvPolynomial σ A) :
    r.eval₂ u x ∈ W ∧ W.valuation (r.eval₂ u x - r.eval₂ v x) < 1 := by
  induction r using MvPolynomial.induction_on with
  | C q => simpa only [MvPolynomial.eval₂_C] using And.intro (a q) (h q)
  | add p q b c => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]; exact ⟨add_mem b.1 c.1, W.valuation.map_add_lt b.2 c.2⟩
  | mul_X p i b =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← sub_mul, map_mul]
    exact ⟨mul_mem b.1 (m i), mul_lt_one_of_lt_of_le b.2 (W.valuation_le_one ⟨_, m i⟩)⟩
theorem exists_eq_sum_coeff_mul_pow {R Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field Ω] [CharZero Ω] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω] (B : Finset Ω) : ∃ y, IsIntegral R y ∧
    (∀ N : Subfield Ω, (∀ r, algebraMap R Ω r ∈ N) → (B : Set Ω) ⊆ N → y ∈ N) ∧ ∃ N : Subfield Ω, (∀ r, algebraMap R Ω r ∈ N) ∧ (B : Set Ω) ⊆ N ∧
      ∀ z ∈ N, ∀ F : Subfield Ω, (∀ r, algebraMap R Ω r ∈ F) → ∃ c : Fin (minpoly R y).natDegree → Ω, (∀ i, c i ∈ F) ∧ z = ∑ i, c i * y ^ i.1 := by
  let := FractionRing.liftAlgebra R Ω
  have : CharZero (FractionRing R) := RingHom.charZero (algebraMap _ Ω)
  have : Algebra.IsAlgebraic (FractionRing R) Ω := IsFractionRing.comap_isAlgebraic_iff.1 ‹_›
  have f : ∀ F : Subfield Ω, (∀ r, algebraMap R Ω r ∈ F) → ∀ c, algebraMap (FractionRing R) Ω c ∈ F := fun F h c => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; exact div_mem (h a) (h b)
  have := finiteDimensional_adjoin (K := FractionRing R) (S := (B : Set Ω)) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨⟨w, m⟩, e⟩ := Field.exists_primitive_element (FractionRing R) (adjoin (FractionRing R) (B : Set Ω))
  replace e : (FractionRing R)⟮w⟯ = adjoin _ (B : Set Ω) := by simpa using congrArg lift e
  obtain ⟨d, d0, i⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) w).exists_integral_multiple
  have g := fun r => IsScalarTower.algebraMap_apply R (FractionRing R) Ω r ▸ IntermediateField.algebraMap_mem (FractionRing R)⟮d • w⟯ _
  refine ⟨d • w, i, fun N a b => Algebra.smul_def d w ▸ mul_mem (a d) ((adjoin_le_iff (T := N.toIntermediateField (f N a))).2 b m), (FractionRing R)⟮d • w⟯.toSubfield, g,
    adjoin_le_iff.1 (e.ge.trans (adjoin_simple_le_iff.2 (by simpa [Algebra.smul_def, d0] using mul_mem (inv_mem (g d)) (mem_adjoin_simple_self _ _)))), fun z o F h => ?_⟩
  rw [← (minpoly.monic i).natDegree_map (algebraMap R (FractionRing R)), ← minpoly.isIntegrallyClosed_eq_field_fractions' _ i]
  let P := adjoin.powerBasis (i.tower_top (A := FractionRing R))
  refine ⟨_, fun j => f F h (P.basis.repr ⟨z, o⟩ j), (congrArg Subtype.val (P.basis.sum_repr ⟨z, o⟩)).symm.trans ?_⟩
  rw [IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [P.basis_eq_pow, Algebra.smul_def (P.basis.repr _ j)]; rfl
theorem mem_place_independent_of_adjoin (bn : BertiniNoether₂) {k k' Ω σ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra k' Ω] [Finite σ] {t : Ω} {x : σ → Ω}
    (u : k[X] →+* k') (e : ∀ q, algebraMap k' Ω (u q) = aeval t q) (hx : AlgebraicIndependent k' x) (hb : IsTranscendenceBasis k fun o : Option σ => o.elim t x) (B : Finset Ω)
    (m : ∀ o : Option σ, o.elim t x ∈ adjoin k (B : Set Ω)) (H : ∀ γ : Ω ≃ₐ[k] Ω, γ t = t → ∃ s : Ω ≃+* Ω, (∀ z ∈ adjoin k (B : Set Ω), s z = z) ∧ ∀ c, γ (s (algebraMap k' Ω c)) = algebraMap k' Ω c) :
    ∃ Z : Set k, Z.Finite ∧ ∀ a : ℕ, (a : k) ∉ Z → ∀ z ∈ adjoin k (B : Set Ω), ∃ P : Prop, ∀ W : ValuationSubring Ω, (∀ c ∈ adjoin k (Set.range x), c ∈ W) → W.valuation (t - a) < 1 → (z ∈ W ↔ P) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨x0, n⟩ := AlgebraicIndependent.option_iff.1 hb.1
  replace n := transcendental_adjoin_iff.2 n
  have ui : Function.Injective u := (injective_iff_map_eq_zero u).2 fun q o => transcendental_iff.1 (hb.1.transcendental none) q ((e q).symm.trans (by rw [o, map_zero]))
  let := (MvPolynomial.map (σ := σ) u).toAlgebra
  let := (MvPolynomial.aeval (R := k') x).toRingHom.toAlgebra
  let := (MvPolynomial.eval₂Hom (aeval t : k[X] →ₐ[k] Ω).toRingHom x).toAlgebra
  have w : ∀ r, algebraMap _ Ω r = MvPolynomial.eval₂ (aeval t : k[X] →ₐ[k] Ω).toRingHom x r := fun _ => rfl
  have : IsScalarTower (MvPolynomial σ k[X]) (MvPolynomial σ k') Ω := .of_algebraMap_eq' (MvPolynomial.ringHom_ext (by simp [RingHom.algebraMap_toAlgebra, e]) (by simp [RingHom.algebraMap_toAlgebra]))
  have : FaithfulSMul (MvPolynomial σ k') Ω := (faithfulSMul_iff_algebraMap_injective ..).2 hx
  have : FaithfulSMul (MvPolynomial σ k[X]) Ω := (faithfulSMul_iff_algebraMap_injective ..).2 (by
    rw [IsScalarTower.algebraMap_eq _ (MvPolynomial σ k'), RingHom.coe_comp]; exact Function.Injective.comp hx (MvPolynomial.map_injective u ui))
  have : IsScalarTower k (MvPolynomial σ k[X]) Ω := .of_algebraMap_eq fun c => by simp [w]
  have : Algebra.IsAlgebraic (MvPolynomial σ k[X]) Ω := ⟨fun y => .of_ringHom_of_comp_eq (IsScalarTower.toAlgHom k _ Ω).rangeRestrict (RingHom.id Ω) ((hb.isAlgebraic.1 y).tower_top_of_subalgebra_le
    (Algebra.adjoin_le (by rintro _ ⟨_ | i, rfl⟩; exacts [⟨.C X, by simp [w]⟩, ⟨.X i, by simp [w]⟩]))) (AlgHom.rangeRestrict_surjective _) Function.injective_id rfl⟩
  have r : ∀ F : IntermediateField k Ω, (∀ o : Option σ, o.elim t x ∈ F) → ∀ r : MvPolynomial σ k[X], algebraMap _ Ω r ∈ F.toSubfield := fun F h r => MvPolynomial.eval₂_mem
    (fun _ _ => adjoin_simple_le_iff.2 (h none) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton k t))) fun i => h (some i)
  obtain ⟨y, y1, y2, N, n1, n2, n3⟩ := exists_eq_sum_coeff_mul_pow (R := MvPolynomial σ k[X]) B
  refine ⟨_, bn k k' _ u _ ui ((irreducible_optionEquivLeft_symm_map_iff u _).2 (irreducible_minpoly_map_of_conj y1 fun γ => ?_)), fun a o z b => ?_⟩
  · obtain ⟨s, s1, s2⟩ := H (γ.restrictScalars k) (by simpa [w] using γ.commutes (.C X))
    exact ⟨⟨γ.toRingEquiv.toRingHom.comp s.toRingHom, RingHom.congr_fun (f := (γ.toRingEquiv.toRingHom.comp s.toRingHom).comp (algebraMap (MvPolynomial σ k') Ω)) (MvPolynomial.ringHom_ext
      (by simpa [RingHom.algebraMap_toAlgebra] using s2) fun i => by simpa [RingHom.algebraMap_toAlgebra, show s (x i) = x i from s1 _ (m (some i))] using γ.commutes (.X i))⟩,
      congrArg γ (s1 y (y2 _ (r _ m) (subset_adjoin _ _)))⟩
  have f := minpoly.monic y1
  obtain ⟨ψ, p1, p2⟩ : ∃ ψ : MvPolynomial σ k[X] →+* adjoin k (Set.range x), Irreducible ((minpoly _ y).map ψ) ∧ ∀ q, (ψ q).1 = q.eval₂ ((algebraMap k Ω).comp (evalRingHom a)) x :=
    ⟨(x0.aevalEquivField.toRingEquiv.toRingHom.comp (algebraMap (MvPolynomial σ k) _)).comp (MvPolynomial.map (evalRingHom a)), by
      rw [← Polynomial.map_map, ← Polynomial.map_map]
      exact (MulEquiv.irreducible_iff (mapEquiv x0.aevalEquivField.toRingEquiv)).2 ((f.map _).irreducible_iff_irreducible_map_fraction_map.1 ((irreducible_optionEquivLeft_symm_map_iff _ _).1 (not_not.1 o))),
      fun q => (x0.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.eval₂_map ..)⟩
  obtain ⟨c, c1, rfl⟩ := (f.natDegree_map ψ).symm ▸ n3 z ((adjoin_le_iff (T := N.toIntermediateField fun c => IsScalarTower.algebraMap_apply k (MvPolynomial σ k[X]) Ω c ▸ n1 _)).2 n2 b) _
    (r ((adjoin k (Set.range x))⟮t⟯.restrictScalars k) (by
      rintro (_ | i); exacts [mem_adjoin_simple_self _ t, IntermediateField.algebraMap_mem (adjoin k (Set.range x))⟮t⟯ ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩]))
  obtain ⟨U, -, U1⟩ := existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen _ t) rfl a
  refine ⟨∀ i, ⟨c i, c1 i⟩ ∈ U, fun W h l => ?_⟩
  have h1 : ∀ c, algebraMap (adjoin k (Set.range x)) Ω c ∈ W := fun c => h c c.2
  have h0 : ∀ c, algebraMap k Ω c ∈ W := fun c => h _ (IntermediateField.algebraMap_mem _ c)
  have l0 := map_natCast (algebraMap k Ω) a ▸ l
  have l1 := map_natCast (algebraMap (adjoin k (Set.range x)) Ω) a ▸ l
  have g := eval_mem_and_valuation_sub_lt_one (u := (aeval t : k[X] →ₐ[k] Ω).toRingHom) (v := (algebraMap k Ω).comp (evalRingHom a)) (fun i => h _ (subset_adjoin _ _ ⟨i, rfl⟩)) (aeval_mem_valuationSubring₅ h0 (coordinate_mem_valuationSubring h0 l0)) (valuation_aeval_sub_eval_lt_one₆ h0 l0)
  have q := ProSigmaFreeGroups.by_i (fun r => (g r).1) y1
  rw [← U1 (W.comap (algebraMap _ Ω)) ⟨h1, by simpa using ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l1).resolve_left fun e => n (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap _)⟩]
  refine sum_mul_mem_valuationSubring_iff h1 l1 n (fun i => pow_mem q _) (coeffs_eq_zero_of_valuation_sum_pow_lt_one h1 q p1 ?_) c1
  rw [← Valuation.map_neg, ← zero_sub, ← minpoly.aeval (MvPolynomial σ k[X]) y, aeval_def, aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  exact W.valuation.map_sum_lt one_ne_zero fun i _ => by
    rw [← sub_mul, map_mul]; exact mul_lt_one_of_lt_of_le ((congrArg (W.valuation <| _ - ·) (p2 _)).trans_lt (g _).2) (W.valuation_le_one ⟨_, pow_mem q i⟩)
end ProPGrothendieck.HigherDimensionalSources
