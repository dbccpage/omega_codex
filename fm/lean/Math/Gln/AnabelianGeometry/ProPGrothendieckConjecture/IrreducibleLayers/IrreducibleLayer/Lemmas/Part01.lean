import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.ZeroFibre

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem ab_map {k' : Type} [Field k'] [Algebra k' Ω] {F : IntermediateField k Ω} {F' : IntermediateField k' Ω} (g : Ω →+* Ω) (h : ∀ y ∈ F, g y ∈ F') {z : Ω} (a : IsAlgebraic F z) : IsAlgebraic F' (g z) :=
  a.ringHom_of_comp_eq ((g.comp F.val.toRingHom).codRestrict F' fun y => h y y.2) g (RingHom.injective _) rfl
theorem ab_fix {L : Type} [Field L] (f f' : Ω →+* L) {S : Set Ω} (a : ∀ c, f (algebraMap k Ω c) = f' (algebraMap k Ω c)) (b : ∀ y ∈ S, f y = f' y) {y} (m : y ∈ adjoin k S) : f y = f' y :=
  RingHom.eqOn_field_closure (s := Set.range (algebraMap k Ω) ∪ S) (by rintro _ (⟨c, rfl⟩ | o); exacts [a c, b _ o]) m
theorem exists_element_determining_ringHom [CharZero k] [FiniteDimensional k Ω] : ∃ x : Ω, ∀ (L : Type) [Field L] (f f' : Ω →+* L), (∀ c, f (algebraMap k Ω c) = f' (algebraMap k Ω c)) → f x = f' x → ∀ y, f y = f' y := by
  obtain ⟨x, e⟩ := Field.exists_primitive_element k Ω
  exact ⟨x, fun L _ f f' a b y => ab_fix f f' (S := {x}) a (by rintro _ rfl; exact b) (e ▸ mem_top)⟩
theorem ab_gal [CharZero k] [IsAlgClosed Ω] (L : IntermediateField k Ω) (al : ∀ z : Ω, IsAlgebraic L z) (h : ∀ z ∈ L, IsAlgebraic k z → z ∈ (⊥ : IntermediateField k Ω)) (g : Ω ≃ₐ[k] Ω) :
    ∃ s : RingAut Ω, (∀ y ∈ L, s y = y) ∧ ∀ z, IsAlgebraic k z → s z = g z := by
  have : Algebra.IsAlgebraic L Ω := ⟨al⟩
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero L
  have : IsGalois L Ω := {}
  have : IsGalois k (algebraicClosure k Ω) := {}
  obtain ⟨s, e⟩ := FinitelyGeneratedFields.gh_surj (algebraicClosure k Ω) L (eq_bot_iff.2 fun z m => by
    obtain ⟨c, u⟩ := h z z.2 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 m))
    exact ⟨c, Subtype.ext u⟩) (g.restrictNormal _)
  refine ⟨s.toRingEquiv, fun y m => s.commutes ⟨y, m⟩, fun z a => ?_⟩
  let z' : algebraicClosure k Ω := ⟨z, mem_algebraicClosure_iff.2 a⟩
  exact (restrictRestrictAlgEquivMapHom_apply _ L s z').symm.trans (e ▸ g.restrictNormal_commutes _ z')
theorem ab_k (rd : FreeFieldsLinearlyDisjoint) [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] {T T' : Set Ω} (d : Disjoint T T') (h : AlgebraicIndependent k ((↑) : ↥(T ∪ T') → Ω))
    (al : ∀ z : Ω, IsAlgebraic (adjoin k (T ∪ T')) z) (g : RingAut Ω) (a : ∀ c, g (algebraMap k Ω c) = algebraMap k Ω c) (b : ∀ y ∈ T, g y = y) :
    ∃ s : RingAut Ω, (∀ z, IsAlgebraic (adjoin k T') z → s z = z) ∧ ∀ z, IsAlgebraic (adjoin k T) z → s z = g z := by
  have : CharZero (adjoin k T) := algebraRat.charZero _
  have e := adjoin_adjoin_left k T {y | IsAlgebraic (adjoin k T') y}
  obtain ⟨s, u, v⟩ := ab_gal (adjoin (adjoin k T) {y : Ω | IsAlgebraic (adjoin k T') y})
    (fun z => ab_map (RingHom.id Ω) (fun y m => e.ge (adjoin.mono k _ _ (Set.union_subset_union_right T fun x o => isAlgebraic_algebraMap (⟨x, subset_adjoin k T' o⟩ : adjoin k T')) m)) (al z))
    (fun z m o => ⟨⟨z, rd k Ω T T' z d h o (e.le m)⟩, rfl⟩) (AlgEquiv.ofRingEquiv (f := g) fun y => ab_fix (g : Ω →+* Ω) (RingHom.id Ω) a b y.2)
  exact ⟨s, fun z o => u z (subset_adjoin _ _ o), v⟩
theorem ab_dec (rd : FreeFieldsLinearlyDisjoint) [CharZero k] [IsAlgClosed Ω] {X Y : Set Ω} (h : AlgebraicIndependent k ((↑) : ↥(X ∪ Y) → Ω))
    (al : ∀ z : Ω, IsAlgebraic (adjoin k (X ∪ Y)) z) (g : RingAut Ω) (a : ∀ z, IsAlgebraic (adjoin k (X ∩ Y)) z → g z = z) (b : ∀ y ∈ X, g y = y) :
    ∃ s : RingAut Ω, (∀ z, IsAlgebraic (adjoin k Y) z → s z = z) ∧ ∀ z, IsAlgebraic (adjoin k X) z → s z = g z := by
  obtain ⟨M, e, i, c⟩ := exists_algebraicClosure_algebraicIndependent (k := k) (T := X \ Y ∪ Y \ X) (T' := X ∩ Y) (Set.disjoint_left.2 fun y o m => o.elim (·.2 m.2) (·.2 m.1))
    (h.mono (by rintro y ((o | o) | o); exacts [.inl o.1, .inr o.1, .inl o.1]))
  have := c inferInstance
  have : CharZero M := algebraRat.charZero _
  have w : ∀ S S' : Set Ω, (∀ y ∈ S, y ∈ X ∩ Y ∨ y ∈ S') → ∀ z : Ω, IsAlgebraic (adjoin k S) z → IsAlgebraic (adjoin M S') z := fun S S' o z =>
    ab_map (RingHom.id Ω) fun y m => (adjoin_le_iff (T := (adjoin M S').restrictScalars k)).2 (fun x u => (o x u).elim
      (fun v => IntermediateField.algebraMap_mem (adjoin M S') ⟨x, (e x).2 (isAlgebraic_algebraMap (⟨x, subset_adjoin k _ v⟩ : adjoin k (X ∩ Y)))⟩) fun v => subset_adjoin M S' v) m
  obtain ⟨s, u, v⟩ := ab_k rd disjoint_sdiff_sdiff i (fun z => w _ _ (fun y o => by simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at *; tauto) z (al z)) g
    (fun c => a _ ((e _).1 c.2)) fun y o => b y o.1
  exact ⟨s, fun z o => u z (w _ _ (fun y o => by simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto) z o), fun z o => v z (w _ _ (fun y o => by simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto) z o)⟩
omit [Algebra k Ω] in
theorem ab_pow {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] (f : K →+* Ω) (s : RingAut Ω) (h : ∀ c : k, s (f (algebraMap k K c)) = f (algebraMap k K c)) : ∃ n ≠ 0, ∀ c, (s ^ n) (f c) = f c := by
  let _ : Algebra k Ω := (f.comp (algebraMap k K)).toAlgebra
  let r : ℕ → K →ₐ[k] Ω := fun n => ⟨((s ^ n : RingAut Ω) : Ω →+* Ω).comp f, fun c => pow_mem (show s ∈ MulAction.stabilizer (RingAut Ω) _ from h c) n⟩
  obtain ⟨a, b, u, v⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := r) fun _ => Set.mem_univ _
  refine ⟨b - a, by omega, fun c => (s ^ a).injective ?_⟩
  change (s ^ a * s ^ (b - a)) _ = _
  rw [← pow_add, Nat.add_sub_cancel' u.le]
  exact (DFunLike.congr_fun v c).symm
theorem ab_fin {U C : Set Ω} (al : ∀ z : Ω, IsAlgebraic (adjoin k U) z) (f : C.Finite) : ∃ I ⊆ U, I.Finite ∧ ∀ z ∈ C, IsAlgebraic (adjoin k I) z := by
  obtain ⟨I, hI, f, -, c⟩ := Matroid.exists_subset_finite_closure_of_subset_closure (M := AlgebraicIndependent.matroid k Ω) (Y := U) f (by
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact fun z _ => isAlgebraic_adjoin_iff.1 (al z))
  refine ⟨I, hI, f, fun z m => isAlgebraic_adjoin_iff.2 ?_⟩
  have := c m
  rwa [AlgebraicIndependent.matroid_closure_eq] at this
theorem ab_main (rd : FreeFieldsLinearlyDisjoint) [CharZero k] {K A : Type} [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosure K Ω] [Group A] [TopologicalSpace A] [T1Space A]
    (tf : ∀ (a : A) n, n ≠ 0 → a ^ n = 1 → a = 1) (χ : (Ω ≃ₐ[K] Ω) →* A) (cχ : Continuous χ) {T : Set K} (i : AlgebraicIndependent k ((↑) : T → K)) [FiniteDimensional (adjoin k T) K]
    (cu : ∀ t ∈ T, ∀ g : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic (adjoin k (algebraMap K Ω '' (T \ {t}))) z → g z = z) → χ g = 1) (g : Ω ≃ₐ[K] Ω) (o : ∀ z, IsAlgebraic k z → g z = z) : χ g = 1 := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k T) := algebraRat.charZero _
  obtain ⟨U, hU⟩ : ∃ U, U = algebraMap K Ω '' T := ⟨_, rfl⟩
  have iU : AlgebraicIndependent k ((↑) : U → Ω) := by
    have := (i.map' (f := IsScalarTower.toAlgHom k K Ω) (algebraMap K Ω).injective).coe_range
    rwa [Set.range_comp, Subtype.range_coe, IsScalarTower.coe_toAlgHom', ← hU] at this
  have al : ∀ z : Ω, IsAlgebraic (adjoin k U) z := fun z =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := K) z).restrictScalars (adjoin k T)).ringHom_of_comp_eq (((algebraMap K Ω).comp (adjoin k T).val.toRingHom).codRestrict (adjoin k U) fun y =>
      hU ▸ (adjoin_map k T (IsScalarTower.toAlgHom k K Ω)).le ⟨y, y.2, rfl⟩) (RingHom.id Ω) (RingHom.injective _) rfl
  have ai : ∀ (S : Set Ω), ∀ y ∈ adjoin k S, IsAlgebraic (adjoin k S) y := fun S y m => isAlgebraic_algebraMap (⟨y, m⟩ : adjoin k S)
  have fU : ∀ g : Ω ≃ₐ[K] Ω, ∀ y ∈ U, g y = y := by
    rintro g _ m
    obtain ⟨y, -, rfl⟩ := hU ▸ m
    exact g.commutes y
  have dec : ∀ X Y, X ∪ Y = U → ∀ g : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic (adjoin k (X ∩ Y)) z → g z = z) → ∃ s : RingAut Ω, (∀ z, IsAlgebraic (adjoin k Y) z → s z = z) ∧
      (∀ z, IsAlgebraic (adjoin k X) z → s z = g z) ∧ ∀ c : adjoin k T, s (algebraMap K Ω c) = algebraMap K Ω c := fun X Y e g a => by
    obtain ⟨s, u, v⟩ := ab_dec rd (e ▸ iU) (e ▸ al) g.toRingEquiv a fun y m => fU g y (e.le (.inl m))
    refine ⟨s, u, v, fun c => ab_fix ((s : Ω →+* Ω).comp (algebraMap K Ω)) (algebraMap K Ω) (fun c => u _ (ai _ _ ?_)) (fun y m => ?_) c.2⟩
    · rw [← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ c
    · exact (e.ge (hU.ge ⟨y, m, rfl⟩)).elim (fun w => (v _ (ai _ _ (subset_adjoin k _ w))).trans (g.commutes y)) fun w => u _ (ai _ _ (subset_adjoin k _ w))
  have fin : ∀ I : Set Ω, I.Finite → I ⊆ U → ∀ g : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic (adjoin k (U \ I)) z → g z = z) → χ g = 1 := fun I f => by
    induction I, f using Set.Finite.induction_on with
    | empty => exact fun _ g a => by rw [show g = 1 from AlgEquiv.ext fun z => a z (by rw [Set.sdiff_empty]; exact al z), map_one]
    | @insert t I n _ ih =>
      intro b g a
      obtain ⟨t, m, rfl⟩ := hU.le (b (.inl rfl))
      obtain ⟨s, u, v, w⟩ := dec (U \ I) (U \ {algebraMap K Ω t}) (by rw [← Set.sdiff_inter, Set.inter_singleton_eq_empty.2 n, Set.sdiff_empty]) g (by rwa [Set.sdiff_inter_sdiff, Set.union_singleton])
      obtain ⟨n, n0, e⟩ := ab_pow (k := adjoin k T) (algebraMap K Ω) s w
      let s' : Ω ≃ₐ[K] Ω := .ofRingEquiv (f := s ^ n) e
      have e1 : χ s' = 1 := cu t m s' fun z c => pow_mem (show s ∈ MulAction.stabilizer (RingAut Ω) z from u z (by
        rwa [Set.image_sdiff (algebraMap K Ω).injective, Set.image_singleton, ← hU] at c)) n
      have q : ∀ j : ℕ, ∀ z, IsAlgebraic (adjoin k (U \ I)) z → (s ^ j) z = (g ^ j) z := fun j => by
        induction j with
        | zero => exact fun _ _ => rfl
        | succ j h =>
          intro z c
          rw [pow_succ, pow_succ]
          refine (congrArg (s ^ j) (v z c)).trans (h _ (ab_map (g : Ω →+* Ω) (fun y m => ?_) c))
          rw [ab_fix (g : Ω →+* Ω) (RingHom.id Ω) (g.restrictScalars k).commutes (fun y m => fU g y m.1) m]
          exact m
      have e2 := ih ((Set.subset_insert _ _).trans b) (s'⁻¹ * g ^ n) fun z c => s'.symm_apply_eq.2 (q n z c).symm
      rw [map_mul, map_inv, e1, inv_one, one_mul, map_pow] at e2
      exact tf _ n n0 e2
  by_contra n
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω (χ ⁻¹' {χ g}ᶜ)).1 ((isOpen_compl_singleton.preimage cχ).mem_nhds fun e => n (Eq.symm ((map_one χ).symm.trans e)))
  obtain ⟨x, hx⟩ := exists_element_determining_ringHom (k := adjoin k T) (Ω := K)
  obtain ⟨y, hy⟩ := exists_element_determining_ringHom (k := K) (Ω := E)
  obtain ⟨I, b, f, c⟩ := ab_fin al (Set.toFinite {algebraMap K Ω x, y.1})
  obtain ⟨s, u, v, w⟩ := dec I (U \ I) (Set.union_sdiff_cancel b) g fun z a => o z (by
    rw [Set.inter_sdiff_self, adjoin_empty] at a
    exact a.restrictScalars k)
  let s' : Ω ≃ₐ[K] Ω := .ofRingEquiv (f := s) (hx Ω ((s : Ω →+* Ω).comp (algebraMap K Ω)) (algebraMap K Ω) w ((v _ (c _ (.inl rfl))).trans (g.commutes x)))
  refine hE (a := s'⁻¹ * g) ((mem_fixingSubgroup_iff _ _).2 fun z m => hy Ω (((s'⁻¹ * g : Ω ≃ₐ[K] Ω) : Ω →+* Ω).comp E.val.toRingHom) E.val.toRingHom (s'⁻¹ * g).commutes
    (s'.symm_apply_eq.2 (v _ (c _ (.inr rfl))).symm) ⟨z, m⟩) ?_
  rw [map_mul, map_inv, fin I f b s' u, inv_one, one_mul]
  rfl
end
theorem ab_of (cu : OneVariableCharacterStatement) (rd : FreeFieldsLinearlyDisjoint) : CharacterFiniteOrderOverAlgebraic := fun p _ K Ω _ _ _ _ _ _ ψ p2 c ⟨_, T, i, f⟩ g o => by
  obtain ⟨l, cl, h⟩ := KummerCharacters₂.E.exists_continuous_hom_units_torsion_ker (p := p)
  exact (h _).1 (ab_main rd (fun a n n0 e => (pow_eq_one_iff_left n0).1 e) (l.comp ψ.toMonoidHom) (cl.comp ψ.continuous_toFun) i
    (fun t m s a => (isOfFinOrder_iff_eq_one _).1 (l.isOfFinOrder (cu p K Ω ψ p2 c T t m i f s a))) g o)
end ProPGrothendieck.IR.SingleIrreducibleLayer
