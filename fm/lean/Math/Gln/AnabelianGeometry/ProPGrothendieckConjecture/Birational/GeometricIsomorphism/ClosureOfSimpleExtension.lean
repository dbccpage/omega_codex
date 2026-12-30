import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.ConstantValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.Frames

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField

theorem exists_ringEquiv_extend_of_faithfulSMul {K Ω : Type} [CommRing K] [Field Ω] [Algebra K Ω] [FaithfulSMul K Ω] [IsAlgClosed Ω] (τ : K ≃+* K) : ∃ σ : Ω ≃+* Ω, ∀ x, σ (algebraMap K Ω x) = algebraMap K Ω (τ x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K Ω
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := hs.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s τ).trans e.toRingEquiv)), fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : s → Ω))) Ω x, IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap _ Ω (e (MvPolynomial.map τ (e.symm (algebraMap K _ x)))) = _
  rw [e.symm.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, hs.1.algebraMap_aevalEquiv, MvPolynomial.aeval_C]
  rfl

theorem mem_geometric_iff_fixes_algebraic {X : Fd} {g : X.G} : g ∈ Ge X.F ↔ ∀ x, IsAlgebraic X.L x → g x = x := _root_.mem_fixingSubgroup_iff _

theorem exists_finset_adjoin_eq_transcendental (X : Fd) : ∃ U : Finset X.Ω, adjoin X.L (U : Set X.Ω) = X.F ∧ ∃ u ∈ U, Transcendental X.L u := by
  obtain ⟨U, e⟩ := X.fg
  refine ⟨U, e, by_contra fun o => X.tr ?_⟩
  rw [← e]
  exact trdeg_eq_zero_iff.2 (isAlgebraic_adjoin fun x m => (not_not.1 fun z => o ⟨x, m, z⟩ : IsAlgebraic X.L x).isIntegral)

theorem geometric_group_open_part_not_commutative (z0 : Z0) (X : Fd) (S : Finset X.Ω) : ¬ ∀ g ∈ Ge X.F, ∀ h ∈ Ge X.F, (∀ x ∈ S, g x = x) → (∀ x ∈ S, h x = x) → ∀ x, g (h x) = h (g x) := fun H => by
  obtain ⟨-, -, u, -, t⟩ := exists_finset_adjoin_eq_transcendental X
  let _ : Algebra (Polynomial X.L) X.Ω := (Polynomial.aeval u).toRingHom.toAlgebra
  have : FaithfulSMul (Polynomial X.L) X.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 t)
  obtain ⟨σ, e⟩ := exists_ringEquiv_extend_of_faithfulSMul (Ω := X.Ω) (Polynomial.algEquivAevalXAddC (1 : X.L)).toRingEquiv
  have q : σ (Polynomial.aeval u (Polynomial.X : Polynomial X.L)) = Polynomial.aeval u (Polynomial.aeval (Polynomial.X + Polynomial.C (1 : X.L)) (Polynomial.X : Polynomial X.L)) := e .X
  have := z0 X σ S fun g m f x => by
    have w : ∀ y, g y = y := RingEquiv.congr_fun (z0 X g.toRingEquiv S fun h m' f' => H g m h m' f f')
    rw [w, w]
  simp [this] at q

theorem trdeg_closure_eq_dim (X : Fd) : Algebra.trdeg X.L X.Ω = X.d := by
  rw [← trdeg_add_eq X.L X.F, trdeg_eq_zero (R := X.F), add_zero, Fd.d]

theorem singleton_union_range_eq_range_cons {A : Type} {j : ℕ} (u : A) (t : Fin j → A) : (({u} : Finset A) : Set A) ∪ Set.range t = Set.range (Fin.cons u t : Fin (j + 1) → A) := by
  rw [Fin.range_cons, Finset.coe_singleton, Set.singleton_union]

def simpleExtensionClosure (X : Fd) (u : X.Ω) (t : Transcendental X.L u) : Fd :=
  let E := adjoin X.L (({u} : Finset X.Ω) : Set X.Ω)
  let K := algebraicClosure E X.Ω
  let v : K := algebraMap E K ⟨u, subset_adjoin _ _ (by simp)⟩
  { L := X.L
    Ω := K
    k := IsAlgClosure.isAlgClosed E
    F := X.L⟮v⟯
    g := ⟨fun x => by
      have e : X.L⟮v⟯.map (K.val.restrictScalars X.L) = E := by rw [adjoin_map, Set.image_singleton, ← Finset.coe_singleton]; rfl
      let f := (X.L⟮v⟯.equivMap _).trans (equivOfEq e)
      exact IsAlgebraic.of_ringHom_of_comp_eq (f : X.L⟮v⟯ →+* E) (algebraMap K X.Ω) (mem_algebraicClosure_iff.1 x.2) f.surjective Subtype.val_injective rfl⟩
    fg := fg_adjoin_of_finite (Set.finite_singleton v)
    tr := trdeg_ne_zero_iff.2 ⟨⟨v, mem_adjoin_simple_self _ v⟩, fun a => t ((a.algHom X.L⟮v⟯.val).algHom (K.val.restrictScalars X.L))⟩ }

theorem not_commute_geometric_of_openImage (z0 : Z0) (X : Fd) {u : X.Ω} (t : Transcendental X.L u) {D : Subgroup X.G} (o : X.HasOpenImageInClosureGroup {u} D) : ¬ ∀ g ∈ D, ∀ h ∈ D, g ∈ Ge X.F → h ∈ Ge X.F → Commute g h := fun H => by
  obtain ⟨S, a, o⟩ := o
  let E := adjoin X.L (({u} : Finset X.Ω) : Set X.Ω)
  let K := algebraicClosure E X.Ω
  let T : Finset K := S.preimage Subtype.val Subtype.val_injective.injOn
  have key : ∀ g ∈ Ge (simpleExtensionClosure X u t).F, (∀ x ∈ T, g x = x) → ∃ d ∈ D, d ∈ Ge X.F ∧ ∀ x : K, d x.1 = Subtype.val (g x : K) := fun g m f => by
    obtain ⟨σ, e⟩ := exists_ringEquiv_extend_of_faithfulSMul (K := K) (Ω := X.Ω) g.toRingEquiv
    have al : ∀ x : K, IsAlgebraic X.L x.1 → g x = x := fun x z => mem_geometric_iff_fixes_algebraic.1 m x ((isAlgebraic_algHom_iff (K.val.restrictScalars X.L) Subtype.val_injective).1 z)
    obtain ⟨d, md, hd⟩ := o { σ with commutes' := fun c => (e (algebraMap X.L K c)).trans (congrArg Subtype.val (al _ (isAlgebraic_algebraMap c))) }
      (fun x z => by
        rw [Finset.mem_singleton.1 z]
        exact (e (algebraMap E K ⟨u, subset_adjoin _ _ (by simp)⟩)).trans (congrArg Subtype.val (g.commutes ⟨_, mem_adjoin_simple_self X.L (E := K) _⟩)))
      fun x z => (e ⟨x, mem_algebraicClosure_iff.2 (a x z)⟩).trans (congrArg Subtype.val (f _ (Finset.mem_preimage.2 z)))
    have w : ∀ x : K, d x.1 = Subtype.val (g x : K) := fun x => (hd x (mem_algebraicClosure_iff.1 x.2)).trans (e x)
    exact ⟨d, md, mem_geometric_iff_fixes_algebraic.2 fun x z => (w ⟨x, mem_algebraicClosure_iff.2 (z.tower_top E)⟩).trans (congrArg Subtype.val (al _ z)), w⟩
  refine geometric_group_open_part_not_commutative z0 (simpleExtensionClosure X u t) T fun g m h m' f f' x => Subtype.ext ?_
  obtain ⟨d, a1, a2, a3⟩ := key g m f
  obtain ⟨d', b1, b2, b3⟩ := key h m' f'
  exact ((congrArg d (b3 x)).trans (a3 (h x))).symm.trans ((AlgEquiv.congr_fun (H d a1 d' b1 a2 b2) _).trans ((congrArg d' (a3 x)).trans (b3 (g x))))

theorem correspondingValuationPairExists_of_openImage (wk : ExistsCorrespondingValuation) (ab : ValuationIndependenceStatement) (_rs : ResidueFieldValueGroupDimension) (hi : TameInertiaConjugation) (sd : DecompositionGroupOpenImage) (ex : ValuationRefinementAndExistence) (z0 : Z0) : CorrespondingValuationPairExists := by
  intro p n _ X Y α cl kp dd
  obtain ⟨U, eU, u, mu, tu⟩ := exists_finset_adjoin_eq_transcendental X
  obtain ⟨V, j, t, -, vv⟩ := ex.1 X U ⊤ 0 Fin.elim0 ⟨fun _ _ => trivial, ⟨fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩,
    by rw [Set.range_eq_empty, Set.union_empty, eU]; exact X.g⟩ {u} (Finset.singleton_subset_iff.2 mu)
  obtain ⟨W, t', kw, id, ke, mt⟩ := wk X {u} V j t vv Y α p n cl (.inl kp)
  have : CharZero Y.Ω := charZero_of_injective_algebraMap (algebraMap Y.L Y.Ω).injective
  have : IsAlgClosure Y.F Y.Ω := ⟨Y.k, Y.g⟩
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  obtain ⟨s, ms, hs⟩ : ∃ s ∈ W, ∀ c : Y.kb, ¬ W.valuation (s - algebraMap Y.kb Y.Ω c) < 1 := by
    by_contra! o
    refine not_commute_geometric_of_openImage z0 X tu (sd X {u} V j t vv).1 fun g m h m' a a' => α.injective ?_
    rw [map_mul, map_mul]
    refine (hi p Y.F Y.Ω W (α g) (α h) (fun c => kw _ (SubfieldClass.ratCast_mem _ c)) (ke g (mem_decompositionSubgroup_iff_ke.1 m)) fun x z => ?_).2 fun z o => mem_geometric_iff_fixes_algebraic.1 ((kp g).2 a) z ?_
    · obtain ⟨c, l⟩ := o x z
      have l' : W.valuation (α h (x - algebraMap Y.kb Y.Ω c)) < 1 := by
        rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃, ← map_inv₀, ke h (mem_decompositionSubgroup_iff_ke.1 m'), map_eq_zero, ← valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃]
      have := W.valuation.map_sub_lt l' l
      rwa [map_sub (α h), mem_geometric_iff_fixes_algebraic.1 ((kp h).2 a') (algebraMap Y.kb Y.Ω c) (mem_algebraicClosure_iff.1 c.2), sub_sub_sub_cancel_right] at this
    · obtain ⟨k, k0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
      exact .of_pow k0 (e ▸ isAlgebraic_one)
  have v1 : ∀ c : Y.kb, c ≠ 0 → W.valuation (algebraMap Y.kb Y.Ω c) = 1 := fun c o =>
    ((W.valuation_le_one_iff _).2 (kw _ c.2)).eq_of_not_lt fun l => (valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃.1 l).elim (fun z => o (Subtype.ext z)) (· (kw _ c⁻¹.2))
  have ai := ((ab Y.kb Y.Ω W j t' ⟨id.1, fun c ⟨k, e⟩ => id.2 c (e.trans (v1 k fun z => by
    rw [z, map_zero, map_zero, map_eq_zero] at e
    exact Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (id.1 i)) e))⟩).2 s ms hs).restrictScalars (algebraMap Y.L Y.kb).injective
  have vv' : Y.IsTranscendenceBasisValuation {s} W t' := by
    refine ⟨fun x a => ?_, id, ?_⟩
    · have pv : ∀ q : Polynomial Y.L, q ≠ 0 → W.valuation (Polynomial.aeval s q) = 1 := fun q o => by
        obtain ⟨c, c0, e⟩ := ab_pol W ms hs ((Polynomial.map_ne_zero_iff (algebraMap Y.L Y.kb).injective).2 o)
        rwa [Polynomial.aeval_map_algebraMap, v1 c c0] at e
      have le : ∀ y : adjoin Y.L (({s} : Finset Y.Ω) : Set Y.Ω), algebraMap _ Y.Ω y ∈ W := fun ⟨y, m⟩ => by
        rw [Finset.coe_singleton] at m
        obtain ⟨q, r, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
        refine (W.valuation_le_one_iff (_ / _)).1 ?_
        by_cases q0 : q = 0
        · simp [q0]
        by_cases r0 : r = 0
        · simp [r0]
        rw [map_div₀, pv q q0, pv r r0, div_one]
      obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (a.isIntegral.map_of_comp_eq ((algebraMap _ Y.Ω).codRestrict W le) (RingHom.id _) rfl)
      exact (show y.1 = x from e) ▸ y.2
    · have := vv.2.2
      rw [singleton_union_range_eq_range_cons] at this ⊢
      have := isAlgebraic_adjoin_iff_top.1 this
      refine (ai.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic_field
      rw [trdeg_closure_eq_dim, ← dd, ← trdeg_closure_eq_dim]
      exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk X.L _ (alg := this)).trans Cardinal.mk_range_le
  exact ⟨u, s, V, W, j, t, t', tu, ai.transcendental 0, vv, vv', mt _ vv'⟩
end ProPGrothendieck.Birational₂
