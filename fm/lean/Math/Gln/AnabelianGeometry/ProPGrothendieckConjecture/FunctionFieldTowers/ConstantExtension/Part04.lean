import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.TensorProductMap

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open scoped TensorProduct

theorem isAlgebraic_subring_map_of_adjoin {k K R : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [Nontrivial R] (G : K →+* R) (S : Subring R)
    (x : K) (hk : ∀ c, G (algebraMap k K c) ∈ S) (hx : G x ∈ S) (ha : Algebra.IsAlgebraic k⟮x⟯ K) (z : K) :
    IsAlgebraic S (G z) := by
  have h1 : IsAlgebraic (Algebra.adjoin k {x}) z :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (ha.isAlgebraic z)
  have hm : ∀ y ∈ Algebra.adjoin k {x}, G y ∈ S := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hx
    | algebraMap c => exact hk c
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  let f : Algebra.adjoin k {x} →+* S :=
    (G.comp (Algebra.adjoin k {x}).val.toRingHom).codRestrict S fun y => hm y.1 y.2
  refine h1.ringHom_of_comp_eq f G ?_ (by ext y; rfl)
  intro y y' h
  exact Subtype.ext (G.injective (congrArg Subtype.val h))

theorem constantExtensionLinearDisjoint_holds₂ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] : ConstantExtensionLinearDisjoint k k' := by
  intro ι K U _ _ _ _ J x hc hg ha ht
  let := ι.toAlgebra
  let : Algebra k U := ((algebraMap k' U).comp ι).toAlgebra
  have : IsScalarTower k k' U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := isDomain_tensorProduct_fields k k' K
  let J' : K →ₐ[k] U := ⟨J, hc⟩
  refine Cx_of_injective_tensorProductMul J' hg ?_
  let S := Algebra.adjoin k' {(1 : k') ⊗ₜ[k] x}
  have hz : ∀ z : K, IsAlgebraic S ((1 : k') ⊗ₜ[k] z) := fun z =>
    isAlgebraic_subring_map_of_adjoin (k := k) (Algebra.TensorProduct.includeRight (R := k) (A := k') (B := K) : K →+* k' ⊗[k] K) S.toSubring x
      (fun c => by
        rw [RingHom.coe_coe, AlgHom.commutes, IsScalarTower.algebraMap_apply k k' (k' ⊗[k] K)]
        exact S.algebraMap_mem _)
      (Algebra.subset_adjoin (R := k') rfl) ha z
  have hw : ∀ w : k' ⊗[k] K, IsAlgebraic S w := by
    intro w
    induction w with
    | zero => exact isAlgebraic_zero
    | add y y' h h' => exact h.add h'
    | tmul c z =>
      have := (isAlgebraic_algebraMap (A := k' ⊗[k] K) (algebraMap k' S c)).mul (hz z)
      simpa using this
  rw [injective_iff_map_eq_zero]
  intro w h0
  by_contra hne
  refine Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker (tensorProductMul k' J')) hne h0 (hw w) ?_
  rw [eq_bot_iff]
  rintro ⟨y, hy⟩ hk
  obtain ⟨q, rfl⟩ : ∃ q : Polynomial k', Polynomial.aeval ((1 : k') ⊗ₜ[k] x) q = y := by
    have : y ∈ Algebra.adjoin k' {(1 : k') ⊗ₜ[k] x} := hy
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
  have h1 : tensorProductMul k' J' (Polynomial.aeval ((1 : k') ⊗ₜ[k] x) q) = 0 := hk
  rw [← Polynomial.aeval_algHom_apply, tensorProductMul_tmul, map_one, one_mul] at h1
  have h2 : q = 0 := transcendental_iff.1 ht q h1
  subst h2
  exact Subtype.ext (map_zero _)

theorem constantExtension_tower_of_finite_orbits (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] (h : FiniteOrbitsTranscendenceOne k Q) (h' : FiniteOrbitsTranscendenceOne k' Q) : TowerExtensionIsConstantExtension k k' Q := by
  intro ι T U J hE
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨n', hn'⟩ := U.curveCondition
  obtain ⟨x, -, -, ha⟩ := (h T.KK T.af T.lin).2.2 n hn
  obtain ⟨y, -, hy, -⟩ := (h' U.KK U.af U.lin).2.2 n' hn'
  refine constantExtensionLinearDisjoint_holds₂ k k' ι T.KK U.KK J x hE.cst hE.gen ha fun hx => hy ?_
  let L := algebraicClosure k' U.KK
  have hz : ∀ z, IsAlgebraic L (J z) := fun z =>
    isAlgebraic_subring_map_of_adjoin (k := k) J L.toSubfield.toSubring x (fun c => by rw [hE.cst]; exact L.algebraMap_mem _)
      (mem_algebraicClosure_iff.2 hx) ha z
  have hle : adjoin k' (Set.range J) ≤ L := by
    rw [adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    exact mem_algebraicClosure_iff.2 ((hz z).restrictScalars k')
  exact mem_algebraicClosure_iff.1 (hle (hE.gen ▸ mem_top))

end ProPGrothendieck
