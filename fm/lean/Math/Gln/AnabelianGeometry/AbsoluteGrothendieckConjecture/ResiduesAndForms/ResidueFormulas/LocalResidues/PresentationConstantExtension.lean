import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FunctionFieldPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.ConstantExtensionDegree

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem exists_polynomial_root_coordinate (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {n : ℕ}
    (v : Fin n → Ω) (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι) (j : Fin n) :
    ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.aeval (R := k) (v b)).toRingHom).eval (v j) = 0 := by
  have hvj : v j ∈ Set.range ι := by
    rw [hι.1]; exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  obtain ⟨g, hg⟩ := hvj
  let _ : Algebra (Polynomial k) G :=
    ((algebraMap (RatFunc k) G).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  have : IsScalarTower (Polynomial k) (RatFunc k) G := IsScalarTower.of_algebraMap_eq' rfl
  have hgK : IsAlgebraic (RatFunc k) g := (Algebra.IsIntegral.isIntegral g).isAlgebraic
  obtain ⟨R, hR0, hR⟩ := (IsFractionRing.isAlgebraic_iff (Polynomial k) (RatFunc k) G).mpr hgK
  refine ⟨R, hR0, ?_⟩
  have key : (ι : G →+* Ω).comp (algebraMap (Polynomial k) G) =
      (Polynomial.aeval (R := k) (v b)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      show ι (algebraMap (RatFunc k) G (algebraMap (Polynomial k) (RatFunc k) (C c))) = _
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
        AlgHom.commutes]
      simp
    · show ι (algebraMap (RatFunc k) G (algebraMap (Polynomial k) (RatFunc k) X)) = _
      rw [RatFunc.algebraMap_X, hι.2]
      simp
  have e := congrArg ι hR
  rw [map_zero, Polynomial.aeval_def] at e
  rw [← hg, Polynomial.eval_map, ← key]
  rw [← e]
  exact (Polynomial.hom_eval₂ R (algebraMap (Polynomial k) G) (ι : G →+* Ω) g).symm

theorem exists_polynomial_root_coordinate_constExt (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
    (k' : IntermediateField k Ω) {n : ℕ}
    (v : Fin n → Ω) (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι) (j : Fin n) :
    ∃ R : Polynomial (Polynomial k'), R ≠ 0 ∧
      (R.map (Polynomial.aeval (R := k') (v b)).toRingHom).eval (v j) = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_polynomial_root_coordinate k Ω v b G ι hι j
  refine ⟨R.map (Polynomial.mapRingHom (algebraMap k k')),
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (algebraMap k k').injective)).mpr hR0, ?_⟩
  have key : (Polynomial.aeval (R := k') (v b)).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap k k')) = (Polynomial.aeval (R := k) (v b)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply k k' Ω c).symm
    · simp
  rw [Polynomial.map_map, key]
  exact hR

theorem adjoin_range_le_adjoin_restrictScalars (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
    (k' : IntermediateField k Ω) {n : ℕ} (v : Fin n → Ω) :
    IntermediateField.adjoin k (Set.range v) ≤
      (IntermediateField.adjoin k' (Set.range v)).restrictScalars k :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    hi ▸ IntermediateField.subset_adjoin k' _ ⟨i, rfl⟩

def presentationHomToAdjoin (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {n : ℕ}
    (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G] (ι : G →ₐ[k] Ω)
    (h : Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω)) :
    G →ₐ[k] IntermediateField.adjoin k (Set.range v) where
  toFun g := ⟨ι g, by rw [← SetLike.mem_coe, ← h]; exact ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' a c := Subtype.ext (map_mul ι a c)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' a c := Subtype.ext (map_add ι a c)
  commutes' c := Subtype.ext (ι.commutes c)

def presentationEquivAdjoin (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {n : ℕ}
    (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G] (ι : G →ₐ[k] Ω)
    (h : Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω)) :
    G ≃ₐ[k] IntermediateField.adjoin k (Set.range v) :=
  AlgEquiv.ofBijective (presentationHomToAdjoin k Ω v G ι h)
    ⟨fun a c hac => ι.toRingHom.injective (congrArg Subtype.val hac), fun z => by
      obtain ⟨g, hg⟩ : (z : Ω) ∈ Set.range ι := by rw [h]; exact z.2
      exact ⟨g, Subtype.ext hg⟩⟩

theorem presentationEquivAdjoin_apply (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {n : ℕ}
    (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G] (ι : G →ₐ[k] Ω)
    (h : Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω)) (g : G) :
    ((presentationEquivAdjoin k Ω v G ι h g : IntermediateField.adjoin k (Set.range v)) : Ω) = ι g := rfl

def presentationHomToExtendedAdjoin (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
    (k' : IntermediateField k Ω) {n : ℕ} (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G]
    (ι : G →ₐ[k] Ω) (h : Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω)) :
    G →+* IntermediateField.adjoin k' (Set.range v) where
  toFun g := ⟨ι g, adjoin_range_le_adjoin_restrictScalars k Ω k' v (presentationEquivAdjoin k Ω v G ι h g).2⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' a c := Subtype.ext (map_mul ι a c)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' a c := Subtype.ext (map_add ι a c)

theorem finrank_adjoin_eq_finrank_presentation (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type) [Field Ω]
    [Algebra k Ω] (k' : IntermediateField k Ω) {n : ℕ} (v : Fin n → Ω) (b : Fin n)
    (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι)
    [Algebra (RatFunc k') (IntermediateField.adjoin k' (Set.range v))]
    [IsScalarTower k' (RatFunc k') (IntermediateField.adjoin k' (Set.range v))]
    [FiniteDimensional (RatFunc k') (IntermediateField.adjoin k' (Set.range v))]
    (hX : (algebraMap (RatFunc k') (IntermediateField.adjoin k' (Set.range v)) RatFunc.X : Ω) = v b) :
    Module.finrank (RatFunc k') (IntermediateField.adjoin k' (Set.range v)) =
      Module.finrank (RatFunc k) G := by
  set e0 := presentationEquivAdjoin k Ω v G ι hι.1
  let _ : Algebra (RatFunc k) (IntermediateField.adjoin k (Set.range v)) :=
    ((e0 : G →+* IntermediateField.adjoin k (Set.range v)).comp (algebraMap (RatFunc k) G)).toAlgebra
  have : IsScalarTower k (RatFunc k) (IntermediateField.adjoin k (Set.range v)) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      show _ = e0 (algebraMap (RatFunc k) G (algebraMap k (RatFunc k) c))
      rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  let lE : G ≃ₗ[RatFunc k] IntermediateField.adjoin k (Set.range v) :=
    { toFun := e0
      invFun := e0.symm
      left_inv := e0.left_inv
      right_inv := e0.right_inv
      map_add' := map_add e0
      map_smul' := fun r g => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        rfl }
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin k (Set.range v)) :=
    lE.finiteDimensional
  have hXk : (algebraMap (RatFunc k) (IntermediateField.adjoin k (Set.range v)) RatFunc.X : Ω) =
      v b := hι.2
  rw [t1e_finrank_thm k k' Ω v b hXk hX]
  exact lE.finrank_eq.symm

set_option hygiene false in
local notation "𝔽" => IntermediateField.adjoin k' (Set.range v)

theorem isConstExt_presentationHomToExtendedAdjoin (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type) [Field Ω]
    [Algebra k Ω] (k' : IntermediateField k Ω) {n : ℕ} (v : Fin n → Ω) (b : Fin n)
    (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι)
    [Algebra (RatFunc k') 𝔽] [IsScalarTower k' (RatFunc k') 𝔽] [FiniteDimensional (RatFunc k') 𝔽]
    (hX : (algebraMap (RatFunc k') 𝔽 RatFunc.X : Ω) = v b) :
    IsConstExt k k' (presentationHomToExtendedAdjoin k Ω k' v G ι hι.1) := by
  have hc : ∀ c : k, presentationHomToExtendedAdjoin k Ω k' v G ι hι.1 (algebraMap k G c) =
      algebraMap k' 𝔽 (algebraMap k k' c) := by
    intro c
    apply Subtype.ext
    show ι (algebraMap k G c) = (𝔽).val (algebraMap k' 𝔽 (algebraMap k k' c))
    rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply k k' Ω]
  have e : (presentationHomToExtendedAdjoin k Ω k' v G ι hι.1).comp (algebraMap (RatFunc k) G) =
      (algebraMap (RatFunc k') 𝔽).comp (constExt k k') := by
    apply ratFunc_ringHom_ext₂
    · intro c
      simp only [RingHom.comp_apply]
      rw [ext_constExt_C, ← IsScalarTower.algebraMap_apply k' (RatFunc k') 𝔽,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) G]
      exact hc c
    · apply Subtype.ext
      simp only [RingHom.comp_apply]
      rw [constExt_X, hX]
      exact hι.2
  exact ⟨fun g => DFunLike.congr_fun e g, hc, finrank_adjoin_eq_finrank_presentation k Ω k' v b G ι hι hX⟩

theorem presentationConstantExtension_holds : presentationConstantExtension := by
  intro k _ _ _ Ω _ _ k' n v b G _ _ _ _ _ ι hι hb
  obtain ⟨i1, i2, i3, hX⟩ := t1_pres k' Ω v (v b)
    (IntermediateField.subset_adjoin k' _ ⟨b, rfl⟩) hb
    (fun j => exists_polynomial_root_coordinate_constExt k Ω k' v b G ι hι j)
  exact ⟨IntermediateField.adjoin k' (Set.range v), inferInstance, inferInstance, i1, i3, i2,
    AlgEquiv.refl, presentationHomToExtendedAdjoin k Ω k' v G ι hι.1, isConstExt_presentationHomToExtendedAdjoin k Ω k' v b G ι hι hX, hX,
    fun g => rfl⟩

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
