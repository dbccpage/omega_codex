import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.FinitelyGenerated.FaithfullyFlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_isSeparated_and_quasiCompact_of_isIntegralHom_of_surjective

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u
open CategoryTheory.Limits

theorem solution
    {B : Type u} [CommRing B] {M X : Scheme.{u}} (πM : M ⟶ Spec (CommRingCat.of B))
    (πX : X ⟶ Spec (CommRingCat.of B)) (π : M ⟶ X) (hπX : π ≫ πX = πM)
    (hint : IsIntegralHom π) (hsurj : Function.Surjective π.base)
    (hsep : IsSeparated πM) (hqc : QuasiCompact πM) :
    IsSeparated πX ∧ QuasiCompact πX := by
  haveI := hint
  haveI hπsurj : Surjective π := ⟨hsurj⟩
  haveI := hsep
  haveI := hqc
  constructor
  ·
    let ππ : pullback πM πM ⟶ pullback πX πX :=
      pullback.map πM πM πX πX π π (𝟙 _) ((Category.comp_id _).trans hπX.symm) ((Category.comp_id _).trans hπX.symm)
    have hUC : UniversallyClosed ππ :=
      MorphismProperty.pullbackMap (P := @UniversallyClosed) (inferInstance : UniversallyClosed π)
        (inferInstance : UniversallyClosed π) hπX.symm hπX.symm
    have hS : Surjective ππ :=
      MorphismProperty.pullbackMap (P := @Surjective) hπsurj hπsurj hπX.symm hπX.symm
    have hsq : pullback.diagonal πM ≫ ππ = π ≫ pullback.diagonal πX := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.diagonal_fst,
          Category.id_comp, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.diagonal_snd,
          Category.id_comp, pullback.diagonal_snd, Category.comp_id]
    have hrange : Set.range (pullback.diagonal πX) = ππ '' Set.range (pullback.diagonal πM) := by
      rw [← Set.range_comp]
      change Set.range (pullback.diagonal πX).base = Set.range ((pullback.diagonal πM ≫ ππ).base)
      rw [hsq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hsurj,
        Set.image_univ]
    have hclosed : IsClosed (Set.range (pullback.diagonal πX)) := by
      rw [hrange]
      exact ππ.isClosedMap _ (pullback.diagonal πM).isClosedEmbedding.isClosed_range
    exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩
  ·
    constructor
    intro U hU hUc
    have : πX ⁻¹' U = π '' (πM ⁻¹' U) := by
      rw [← hπX]
      change πX.base ⁻¹' U = π.base '' ((π ≫ πX).base ⁻¹' U)
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, Set.image_preimage_eq _ hsurj]
    rw [this]
    exact (QuasiCompact.isCompact_preimage U hU hUc).image π.continuous
end S_AlgebraicGeometry_Scheme_isSeparated_and_quasiCompact_of_isIntegralHom_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u

theorem AlgebraicGeometry.Scheme.isSeparated_and_quasiCompact_of_isIntegralHom_of_surjective
    {B : Type u} [CommRing B] {M X : Scheme.{u}} (πM : M ⟶ Spec (CommRingCat.of B))
    (πX : X ⟶ Spec (CommRingCat.of B)) (π : M ⟶ X) (hπX : π ≫ πX = πM)
    (hint : IsIntegralHom π) (hsurj : Function.Surjective π.base)
    (hsep : IsSeparated πM) (hqc : QuasiCompact πM) :
    IsSeparated πX ∧ QuasiCompact πX := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isSeparated_and_quasiCompact_of_isIntegralHom_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u v w

namespace FinitePresentationDescent

theorem exists_surjective_of_projective_of_faithfullyFlat
    (A : Type v) (B : Type w) [CommRing A] [AddCommGroup B] [Module A B]
    [Module.Projective A B] [Module.Finite A B] [Module.FaithfullyFlat A B] :
    ∃ (k : ℕ) (φ : (Fin k → B) →ₗ[A] A), Function.Surjective φ := by
  classical

  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' A B
  obtain ⟨i, hi⟩ := Module.projective_lifting_property π LinearMap.id hπ

  let f : Fin k → (B →ₗ[A] A) := fun j => (LinearMap.proj j) ∘ₗ i

  let τ : Ideal A := ⨆ j, LinearMap.range (f j)
  have hB : (⊤ : Submodule A B) ≤ τ • (⊤ : Submodule A B) := by
    rintro x -
    have hx : x = π (i x) := (LinearMap.congr_fun hi x).symm
    have : i x = ∑ j, (f j x) • (Pi.single j (1 : A) : Fin k → A) := by
      ext j'; simp [f, Pi.single_apply, Finset.sum_apply]
    rw [hx, this, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem_smul (Submodule.mem_iSup_of_mem j ⟨x, rfl⟩) Submodule.mem_top
  have hτ : τ = ⊤ := by
    have h := (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A B).1 inferInstance
    exact h.2 τ (le_antisymm le_top hB)

  have h1 : (1 : A) ∈ ⨆ j, LinearMap.range (f j) := by rw [show (⨆ j, LinearMap.range (f j)) = τ from rfl, hτ]; trivial
  obtain ⟨c, hc, hcsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1

  choose x hx using fun j => LinearMap.mem_range.1 (hc j)
  refine ⟨k, ∑ j, (f j) ∘ₗ (LinearMap.proj j), ?_⟩
  intro a
  refine ⟨fun j => a • x j, ?_⟩
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, map_smul, hx]
  rw [← Finset.smul_sum]
  have : (∑ j, (c j : A)) = 1 := by
    rw [← hcsum, Finsupp.sum_fintype]
    exact fun _ => rfl
  rw [this, smul_eq_mul, mul_one]

theorem finitePresentation_of_projective_of_faithfullyFlat
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Projective A B] [Module.Finite A B] [Module.FaithfullyFlat A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by
  classical
  haveI : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  haveI : Algebra.FinitePresentation A B := inferInstance
  haveI : Algebra.FiniteType R B := inferInstance
  haveI hft : Algebra.FiniteType R A := Algebra.FiniteType.of_faithfullyFlat_of_finitePresentation R A B
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let P := MvPolynomial (Fin n) R
  letI algPA : Algebra P A := f.toRingHom.toAlgebra
  haveI : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  letI algPB : Algebra P B := ((algebraMap A B).comp f.toRingHom).toAlgebra
  haveI : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq (fun p => rfl)
  haveI : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R B r = algebraMap A B (f (algebraMap R P r))
    rw [f.commutes, ← IsScalarTower.algebraMap_apply])
  haveI : Algebra.FinitePresentation P B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P B
  haveI : Module.Finite P A :=
    Module.Finite.of_surjective (Algebra.linearMap P A) (by
      intro a; obtain ⟨p, rfl⟩ := hf a; exact ⟨p, rfl⟩)
  haveI : Module.Finite P B := Module.Finite.trans A B
  haveI : Module.FinitePresentation P B := Module.FinitePresentation.of_finite_of_finitePresentation P B

  obtain ⟨k, φ, hφ⟩ := exists_surjective_of_projective_of_faithfullyFlat A B
  obtain ⟨x0, hx0⟩ := hφ 1
  let σ : A →ₗ[A] (Fin k → B) := LinearMap.toSpanSingleton A (Fin k → B) x0
  have hφσ : ∀ a, φ (σ a) = a := by
    intro a; simp [σ, LinearMap.toSpanSingleton_apply, map_smul, hx0]
  let g : (Fin k → B) →ₗ[A] (Fin k → B) := LinearMap.id - σ ∘ₗ φ
  have hker : LinearMap.ker φ = LinearMap.range g := by
    ext x
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      simp [g, LinearMap.mem_ker.mp hx]
    · rintro ⟨y, rfl⟩
      simp [g, LinearMap.mem_ker, hφσ]
  let φP : (Fin k → B) →ₗ[P] A := φ.restrictScalars P
  have hφP : Function.Surjective φP := hφ
  have hkerP : (LinearMap.ker φP).FG := by
    have h1 : LinearMap.ker φP = LinearMap.range (g.restrictScalars P) := by
      ext x
      change x ∈ LinearMap.ker φ ↔ _
      rw [hker]
      simp [LinearMap.mem_range]
    rw [h1, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  haveI : Module.FinitePresentation P A := Module.finitePresentation_of_surjective φP hφP hkerP
  haveI : Algebra.FinitePresentation P A := inferInstance
  exact Algebra.FinitePresentation.trans (R := R) (A := P) (B := A)

theorem finitePresentation_of_finite_of_faithfullyFlat
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Finite A B] [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B]
    [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by
  haveI : Module.FinitePresentation A B := Module.FinitePresentation.of_finite_of_finitePresentation A B
  haveI : Module.Projective A B :=
    (Module.freeLocus_eq_univ_iff (R := A) (M := B)).1 (Module.freeLocus_eq_univ (R := A) (M := B))
  exact finitePresentation_of_projective_of_faithfullyFlat R A B

end FinitePresentationDescent

theorem solution
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite p] [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation (p ≫ g)] :
    LocallyOfFinitePresentation g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)]
  intro U V e
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  have hW : IsAffineOpen (p ⁻¹ᵁ (V : Y.Opens)) := hV.preimage p
  let W : X.affineOpens := ⟨p ⁻¹ᵁ (V : Y.Opens), hW⟩
  have eW : (W : X.Opens) ≤ (p ≫ g) ⁻¹ᵁ (U : Z.Opens) := by
    change p ⁻¹ᵁ (V : Y.Opens) ≤ (p ≫ g) ⁻¹ᵁ (U : Z.Opens)
    rw [Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono p e

  set φRA : (Γ(Z, U) : Type u) →+* Γ(Y, V) := (g.appLE U V e).hom with hφRA
  set φAB : (Γ(Y, V) : Type u) →+* Γ(X, p ⁻¹ᵁ (V : Y.Opens)) :=
    (p.appLE V (p ⁻¹ᵁ (V : Y.Opens)) le_rfl).hom with hφAB
  have hcomp : φAB.comp φRA = ((p ≫ g).appLE U (p ⁻¹ᵁ (V : Y.Opens)) eW).hom := by
    rw [hφRA, hφAB, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]

  have hflat : φAB.Flat := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := @Flat) (f := p) inferInstance V W le_rfl
  have hfpAB : φAB.FinitePresentation := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f := p) inferInstance V W le_rfl
  have hfpRB : (φAB.comp φRA).FinitePresentation := by
    rw [hcomp]; exact HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f := p ≫ g) inferInstance U W eW
  have hfin : φAB.Finite := by
    have h : IsFinite p := inferInstance
    rw [HasAffineProperty.eq_targetAffineLocally (P := @IsFinite)] at h
    have h2 := ((targetAffineLocally_affineAnd_iff' RingHom.finite_respectsIso p).1 h).2 V hV
    rw [hφAB, ← Scheme.Hom.app_eq_appLE]
    exact h2

  have hsurj : Function.Surjective (PrimeSpectrum.comap φAB) := by
    intro 𝔭
    have hy : hV.fromSpec.base 𝔭 ∈ Set.range hV.fromSpec.base := ⟨𝔭, rfl⟩
    rw [hV.range_fromSpec] at hy
    obtain ⟨x, hx⟩ := p.surjective (hV.fromSpec.base 𝔭)
    have hxW : x ∈ p ⁻¹ᵁ (V : Y.Opens) := by
      change p.base x ∈ (V : Y.Opens); rw [hx]; exact hy
    have hxr : x ∈ Set.range hW.fromSpec.base := by rw [hW.range_fromSpec]; exact hxW
    obtain ⟨𝔮, rfl⟩ := hxr
    refine ⟨𝔮, ?_⟩
    apply hV.fromSpec.isOpenEmbedding.injective
    have hnat := IsAffineOpen.SpecMap_appLE_fromSpec p hV hW le_rfl
    have h1 : hV.fromSpec.base ((Spec.map (p.appLE V (p ⁻¹ᵁ (V : Y.Opens)) le_rfl)).base 𝔮) =
        p.base (hW.fromSpec.base 𝔮) := congrArg (fun h => h.base 𝔮) hnat
    rw [← hx, ← h1, hφAB]
    rfl

  algebraize [φRA, φAB, φAB.comp φRA]
  haveI : Module.FaithfullyFlat (Γ(Y, V) : Type u) (Γ(X, p ⁻¹ᵁ (V : Y.Opens)) : Type u) :=
    Module.FaithfullyFlat.of_comap_surjective hsurj
  exact FinitePresentationDescent.finitePresentation_of_finite_of_faithfullyFlat (Γ(Z, U) : Type u) (Γ(Y, V) : Type u)
    (Γ(X, p ⁻¹ᵁ (V : Y.Opens)) : Type u)
end S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_isFinite_of_flat_of_surjective
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite p] [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation (p ≫ g)] :
    LocallyOfFinitePresentation g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_LocallyOfFinitePresentation_of_comp_of_isFinite_of_flat_of_surjective.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_Scheme_isSeparated_quasiCompact_locallyOfFinitePresentation_of_quotient_of_finite

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (B : Type) [CommRing B] (X Y : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of B)) (πY : Y ⟶ Spec (CommRingCat.of B))
    (hsep : IsSeparated πX) (hqc : QuasiCompact πX) (hfp : LocallyOfFinitePresentation πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πY = πX)
    (hqfin : IsFinite q) (hqflat : Flat q) (hqfp : LocallyOfFinitePresentation q) (hqsurj : Function.Surjective q.base)
    (hqfib : ∀ x x' : X, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x')
    (hqdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ X), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom) :
    IsSeparated πY ∧ QuasiCompact πY ∧ LocallyOfFinitePresentation πY ∧
      (∀ F : Finset Y, ∃ U : Y.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) := by
  classical
  haveI := hqfin; haveI := hqflat; haveI := hqfp; haveI := hsep
  haveI : Surjective q := ⟨hqsurj⟩

  obtain ⟨hsepY, hqcY⟩ :=
    AlgebraicGeometry.Scheme.isSeparated_and_quasiCompact_of_isIntegralHom_of_surjective πX πY q hqπ inferInstance hqsurj hsep hqc

  have hfpY : LocallyOfFinitePresentation πY := by
    haveI : LocallyOfFinitePresentation (q ≫ πY) := by rw [hqπ]; exact hfp
    exact AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_isFinite_of_flat_of_surjective q πY
  refine ⟨hsepY, hqcY, hfpY, ?_⟩

  intro F
  haveI : Fintype Γ := Fintype.ofFinite Γ

  choose lift hlift using fun y : Y => hqsurj y
  let F' : Finset X := (F.product (Finset.univ : Finset Γ)).image fun p => (ρ p.2).hom.base (lift p.1)
  obtain ⟨U, hU, hFU⟩ := hAF F'

  let f : Γ → X.Opens := fun γ => (ρ γ).hom ⁻¹ᵁ U
  have hf : ∀ γ, IsAffineOpen (f γ) := fun γ => hU.preimage_of_isIso (ρ γ).hom
  have isAffineOpen_coverInter : ∀ s : Finset Γ, IsAffineOpen (U ⊓ s.inf f) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hU
    | insert a s ha ih =>
      rw [Finset.inf_insert, ← inf_assoc, inf_comm U (f a), inf_assoc]
      exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated πX (hf a) ih
  let V : X.Opens := U ⊓ (Finset.univ : Finset Γ).inf f
  have hV : IsAffineOpen V := isAffineOpen_coverInter _
  have hVeq : V = (Finset.univ : Finset Γ).inf f := by
    apply le_antisymm inf_le_right
    refine le_inf ?_ le_rfl
    have : f 1 = U := by
      show (ρ 1).hom ⁻¹ᵁ U = U
      rw [map_one]; rfl
    rw [← this]
    exact Finset.inf_le (Finset.mem_univ 1)

  have mem_inf_iff : ∀ (s : Finset Γ) (z : X), z ∈ s.inf f ↔ ∀ γ ∈ s, z ∈ f γ := by
    intro s z
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]

  have hpre : ∀ (γ : Γ) (s : Finset Γ), (ρ γ).hom ⁻¹ᵁ (s.inf f) = (s.image fun γ' => γ' * γ).inf f := by
    intro γ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.image_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]
      congr 1
      show (ρ γ).hom ⁻¹ᵁ ((ρ a).hom ⁻¹ᵁ U) = (ρ (a * γ)).hom ⁻¹ᵁ U
      rw [← Scheme.Hom.comp_preimage, map_mul, Aut.Aut_mul_def]
      rfl
  have hExp_neg_tsum_add_half_pairing : ∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ V = V := by
    intro γ
    rw [hVeq, hpre, Finset.image_univ_of_surjective (mul_right_surjective γ)]

  obtain ⟨W, hW, hqW⟩ := hqdesc V hV hExp_neg_tsum_add_half_pairing
  refine ⟨W, hW, fun y hy => ?_⟩
  have hmemU : ∀ γ : Γ, (ρ γ).hom.base (lift y) ∈ U := fun γ =>
    hFU _ (Finset.mem_image.mpr ⟨(y, γ), Finset.mem_product.mpr ⟨hy, Finset.mem_univ γ⟩, rfl⟩)
  have hmemV : lift y ∈ V := by
    refine ⟨?_, (mem_inf_iff _ _).mpr fun γ _ => hmemU γ⟩
    have := hmemU 1
    rwa [map_one] at this
  rw [← hqW] at hmemV
  rw [← hlift y]
  exact hmemV
end S_AlgebraicGeometry_Scheme_isSeparated_quasiCompact_locallyOfFinitePresentation_of_quotient_of_finite
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.isSeparated_quasiCompact_locallyOfFinitePresentation_of_quotient_of_finite
    (B : Type) [CommRing B] (X Y : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of B)) (πY : Y ⟶ Spec (CommRingCat.of B))
    (hsep : IsSeparated πX) (hqc : QuasiCompact πX) (hfp : LocallyOfFinitePresentation πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πY = πX)
    (hqfin : IsFinite q) (hqflat : Flat q) (hqfp : LocallyOfFinitePresentation q) (hqsurj : Function.Surjective q.base)
    (hqfib : ∀ x x' : X, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x')
    (hqdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ X), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom) :
    IsSeparated πY ∧ QuasiCompact πY ∧ LocallyOfFinitePresentation πY ∧
      (∀ F : Finset Y, ∃ U : Y.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isSeparated_quasiCompact_locallyOfFinitePresentation_of_quotient_of_finite.solution
end
