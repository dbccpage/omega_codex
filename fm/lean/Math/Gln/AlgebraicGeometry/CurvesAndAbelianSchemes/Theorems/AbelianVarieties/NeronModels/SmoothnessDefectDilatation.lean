import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.OfUnramifiedStandardSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.CommutativeRings.PolynomialRingStandardSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.AffineDilatation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.UniversalProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.RegularGenerator
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.SmoothnessDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AffineDilatation.Localization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Smooth.LocalPresentationKaehlerBasis
section
namespace FermatProofs.S_IsDiscreteValuationRing_length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod

set_option autoImplicit false

open Module

universe u

namespace LatticeDrop

section Generic

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

abbrev SQ (A B : Submodule R M) : Type _ := ↥B ⧸ (A.comap B.subtype)

theorem length_SQ_add (A B C : Submodule R M) (hAB : A ≤ B) (hBC : B ≤ C) :
    Module.length R (SQ A C) = Module.length R (SQ A B) + Module.length R (SQ B C) := by

  let f : SQ A B →ₗ[R] SQ A C :=
    (A.comap B.subtype).mapQ (A.comap C.subtype) (Submodule.inclusion hBC) (fun x hx => by simpa using hx)
  let g : SQ A C →ₗ[R] SQ B C :=
    (A.comap C.subtype).mapQ (B.comap C.subtype) LinearMap.id (fun x hx => by exact hAB hx)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hfg : Function.Exact f g := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero] at hy

      refine ⟨Submodule.Quotient.mk ⟨(y : M), hy⟩, ?_⟩
      rw [Submodule.mapQ_apply]
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.mapQ_apply] at hx
      rw [← hx, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
      exact x.2
  exact Module.length_eq_add_of_exact f g hf hg hfg

variable [IsDomain R]

def sat (P : Submodule R M) : Submodule R M := (Submodule.torsion R (M ⧸ P)).comap P.mkQ

theorem mem_sat {P : Submodule R M} {x : M} : x ∈ sat P ↔ ∃ a : R, a ≠ 0 ∧ a • x ∈ P := by
  simp only [sat, Submodule.mem_comap, Submodule.mkQ_apply, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, nonZeroDivisors.ne_zero a.2, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact ha
  · rintro ⟨a, ha0, ha⟩
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
    change a • (Submodule.Quotient.mk x : M ⧸ P) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ha

theorem le_sat (P : Submodule R M) : P ≤ sat P := fun x hx =>
  mem_sat.mpr ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩

theorem length_torsion_quot (F P : Submodule R M) (hPF : P ≤ F) :
    Module.length R (Submodule.torsion R (↥F ⧸ P.comap F.subtype)) = Module.length R (SQ P (F ⊓ sat P)) := by

  let φ : ↥(F ⊓ sat P) →ₗ[R] (↥F ⧸ P.comap F.subtype) :=
    (P.comap F.subtype).mkQ.comp (Submodule.inclusion inf_le_left)
  have hker : LinearMap.ker φ = P.comap (F ⊓ sat P).subtype := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply]
    rfl
  have hrange : LinearMap.range φ = Submodule.torsion R (↥F ⧸ P.comap F.subtype) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, ha0, ha⟩ := mem_sat.mp x.2.2
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
      change a • (P.comap F.subtype).mkQ (Submodule.inclusion inf_le_left x) = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ha
    · intro hy
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.mem_torsion_iff] at hy
      obtain ⟨a, ha⟩ := hy
      have hy' : (y : M) ∈ sat P := by
        rw [mem_sat]
        refine ⟨a, nonZeroDivisors.ne_zero a.2, ?_⟩
        have : (a : R) • Submodule.Quotient.mk (p := P.comap F.subtype) y = 0 := ha
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
        exact this
      exact ⟨⟨y, y.2, hy'⟩, rfl⟩
  rw [← hrange]
  exact ((LinearMap.quotKerEquivRange φ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker).length_eq

end Generic

section Main

open Pointwise

variable {R : Type u} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

theorem length_torsion_quot_top (P : Submodule R M) :
    Module.length R (Submodule.torsion R (M ⧸ P)) = Module.length R (SQ P (sat P)) := by
  let φ : ↥(sat P) →ₗ[R] (M ⧸ P) := P.mkQ.comp (sat P).subtype
  have hker : LinearMap.ker φ = P.comap (sat P).subtype := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
  have hrange : LinearMap.range φ = Submodule.torsion R (M ⧸ P) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [← hrange]
  exact ((LinearMap.quotKerEquivRange φ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker).length_eq

variable [NoZeroSMulDivisors R M]

theorem sat_smul_eq (a : R) (ha : a ≠ 0) (P : Submodule R M) : sat (a • P) = sat P := by
  ext x
  simp only [mem_sat]
  constructor
  · rintro ⟨b, hb0, hb⟩
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
    exact ⟨b, hb0, hyx ▸ P.smul_mem a hy⟩
  · rintro ⟨b, hb0, hb⟩
    refine ⟨a * b, mul_ne_zero ha hb0, ?_⟩
    rw [mul_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hb, rfl⟩

theorem length_SQ_smul (a : R) (ha : a ≠ 0) (A B : Submodule R M) (hAB : A ≤ B) :
    Module.length R (SQ (a • A) (a • B)) = Module.length R (SQ A B) := by
  let f₀ : ↥B →ₗ[R] ↥(a • B) :=
    { toFun := fun y => ⟨a • (y : M), (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, y.2, rfl⟩⟩
      map_add' := fun y z => by
        apply Subtype.ext
        change a • ((y : M) + (z : M)) = a • (y : M) + a • (z : M)
        exact smul_add a _ _
      map_smul' := fun c y => by
        apply Subtype.ext
        change a • (c • (y : M)) = c • (a • (y : M))
        exact smul_comm a c _ }
  have hf₀ : ∀ y : ↥B, ((f₀ y : ↥(a • B)) : M) = a • (y : M) := fun y => rfl
  let f : SQ A B →ₗ[R] SQ (a • A) (a • B) :=
    (A.comap B.subtype).mapQ ((a • A).comap (a • B).subtype) f₀ (fun y hy => by
      simp only [Submodule.mem_comap, Submodule.subtype_apply, hf₀]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy, rfl⟩)
  symm
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).length_eq
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, hf₀] at hx
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have : (z : M) = x := smul_right_injective M ha hzx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [Submodule.mem_comap, Submodule.subtype_apply, ← this]; exact hz)
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp y.2
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext hzy

omit [NoZeroSMulDivisors R M] in

theorem finrank_SQ_eq_zero [Module.Finite R M] [IsNoetherianRing R] (A B : Submodule R M) (hB : B ≤ sat A) :
    Module.finrank R (SQ A B) = 0 := by
  rw [Module.finrank_eq_zero_iff_isTorsion]
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, ha0, ha⟩ := mem_sat.mp (hB x.2)
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
  change a • (Submodule.Quotient.mk x : SQ A B) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ha

omit [NoZeroSMulDivisors R M] in

theorem length_quot_smul_top_of_free {L : Type*} [AddCommGroup L] [Module R L] [Module.Free R L] [Module.Finite R L]
    (π : R) (hπ : (Ideal.span {π} : Ideal R).IsMaximal) :
    Module.length R (L ⧸ (π • (⊤ : Submodule R L))) = Module.finrank R L := by
  set ρ := Module.finrank R L
  let b := Module.finBasis R L
  let e : L ≃ₗ[R] (Fin ρ → R) := b.equivFun
  have hmap : (π • (⊤ : Submodule R L)).map (e : L →ₗ[R] (Fin ρ → R)) =
      Submodule.pi Set.univ (fun _ : Fin ρ => (Ideal.span {π} : Ideal R)) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      refine ⟨e z i, ?_⟩
      rw [LinearEquiv.coe_coe, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · intro hv
      choose c hc using hv
      refine ⟨e.symm (π • c), (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨e.symm c, trivial, by rw [map_smul]⟩, ?_⟩
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact hc i
  have e₁ : (L ⧸ (π • (⊤ : Submodule R L))) ≃ₗ[R] ((Fin ρ → R) ⧸ Submodule.pi Set.univ (fun _ : Fin ρ => (Ideal.span {π} : Ideal R))) :=
    Submodule.Quotient.equiv _ _ e hmap
  have e₂ := Submodule.quotientPi (fun _ : Fin ρ => (Ideal.span {π} : Ideal R))
  rw [e₁.length_eq, e₂.length_eq, Module.length_pi_of_fintype]
  have h1 : Module.length R (R ⧸ (Ideal.span {π} : Ideal R)) = 1 := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
    exact ⟨Ideal.span {π}, hπ, ⟨LinearEquiv.refl _ _⟩⟩
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem main [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R ((Fin r → R) × (Fin n → R)))
    (hN : (Ideal.span {π ^ 2} : Ideal R) • N'' ≤ (⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))) :
    Module.length R (Submodule.torsion R (((Fin r → R) × (Fin n → R)) ⧸ N'')) + Module.finrank R N'' ≤
      Module.length R (Submodule.torsion R
        (↥((⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R) • N'').comap ((⊤ : Submodule R (Fin r → R)).prod
            ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))).subtype)) := by

  set F : Submodule R ((Fin r → R) × (Fin n → R)) :=
    (⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R))) with hF
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπ2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hπ0
  haveI : NoZeroSMulDivisors R ((Fin r → R) × (Fin n → R)) := ⟨fun {c x} h => by
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have h1 : c • x.1 = 0 := congrArg Prod.fst h
      have h2 : c • x.2 = 0 := congrArg Prod.snd h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hc
      · have := congrFun h2 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hc⟩
  have hNeq : (Ideal.span {π ^ 2} : Ideal R) • N'' = (π ^ 2) • N'' := Submodule.ideal_span_singleton_smul _ _
  rw [hNeq] at hN ⊢

  have hmemF : ∀ x : (Fin r → R) × (Fin n → R), π • x ∈ F := by
    intro x
    rw [hF, Submodule.mem_prod]
    refine ⟨trivial, ?_⟩
    change π • x.2 ∈ (Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R))
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) trivial

  set L' := sat N'' with hL'
  set L := F ⊓ L' with hL
  have hsat : sat ((π ^ 2) • N'') = L' := sat_smul_eq _ hπ2 _
  have hN''L' : N'' ≤ L' := le_sat N''
  have h1 : (π ^ 2) • N'' ≤ (π ^ 2) • L' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hN''L' hy, rfl⟩
  have h2 : (π ^ 2) • L' ≤ L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    refine ⟨?_, L'.smul_mem _ hy⟩
    rw [pow_two, mul_smul]
    exact hmemF _
  have h3 : L ≤ L' := inf_le_right
  have hπL' : π • L' ≤ L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨hmemF _, L'.smul_mem _ hy⟩

  rw [length_torsion_quot F ((π ^ 2) • N'') hN, hsat]

  rw [length_torsion_quot_top N'']

  rw [length_SQ_add ((π ^ 2) • N'') ((π ^ 2) • L') L h1 h2, length_SQ_smul _ hπ2 _ _ hN''L']

  have hdrop : Module.length R (SQ (π • L') L') ≤ Module.length R (SQ ((π ^ 2) • L') L) := by
    let g₀ : ↥L' →ₗ[R] ↥L :=
      { toFun := fun y => ⟨π • (y : (Fin r → R) × (Fin n → R)), hπL' ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, y.2, rfl⟩)⟩
        map_add' := fun y z => by
          apply Subtype.ext
          change π • ((y : (Fin r → R) × (Fin n → R)) + z) = π • (y : (Fin r → R) × (Fin n → R)) + π • (z : (Fin r → R) × (Fin n → R))
          exact smul_add π _ _
        map_smul' := fun c y => by
          apply Subtype.ext
          change π • (c • (y : (Fin r → R) × (Fin n → R))) = c • (π • (y : (Fin r → R) × (Fin n → R)))
          exact smul_comm π c _ }
    have hg₀ : ∀ y : ↥L', ((g₀ y : ↥L) : (Fin r → R) × (Fin n → R)) = π • (y : (Fin r → R) × (Fin n → R)) := fun y => rfl
    let g : SQ (π • L') L' →ₗ[R] SQ ((π ^ 2) • L') L :=
      ((π • L').comap L'.subtype).mapQ (((π ^ 2) • L').comap L.subtype) g₀ (fun y hy => by
        simp only [Submodule.mem_comap, Submodule.subtype_apply, hg₀] at hy ⊢
        obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, ?_⟩
        rw [← hzy, pow_two, mul_smul])
    apply Module.length_le_of_injective g
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, hg₀] at hx
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [pow_two, mul_smul] at hzx
    have hzx' : π • z = (x : (Fin r → R) × (Fin n → R)) := smul_right_injective _ hπ0 hzx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, hzx'⟩)

  haveI : IsNoetherianRing R := inferInstance
  haveI : Module.Finite R ↥L' := Module.Finite.of_injective L'.subtype L'.injective_subtype
  haveI : Module.Free R ↥L' := Module.free_of_finite_type_torsion_free'
  have hmax : (Ideal.span {π} : Ideal R).IsMaximal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact IsLocalRing.maximalIdeal.isMaximal R
  have hcomap : (π • L').comap L'.subtype = π • (⊤ : Submodule R ↥L') := by
    ext y
    simp only [Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨z, hz⟩, trivial, Subtype.ext hzy⟩
    · intro hy
      obtain ⟨z, -, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, z.2, congrArg Subtype.val hzy⟩
  have hlen : Module.length R (SQ (π • L') L') = Module.finrank R ↥L' := by
    change Module.length R (↥L' ⧸ (π • L').comap L'.subtype) = _
    rw [hcomap]
    exact length_quot_smul_top_of_free π hmax
  have hrank : Module.finrank R ↥L' = Module.finrank R ↥N'' := by
    have h := Submodule.finrank_quotient_add_finrank (N''.comap L'.subtype)
    rw [show Module.finrank R (↥L' ⧸ N''.comap L'.subtype) = 0 from finrank_SQ_eq_zero N'' L' le_rfl, zero_add,
      (Submodule.comapSubtypeEquivOfLe hN''L').finrank_eq] at h
    exact h.symm

  calc Module.length R (SQ N'' L') + (Module.finrank R ↥N'' : ℕ∞)
      = Module.length R (SQ N'' L') + Module.length R (SQ (π • L') L') := by rw [hlen, hrank]
    _ ≤ Module.length R (SQ N'' L') + Module.length R (SQ ((π ^ 2) • L') L) := by gcongr

end Main

end LatticeDrop

theorem solution
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (π : R') (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R' ((Fin r → R') × (Fin n → R')))
    (hN : (Ideal.span {π ^ 2} : Ideal R') • N'' ≤ (⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) :
    Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N'')) + Module.finrank R' N'' ≤
      Module.length R' (Submodule.torsion R'
        (↥((⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R') • N'').comap ((⊤ : Submodule R' (Fin r → R')).prod
            ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))).subtype)) :=
  LatticeDrop.main π hπ r n N'' hN
end S_IsDiscreteValuationRing_length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod
end FermatProofs
end
section

set_option autoImplicit false

open Module

universe u

theorem IsDiscreteValuationRing.length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (π : R') (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R' ((Fin r → R') × (Fin n → R')))
    (hN : (Ideal.span {π ^ 2} : Ideal R') • N'' ≤ (⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) :
    Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N'')) + Module.finrank R' N'' ≤
      Module.length R' (Submodule.torsion R'
        (↥((⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R') • N'').comap ((⊤ : Submodule R' (Fin r → R')).prod
            ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))).subtype)) := by p2m_exact_reverting @_root_.FermatProofs.S_IsDiscreteValuationRing_length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod.solution
end
section
namespace FermatProofs.S_KaehlerDifferential_nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace Conormal29

section

variable (R C A R' : Type u) [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R']

noncomputable def ψ : R' ⊗[C] Ω[C⁄R] →ₗ[R'] R' ⊗[A] Ω[A⁄R] :=
  ((KaehlerDifferential.mapBaseChange R C A).baseChange R') ∘ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm.toLinearMap

noncomputable def N : Submodule R' (R' ⊗[C] Ω[C⁄R]) :=
  Submodule.span R' (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C))

omit [Algebra R A] [IsScalarTower R C A] in
theorem cancelBaseChange_symm_tmul (r : R') (ω : Ω[C⁄R]) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm (r ⊗ₜ[C] ω) =
      r ⊗ₜ[A] ((1 : A) ⊗ₜ[C] ω) := rfl

theorem ψ_tmul (r : R') (ω : Ω[C⁄R]) :
    ψ R C A R' (r ⊗ₜ[C] ω) = r ⊗ₜ[A] KaehlerDifferential.map R R C A ω := by
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, mapBaseChange_tmul, one_smul]

variable {R C A R'}

theorem ψ_surjective (hsurj : Function.Surjective (algebraMap C A)) :
    Function.Surjective (ψ R C A R') := by
  have h1 : Function.Surjective ((KaehlerDifferential.mapBaseChange R C A).baseChange R') := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective R' (mapBaseChange_surjective R C A hsurj)
  exact h1.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm.surjective

variable (R C A R') in
theorem N_le_ker : N R C A R' ≤ LinearMap.ker (ψ R C A R') := by
  rw [N, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ψ_tmul, map_D, RingHom.mem_ker.mp f.2, map_zero,
    TensorProduct.tmul_zero]

theorem ker_le_N (hsurj : Function.Surjective (algebraMap C A)) :
    LinearMap.ker (ψ R C A R') ≤ N R C A R' := by
  intro x hx
  have hgs : Function.Surjective (KaehlerDifferential.mapBaseChange R C A) :=
    mapBaseChange_surjective R C A hsurj

  have hy : LinearMap.lTensor R' (KaehlerDifferential.mapBaseChange R C A)
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]).symm x) = 0 := by
    rw [← LinearMap.baseChange_eq_ltensor]
    exact hx

  have hex : Function.Exact
      (LinearMap.lTensor R' (LinearMap.ker (KaehlerDifferential.mapBaseChange R C A)).subtype)
      (LinearMap.lTensor R' (KaehlerDifferential.mapBaseChange R C A)) :=
    lTensor_exact R' (LinearMap.exact_subtype_ker_map _) hgs
  obtain ⟨t, ht⟩ := (hex _).1 hy
  have hxE : x = TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]
      (LinearMap.lTensor R' (LinearMap.ker (KaehlerDifferential.mapBaseChange R C A)).subtype t) := by
    rw [ht, LinearEquiv.apply_symm_apply]
  rw [hxE]
  clear hxE ht hy hx

  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (N R C A R').zero_mem
  | tmul r k =>
    obtain ⟨κ, hκ⟩ := ((exact_kerCotangentToTensor_mapBaseChange R C A hsurj) k.1).1 k.2
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ κ
    rw [kerCotangentToTensor_toCotangent] at hκ
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hκ]
    change TensorProduct.AlgebraTensorModule.cancelBaseChange C A R' R' Ω[C⁄R]
      (r ⊗ₜ[A] ((1 : A) ⊗ₜ[C] D R C (f : C))) ∈ N R C A R'
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have : r ⊗ₜ[C] D R C (f : C) = r • ((1 : R') ⊗ₜ[C] D R C (f : C)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb

theorem ker_eq_N (hsurj : Function.Surjective (algebraMap C A)) :
    LinearMap.ker (ψ R C A R') = N R C A R' :=
  le_antisymm (ker_le_N hsurj) (N_le_ker R C A R')

end

end Conormal29

open Conormal29

theorem solution
    {R C A R' : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R'] :
    Nonempty ((R' ⊗[A] Ω[A⁄R]) ≃ₗ[R']
      ((R' ⊗[C] Ω[C⁄R]) ⧸ Submodule.span R'
        (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C)))) := by
  have e0 := Submodule.quotEquivOfEq _ _ (ker_eq_N (R := R) (C := C) (A := A) (R' := R') hsurj).symm
  have e1 := LinearMap.quotKerEquivOfSurjective _ (ψ_surjective (R := R) (C := C) (A := A) (R' := R') hsurj)
  exact ⟨(e0.trans e1).symm⟩
end S_KaehlerDifferential_nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

theorem KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    {R C A R' : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing R']
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    [Algebra A R'] [Algebra C R'] [IsScalarTower C A R'] :
    Nonempty ((R' ⊗[A] Ω[A⁄R]) ≃ₗ[R']
      ((R' ⊗[C] Ω[C⁄R]) ⧸ Submodule.span R'
        (Set.range fun f : RingHom.ker (algebraMap C A) => (1 : R') ⊗ₜ[C] D R C (f : C)))) := by p2m_exact_reverting @_root_.FermatProofs.S_KaehlerDifferential_nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective.solution
end
section
namespace FermatProofs.IndexOneDifferentialIndependence

set_option autoImplicit false

open TensorProduct KaehlerDifferential NeronModelInfra

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    {n : ℕ} (z : Fin n → C)
    (hIJ : RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)))
    (hlin : LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
      fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
        D R A (algebraMap C A (z j)))
    (hN : ∀ g : C,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : C →ₐ[R] R'', RingHom.ker (algebraMap C A) ≤ RingHom.ker c.toRingHom →
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) →
      g ∈ Ideal.span (insert (algebraMap R C π) (Set.range z))) :
    RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)) ^ 2 := by
  classical
  set π' : C := algebraMap R C π with hπ'
  set J : Ideal C := Ideal.span (insert π' (Set.range z)) with hJ
  have hπJ : π' ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hzJ : ∀ j, z j ∈ J := fun j => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  intro f hf

  have hfJ : f ∈ J := hIJ hf
  rw [hJ, Ideal.mem_span_insert] at hfJ
  obtain ⟨g, h, hh, hfgh⟩ := hfJ
  obtain ⟨gj, hgj⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hh
  let φ := algebraMap C A
  have hφf : φ f = 0 := hf

  let ι : Ω[A⁄R] →ₗ[C] (C ⧸ J) ⊗[C] Ω[A⁄R] := TensorProduct.mk C (C ⧸ J) Ω[A⁄R] 1
  have hιsmul : ∀ (c : C) (ω : Ω[A⁄R]), ι (φ c • ω) = (Ideal.Quotient.mk J c) • ι ω := by
    intro c ω
    rw [algebraMap_smul, map_smul]
    show c • ((1 : C ⧸ J) ⊗ₜ[C] ω) = (Ideal.Quotient.mk J c) • ((1 : C ⧸ J) ⊗ₜ[C] ω)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
    rfl
  have hιJ : ∀ (c : C), c ∈ J → ∀ ω : Ω[A⁄R], ι (φ c • ω) = 0 := by
    intro c hc ω
    rw [hιsmul, Ideal.Quotient.eq_zero_iff_mem.mpr hc, zero_smul]
  have hDπ : D R A (φ π') = 0 := by
    show D R A (algebraMap C A (algebraMap R C π)) = 0
    rw [← IsScalarTower.algebraMap_apply R C A π, Derivation.map_algebraMap]
  have hDf : D R A (φ f) = φ π' • D R A (φ g) +
      ∑ j, (φ (gj j) • D R A (φ (z j)) + φ (z j) • D R A (φ (gj j))) := by
    rw [hfgh, ← hgj, map_add, map_mul, map_sum, map_add, Derivation.leibniz, hDπ, smul_zero, zero_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Derivation.leibniz]
  have hsum : ∑ j, (Ideal.Quotient.mk J (gj j)) • ι (D R A (φ (z j))) = 0 := by
    have h0 : ι (D R A (φ f)) = 0 := by rw [hφf, map_zero, map_zero]
    rw [hDf, map_add, hιJ π' hπJ, zero_add, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, hιJ (z j) (hzJ j), add_zero, hιsmul]
  have hgjJ : ∀ j, gj j ∈ J := by
    intro j
    have := Fintype.linearIndependent_iff.mp hlin (fun j => Ideal.Quotient.mk J (gj j)) hsum j
    exact Ideal.Quotient.eq_zero_iff_mem.mp this

  have hhJ2 : h ∈ J ^ 2 := by
    rw [← hgj, pow_two]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hgjJ j) (hzJ j)

  have hgJ : g ∈ J := by
    refine hN g fun R'' _ _ _ _ _ hR'' c hker hspec => ?_
    have hm : IsLocalRing.maximalIdeal R'' = Ideal.span {algebraMap R R'' π} := by
      rw [← hR''.map_maximalIdeal, hπ, Ideal.map_span, Set.image_singleton]
    have hπ''ne : algebraMap R R'' π ≠ 0 := by
      intro h0
      have : IsLocalRing.maximalIdeal R'' = ⊥ := by rw [hm, h0, Ideal.span_singleton_eq_bot]
      exact IsDiscreteValuationRing.not_isField R'' (IsLocalRing.isField_iff_maximalIdeal_eq.mpr this)

    have hcf : c f = 0 := by
      have : f ∈ RingHom.ker c.toRingHom := hker hf
      exact this
    have hch : c h ∈ IsLocalRing.maximalIdeal R'' ^ 2 := by
      have h1 : J ^ 2 ≤ ((IsLocalRing.maximalIdeal R'').comap c) ^ 2 := Ideal.pow_right_mono hspec 2
      have h2 := (h1.trans (Ideal.le_comap_pow _ 2)) hhJ2
      exact h2
    have hcπ : c π' = algebraMap R R'' π := by rw [hπ']; exact c.commutes π
    rw [Ideal.mem_comap]

    have hrel : algebraMap R R'' π * c g = - c h := by
      have := congrArg c hfgh
      rw [hcf, map_add, map_mul, hcπ] at this
      linear_combination -this
    rw [hm, pow_two, Ideal.span_singleton_mul_span_singleton] at hch
    rw [hm, Ideal.mem_span_singleton]
    have : algebraMap R R'' π * algebraMap R R'' π ∣ algebraMap R R'' π * c g := by
      rw [hrel]; exact (Ideal.mem_span_singleton.mp hch).neg_right
    exact (mul_dvd_mul_iff_left hπ''ne).mp this

  rw [hfgh, pow_two]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hgJ hπJ) (pow_two J ▸ hhJ2)
end IndexOneDifferentialIndependence
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct KaehlerDifferential NeronModelInfra

universe u

theorem NeronModelInfra.le_sq_of_linearIndependent_tmul_D_of_forall_indexOne
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A))
    {n : ℕ} (z : Fin n → C)
    (hIJ : RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)))
    (hlin : LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
      fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
        D R A (algebraMap C A (z j)))
    (hN : ∀ g : C,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : C →ₐ[R] R'', RingHom.ker (algebraMap C A) ≤ RingHom.ker c.toRingHom →
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) →
      g ∈ Ideal.span (insert (algebraMap R C π) (Set.range z))) :
    RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)) ^ 2 := by p2m_exact_reverting @_root_.FermatProofs.IndexOneDifferentialIndependence.solution
end
section
namespace FermatProofs.S_Algebra_Etale_of_basis_eq_D

set_option autoImplicit false

open KaehlerDifferential

universe u v

theorem solution
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    {ι : Type v} [Finite ι] (x : ι → S) (b : Module.Basis ι S Ω[S⁄R]) (hb : ∀ i, b i = D R S (x i))
    [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]
    (hx : ∀ i, algebraMap (MvPolynomial ι R) S (MvPolynomial.X i) = x i) :
    Algebra.Etale (MvPolynomial ι R) S := by
  classical
  set A := MvPolynomial ι R with hAdef
  rcases subsingleton_or_nontrivial S with hS | hS
  · infer_instance

  haveI : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b (by
      rintro _ ⟨i, rfl⟩; exact ⟨x i, (hb i).symm⟩)
  haveI hSn : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R S := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
    haveI : Fintype ι := Fintype.ofFinite ι
    rw [rank_eq_card_basis b, Nat.card_eq_fintype_card]
  haveI hAn : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R A :=
    MvPolynomial.isStandardSmoothOfRelativeDimension_natCard R ι

  have hrange : LinearMap.range (KaehlerDifferential.mapBaseChange R A S) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : S) ⊗ₜ KaehlerDifferential.D R A (MvPolynomial.X i), ?_⟩
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hx, hb]
  haveI : Algebra.FormallyUnramified A S := by
    refine ⟨⟨fun ω₁ ω₂ => ?_⟩⟩
    have hzero : ∀ ω : Ω[S⁄A], ω = 0 := by
      intro ω
      obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective R A S ω
      have hη : η ∈ LinearMap.ker (KaehlerDifferential.map R A S S) := by
        rw [(KaehlerDifferential.exact_mapBaseChange_map R A S).linearMap_ker_eq, hrange]
        trivial
      exact hη
    rw [hzero ω₁, hzero ω₂]
  exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension (R := R) (Nat.card ι)
end S_Algebra_Etale_of_basis_eq_D
end FermatProofs
end
section

set_option autoImplicit false

open KaehlerDifferential

universe u v

theorem Algebra.Etale.of_basis_eq_D
    {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    {ι : Type v} [Finite ι] (x : ι → S) (b : Module.Basis ι S Ω[S⁄R]) (hb : ∀ i, b i = D R S (x i))
    [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]
    (hx : ∀ i, algebraMap (MvPolynomial ι R) S (MvPolynomial.X i) = x i) :
    Algebra.Etale (MvPolynomial ι R) S := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_Etale_of_basis_eq_D.solution
end
section
namespace FermatProofs.S_AffineDilatation_nonempty_algEquiv_mvPolynomial_sum

set_option autoImplicit false

universe u v

namespace PolyDil29

open AffineDilatation MvPolynomial

variable {R : Type u} [CommRing R] (π : R) (σ τ : Type v)

noncomputable abbrev J : Ideal (MvPolynomial (σ ⊕ τ) R) :=
  Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R)))

abbrev D : Type (max u v) := AffineDilatation.Ring (J π σ τ) (MvPolynomial.C π)

abbrev L : Type (max u v) := Localization.Away (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R)

noncomputable abbrev aPow : Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R) :=
  ⟨MvPolynomial.C π, Submonoid.mem_powers _⟩

theorem X_inr_mem (j : τ) : (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R) ∈ J π σ τ :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

noncomputable def v : σ ⊕ τ → D π σ τ
  | Sum.inl i => algebraMap (MvPolynomial (σ ⊕ τ) R) (D π σ τ) (MvPolynomial.X (Sum.inl i))
  | Sum.inr j => divElem (J π σ τ) (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j)) (X_inr_mem π σ τ j)

noncomputable def g : MvPolynomial (σ ⊕ τ) R →ₐ[R] D π σ τ := MvPolynomial.aeval (v π σ τ)

noncomputable def θ : MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  MvPolynomial.aeval fun k : σ ⊕ τ => match k with
    | Sum.inl i => MvPolynomial.X (Sum.inl i)
    | Sum.inr j => MvPolynomial.C π * MvPolynomial.X (Sum.inr j)

theorem θ_X_inl (i : σ) : θ π σ τ (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i) := by
  simp [θ]

theorem θ_X_inr (j : τ) :
    θ π σ τ (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C π * MvPolynomial.X (Sum.inr j) := by
  simp [θ]

theorem θ_C (r : R) : θ π σ τ (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [θ]

noncomputable def ψ : MvPolynomial (σ ⊕ τ) R →ₐ[R] L π σ τ :=
  ((subalgebra (J π σ τ) (MvPolynomial.C π)).val.restrictScalars R).comp (g π σ τ)

theorem ψ_apply (p : MvPolynomial (σ ⊕ τ) R) : ψ π σ τ p = ((g π σ τ p : D π σ τ) : L π σ τ) := rfl

theorem ψ_X_inl (i : σ) :
    ψ π σ τ (MvPolynomial.X (Sum.inl i)) =
      algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ) (MvPolynomial.X (Sum.inl i)) := by
  rw [ψ_apply, g, MvPolynomial.aeval_X]; rfl

theorem ψ_X_inr (j : τ) :
    ψ π σ τ (MvPolynomial.X (Sum.inr j)) =
      IsLocalization.mk' (L π σ τ) (MvPolynomial.X (Sum.inr j)) (aPow π σ τ) := by
  rw [ψ_apply, g, MvPolynomial.aeval_X]; rfl

theorem ψ_C (r : R) :
    ψ π σ τ (MvPolynomial.C r) = algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ) (MvPolynomial.C r) := by
  have hC : (MvPolynomial.C r : MvPolynomial (σ ⊕ τ) R) = algebraMap R (MvPolynomial (σ ⊕ τ) R) r := rfl
  rw [hC, AlgHom.commutes, IsScalarTower.algebraMap_apply R (MvPolynomial (σ ⊕ τ) R) (L π σ τ)]

theorem ψ_θ (p : MvPolynomial (σ ⊕ τ) R) : ψ π σ τ (θ π σ τ p) = algebraMap _ (L π σ τ) p := by
  suffices h : (ψ π σ τ).comp (θ π σ τ) = IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ τ) R) (L π σ τ) from
    AlgHom.congr_fun h p
  refine MvPolynomial.algHom_ext fun k => ?_
  rcases k with i | j
  · rw [AlgHom.comp_apply, θ_X_inl, ψ_X_inl]; rfl
  · rw [AlgHom.comp_apply, θ_X_inr, map_mul, ψ_C, ψ_X_inr]
    exact IsLocalization.mk'_spec' (L π σ τ) _ (aPow π σ τ)

theorem powers_le_nonZeroDivisors (hπ : IsSMulRegular R π) :
    Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R) ≤ nonZeroDivisors (MvPolynomial (σ ⊕ τ) R) := by
  rw [Submonoid.powers_le]
  have hreg : IsSMulRegular (MvPolynomial (σ ⊕ τ) R) π := by
    intro p q h
    ext m
    exact hπ (by simpa only [CompatibilityTheory.MvPolynomial.coeff_smul] using congrArg (MvPolynomial.coeff m) h)
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  rw [mul_comm, MvPolynomial.C_mul'] at hp
  exact hreg (show π • p = π • (0 : MvPolynomial (σ ⊕ τ) R) by rw [hp, smul_zero])

noncomputable def Θ : L π σ τ →+* L π σ τ :=
  IsLocalization.map (M := Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R))
    (T := Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R)) (L π σ τ)
    (θ π σ τ).toRingHom (by
      rw [Submonoid.powers_le, Submonoid.mem_comap]
      change θ π σ τ (MvPolynomial.C π) ∈ _
      rw [θ_C]; exact Submonoid.mem_powers _)

theorem Θ_ψ : (Θ π σ τ).comp (ψ π σ τ).toRingHom = algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · change Θ π σ τ (ψ π σ τ (MvPolynomial.C r)) = _
    rw [ψ_C, Θ, IsLocalization.map_eq]
    change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.C r)) = _
    rw [θ_C]
  · change Θ π σ τ (ψ π σ τ (MvPolynomial.X k)) = _
    rcases k with i | j
    · rw [ψ_X_inl, Θ, IsLocalization.map_eq]
      change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.X (Sum.inl i))) = _
      rw [θ_X_inl]
    · rw [ψ_X_inr, Θ, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.X (Sum.inr j))) =
        algebraMap _ (L π σ τ) (MvPolynomial.X (Sum.inr j)) * algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.C π))
      rw [θ_X_inr, θ_C, map_mul, mul_comm]

theorem g_injective (hπ : IsSMulRegular R π) : Function.Injective (g π σ τ) := by
  intro p q h
  have h' : ψ π σ τ p = ψ π σ τ q := by rw [ψ_apply, ψ_apply, h]
  have h'' : algebraMap _ (L π σ τ) p = algebraMap _ (L π σ τ) q := by
    rw [← Θ_ψ]; exact congrArg (Θ π σ τ) h'
  exact IsLocalization.injective (L π σ τ) (powers_le_nonZeroDivisors π σ τ hπ) h''

theorem gen_subset_range :
    gen (J π σ τ) (MvPolynomial.C π) ⊆ Set.range (ψ π σ τ) := by
  rintro _ ⟨q, hq, rfl⟩
  change IsLocalization.mk' (L π σ τ) q (aPow π σ τ) ∈ Set.range (ψ π σ τ)
  change q ∈ Submodule.span _ _ at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · exact ⟨1, by rw [map_one, IsLocalization.mk'_self]⟩
    · exact ⟨MvPolynomial.X (Sum.inr j), ψ_X_inr π σ τ j⟩
  | zero => exact ⟨0, by rw [map_zero, IsLocalization.mk'_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p + q, ?_⟩
    rw [map_add, hp, hq, IsLocalization.mk'_eq_mul_mk'_one x, IsLocalization.mk'_eq_mul_mk'_one y,
      IsLocalization.mk'_eq_mul_mk'_one (x + y), map_add, add_mul]
  | smul c x _ hx =>
    obtain ⟨p, hp⟩ := hx
    refine ⟨θ π σ τ c * p, ?_⟩
    rw [map_mul, hp, ψ_θ, smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul]

theorem g_surjective : Function.Surjective (g π σ τ) := by

  let T : Subalgebra (MvPolynomial (σ ⊕ τ) R) (L π σ τ) :=
    { carrier := Set.range (ψ π σ τ)
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p * q, map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun p => ⟨θ π σ τ p, ψ_θ π σ τ p⟩ }
  have hle : subalgebra (J π σ τ) (MvPolynomial.C π) ≤ T := Algebra.adjoin_le (gen_subset_range π σ τ)
  intro d
  obtain ⟨p, hp⟩ := hle d.2
  exact ⟨p, Subtype.ext hp⟩

noncomputable def e (hπ : IsSMulRegular R π) : D π σ τ ≃ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  (AlgEquiv.ofBijective (g π σ τ) ⟨g_injective π σ τ hπ, g_surjective π σ τ⟩).symm

theorem e_symm_apply (hπ : IsSMulRegular R π) (p : MvPolynomial (σ ⊕ τ) R) :
    (e π σ τ hπ).symm p = g π σ τ p := rfl

theorem e_apply_of_eq (hπ : IsSMulRegular R π) (d : D π σ τ) (p : MvPolynomial (σ ⊕ τ) R)
    (h : g π σ τ p = d) : e π σ τ hπ d = p := by
  rw [← h, ← e_symm_apply π σ τ hπ p, AlgEquiv.apply_symm_apply]

end PolyDil29

open PolyDil29 AffineDilatation in
theorem solution
    {R : Type u} [CommRing R] (π : R) (hπ : IsSMulRegular R π) (σ : Type v) (τ : Type v) :
    ∃ e : AffineDilatation.Ring
          (Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R))))
          (MvPolynomial.C π) ≃ₐ[R] MvPolynomial (σ ⊕ τ) R,
      (∀ i : σ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inl i))) = MvPolynomial.X (Sum.inl i)) ∧
      (∀ j : τ, e (AffineDilatation.divElem _ (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))) = MvPolynomial.X (Sum.inr j)) ∧
      (∀ j : τ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inr j))) =
          MvPolynomial.C π * MvPolynomial.X (Sum.inr j)) := by
  refine ⟨PolyDil29.e π σ τ hπ, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · apply e_apply_of_eq
    rw [g, MvPolynomial.aeval_X]; rfl
  · apply e_apply_of_eq
    rw [g, MvPolynomial.aeval_X]; rfl
  · apply e_apply_of_eq
    rw [map_mul, g, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply R (MvPolynomial (σ ⊕ τ) R) (D π σ τ), MvPolynomial.algebraMap_eq]
    exact algebraMap_mul_divElem (J π σ τ) (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j)) (X_inr_mem π σ τ j)
end S_AffineDilatation_nonempty_algEquiv_mvPolynomial_sum
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem AffineDilatation.nonempty_algEquiv_mvPolynomial_sum
    {R : Type u} [CommRing R] (π : R) (hπ : IsSMulRegular R π) (σ : Type v) (τ : Type v) :
    ∃ e : AffineDilatation.Ring
          (Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R))))
          (MvPolynomial.C π) ≃ₐ[R] MvPolynomial (σ ⊕ τ) R,
      (∀ i : σ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inl i))) = MvPolynomial.X (Sum.inl i)) ∧
      (∀ j : τ, e (AffineDilatation.divElem _ (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))) = MvPolynomial.X (Sum.inr j)) ∧
      (∀ j : τ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inr j))) =
          MvPolynomial.C π * MvPolynomial.X (Sum.inr j)) := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_nonempty_algEquiv_mvPolynomial_sum.solution
end
section
namespace FermatProofs.S_AffineDilatation_nonempty_algEquiv_tensorProduct_of_flat_of_map_eq

set_option autoImplicit false

open TensorProduct

universe u

theorem solution
    {P : Type u} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I)
    {C : Type u} [CommRing C] [Algebra P C] [Module.Flat P C]
    (J : Ideal C) (b : C) (hJ : I.map (algebraMap P C) = J) (hb : algebraMap P C a = b) :
    ∃ e : C ⊗[P] AffineDilatation.Ring I a ≃ₐ[C] AffineDilatation.Ring J b,
      ∀ (g : P) (hg : g ∈ I),
        e (1 ⊗ₜ AffineDilatation.divElem I a g hg) =
          AffineDilatation.divElem J b (algebraMap P C g) (hJ ▸ Ideal.mem_map_of_mem (algebraMap P C) hg) := by
  subst hJ
  subst hb
  classical
  let P' := AffineDilatation.Ring I a
  let φ := algebraMap P C
  let I' : Ideal C := I.map φ
  let a' : C := φ a
  let C' := AffineDilatation.Ring I' a'
  let T := C ⊗[P] P'
  have ha' : a' ∈ I' := Ideal.mem_map_of_mem _ ha
  obtain ⟨hregP', hIP'⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton I a ha
  obtain ⟨hregC', hIC'⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton I' a' ha'

  have hmulP' : Function.Injective (LinearMap.lsmul P P' a) := fun x y h => hregP' h
  have keyMul : ∀ t : T, LinearMap.lTensor C (LinearMap.lsmul P P' a) t = algebraMap P T a * t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c p =>
        rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def, smul_tmul]
    | add s t hs ht => rw [map_add, hs, ht, mul_add]
  have hinjT := Module.Flat.lTensor_preserves_injective_linearMap (M := C) (LinearMap.lsmul P P' a) hmulP'
  have hregMul : ∀ x y : T, algebraMap P T a * x = algebraMap P T a * y → x = y := by
    intro x y hxy
    apply hinjT
    show LinearMap.lTensor C (LinearMap.lsmul P P' a) x = LinearMap.lTensor C (LinearMap.lsmul P P' a) y
    rw [keyMul, keyMul]; exact hxy
  have ha'T : algebraMap C T a' = algebraMap P T a := (IsScalarTower.algebraMap_apply P C T a).symm
  have ha'C' : algebraMap C C' a' = algebraMap P C' a := (IsScalarTower.algebraMap_apply P C C' a).symm
  have hregT : @IsSMulRegular C T Algebra.toSMul a' := fun x y hxy => hregMul x y (by
    have h : @HSMul.hSMul C T T (@instHSMul C T Algebra.toSMul) a' x =
        @HSMul.hSMul C T T (@instHSMul C T Algebra.toSMul) a' y := hxy
    rwa [Algebra.smul_def, Algebra.smul_def, ha'T] at h)
  have hregTa : @IsSMulRegular P T Algebra.toSMul a := fun x y hxy => hregMul x y (by
    have h : @HSMul.hSMul P T T (@instHSMul P T Algebra.toSMul) a x =
        @HSMul.hSMul P T T (@instHSMul P T Algebra.toSMul) a y := hxy
    rwa [Algebra.smul_def, Algebra.smul_def] at h)
  have hregC'a : IsSMulRegular C' a := fun x y hxy => hregC' (by
    have h : a • x = a • y := hxy
    show a' • x = a' • y
    rwa [Algebra.smul_def, Algebra.smul_def, ← ha'C', ← Algebra.smul_def, ← Algebra.smul_def] at h)

  have hmapT : I.map (algebraMap P T) = Ideal.span {algebraMap P T a} := by
    have : algebraMap P T = (Algebra.TensorProduct.includeRight : P' →ₐ[P] T).toRingHom.comp (algebraMap P P') := by
      ext p
      show algebraMap P T p = Algebra.TensorProduct.includeRight (algebraMap P P' p)
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        tmul_smul, Algebra.TensorProduct.one_def]
    rw [this, ← Ideal.map_map, hIP', Ideal.map_span, Set.image_singleton]
    rfl
  have hIT : I'.map (algebraMap C T) ≤ Ideal.span {algebraMap C T a'} := by
    have h1 : I'.map (algebraMap C T) = I.map (algebraMap P T) := by
      show (I.map φ).map (algebraMap C T) = _
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [h1, hmapT, ha'T]
  have hIC'P : I.map (algebraMap P C') ≤ Ideal.span {algebraMap P C' a} := by
    have : I.map (algebraMap P C') = I'.map (algebraMap C C') := by
      show _ = (I.map φ).map (algebraMap C C')
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [this, IsScalarTower.algebraMap_apply P C C' a]
    exact hIC'.le

  obtain ⟨⟨α⟩, hαuniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I' a' (C := T) hregT hIT
  obtain ⟨⟨γ⟩, hγuniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a (C := C') hregC'a hIC'P
  let β : T →ₐ[C] C' := Algebra.TensorProduct.lift (Algebra.ofId C C') γ (fun x y => Commute.all _ _)

  obtain ⟨-, hC'uniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I' a' (C := C') hregC' hIC'.le
  have hβα : β.comp α = AlgHom.id C C' := hC'uniq.elim _ _

  obtain ⟨-, hTuniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a (C := T) hregTa hmapT.le
  have hαγ : (α.restrictScalars P).comp γ = Algebra.TensorProduct.includeRight := hTuniq.elim _ _
  have hαγ' : ∀ p : P', α (γ p) = (1 : C) ⊗ₜ[P] p := fun p => by
    have := congrArg (fun f : P' →ₐ[P] T => f p) hαγ
    exact this
  have hαβ : α.comp β = AlgHom.id C T := by
    apply Algebra.TensorProduct.ext'
    intro c p
    rw [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, map_mul, hαγ', Algebra.ofId_apply,
      AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
  let e : T ≃ₐ[C] C' := AlgEquiv.ofAlgHom β α hβα hαβ
  refine ⟨e, fun g hg => ?_⟩

  have he : ∀ t : T, e t = β t := fun t => rfl
  rw [he, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  apply hregC'
  show a' • γ (AffineDilatation.divElem I a g hg) = a' • AffineDilatation.divElem I' a' (φ g) _
  rw [Algebra.smul_def, Algebra.smul_def, AffineDilatation.algebraMap_mul_divElem, ha'C', ← γ.commutes, ← map_mul,
    AffineDilatation.algebraMap_mul_divElem, γ.commutes]
  exact IsScalarTower.algebraMap_apply P C C' g
end S_AffineDilatation_nonempty_algEquiv_tensorProduct_of_flat_of_map_eq
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

universe u

theorem AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq
    {P : Type u} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I)
    {C : Type u} [CommRing C] [Algebra P C] [Module.Flat P C]
    (J : Ideal C) (b : C) (hJ : I.map (algebraMap P C) = J) (hb : algebraMap P C a = b) :
    ∃ e : C ⊗[P] AffineDilatation.Ring I a ≃ₐ[C] AffineDilatation.Ring J b,
      ∀ (g : P) (hg : g ∈ I),
        e (1 ⊗ₜ AffineDilatation.divElem I a g hg) =
          AffineDilatation.divElem J b (algebraMap P C g) (hJ ▸ Ideal.mem_map_of_mem (algebraMap P C) hg) := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_nonempty_algEquiv_tensorProduct_of_flat_of_map_eq.solution
end
section
namespace FermatProofs.S_AffineDilatation_exists_basis_kaehlerDifferential_of_smooth_of_basis

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

namespace DilatationKaehlerBasis

open TensorProduct

theorem exists_algebra_formallyEtale
    {P P' C C' : Type u} [CommRing P] [CommRing P'] [CommRing C] [CommRing C']
    [Algebra P P'] [Algebra P C] [Algebra C C'] [Algebra P C'] [IsScalarTower P C C'] [Algebra.FormallyEtale P C]
    (e : C ⊗[P] P' ≃ₐ[C] C') :
    ∃ _ : Algebra P' C', IsScalarTower P P' C' ∧ Algebra.FormallyEtale P' C' ∧
      ∀ p' : P', algebraMap P' C' p' = e ((1 : C) ⊗ₜ p') := by
  let θ : P' ⊗[P] C ≃ₐ[P] C' := (Algebra.TensorProduct.comm P P' C).trans (e.restrictScalars P)
  have hθ : ∀ (p' : P') (c : C), θ (p' ⊗ₜ c) = e (c ⊗ₜ p') := fun p' c => by
    show (e.restrictScalars P) ((Algebra.TensorProduct.comm P P' C) (p' ⊗ₜ c)) = e (c ⊗ₜ p')
    rw [Algebra.TensorProduct.comm_tmul, AlgEquiv.restrictScalars_apply]
  letI alg : Algebra P' C' := (θ.toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom : P' →+* P' ⊗[P] C)).toAlgebra
  have hψ : ∀ p' : P', algebraMap P' C' p' = θ (p' ⊗ₜ (1 : C)) := fun _ => rfl
  have hPP'C' : ∀ p : P, algebraMap P' C' (algebraMap P P' p) = algebraMap P C' p := by
    intro p
    rw [hψ, hθ, Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def,
      ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply P C (C ⊗[P] P') p, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  haveI hT : IsScalarTower P P' C' := IsScalarTower.of_algebraMap_eq fun p => (hPP'C' p).symm
  let θ' : P' ⊗[P] C ≃ₐ[P'] C' := AlgEquiv.ofRingEquiv (f := θ.toRingEquiv) fun p' => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hψ]; rfl
  haveI : Algebra.FormallyEtale P' C' := Algebra.FormallyEtale.of_equiv θ'
  exact ⟨alg, hT, inferInstance, fun p' => by rw [hψ, hθ]⟩

theorem smul_D_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (r : R) (t : A) :
    algebraMap R A r • D R A t = D R A (algebraMap R A r * t) := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]

end DilatationKaehlerBasis

universe v

namespace DilatationKaehlerBasis

theorem exists_basis_of_formallyEtale
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    {ι : Type v} (s : ι → S) (bS : Module.Basis ι S Ω[S⁄R]) (hbS : ∀ k, bS k = D R S (s k)) :
    ∃ bT : Module.Basis ι T Ω[T⁄R], ∀ k, bT k = D R T (algebraMap S T (s k)) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  refine ⟨(Algebra.TensorProduct.basis T bS).map e, fun k => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hbS,
    ← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R S T (s k),
    LinearEquiv.apply_symm_apply]

theorem exists_basis_of_algEquiv
    {R A Q : Type u} [CommRing R] [CommRing A] [CommRing Q] [Algebra R A] [Algebra R Q]
    (e : A ≃ₐ[R] Q) {ι : Type v} (q : ι → Q) (b : Module.Basis ι Q Ω[Q⁄R]) (hb : ∀ k, b k = D R Q (q k)) :
    ∃ b' : Module.Basis ι A Ω[A⁄R], ∀ k, b' k = D R A (e.symm (q k)) := by
  letI : Algebra Q A := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower R Q A := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R A r = e.symm (algebraMap R Q r)
    rw [AlgEquiv.commutes]
  let e' : Q ≃ₐ[Q] A := AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) fun c => rfl
  haveI : Algebra.FormallyEtale Q Q := Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  haveI : Algebra.FormallyEtale Q A := Algebra.FormallyEtale.of_equiv e'
  exact exists_basis_of_formallyEtale (S := Q) (T := A) q b hb

end DilatationKaehlerBasis

namespace DilatationKaehlerBasis

open TensorProduct

theorem exists_basis_assemble
    {R P P' C C' Q : Type u} [CommRing R] [CommRing P] [CommRing P'] [CommRing C] [CommRing C'] [CommRing Q]
    [Algebra R P] [Algebra R C] [Algebra P C] [IsScalarTower R P C]
    [Algebra P P'] [Algebra R P'] [IsScalarTower R P P']
    [Algebra C C'] [Algebra P C'] [Algebra R C'] [IsScalarTower P C C'] [IsScalarTower R C C']
    [Algebra R Q] [Algebra.FormallyEtale P C]
    (e₂ : C ⊗[P] P' ≃ₐ[C] C') (e₃ : P' ≃ₐ[R] Q)
    {ι : Type v} (q : ι → Q) (bQ : Module.Basis ι Q Ω[Q⁄R]) (hbQ : ∀ k, bQ k = D R Q (q k)) :
    ∃ bC' : Module.Basis ι C' Ω[C'⁄R], ∀ k, bC' k = D R C' (e₂ ((1 : C) ⊗ₜ e₃.symm (q k))) := by
  obtain ⟨algP'C', hT1, hEt, hψ⟩ := exists_algebra_formallyEtale e₂
  letI := algP'C'
  haveI := hT1
  haveI := hEt
  have h1P : ∀ p : P, ((1 : C) ⊗ₜ[P] algebraMap P P' p : C ⊗[P] P') = algebraMap P (C ⊗[P] P') p := by
    intro p
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      tmul_smul, smul_tmul']
  haveI : IsScalarTower R P' C' := IsScalarTower.of_algebraMap_eq fun s => by
    symm
    rw [hψ, IsScalarTower.algebraMap_apply R P P' s, h1P, IsScalarTower.algebraMap_apply P C (C ⊗[P] P'),
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R P C s, ← IsScalarTower.algebraMap_apply R C C' s]
  obtain ⟨bP', hbP'⟩ := exists_basis_of_algEquiv e₃ q bQ hbQ
  obtain ⟨bC', hbC'⟩ := exists_basis_of_formallyEtale (R := R) (S := P') (T := C') (fun k => e₃.symm (q k)) bP' hbP'
  exact ⟨bC', fun k => by rw [hbC', hψ]⟩

end DilatationKaehlerBasis

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j)) :
    ∃ b' : Module.Basis (Fin r ⊕ Fin n)
        (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
        Ω[AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π)⁄R],
      (∀ i, b' (Sum.inl i) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
          (algebraMap C _ (y i))) ∧
      (∀ j, (algebraMap R
          (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π)) π) •
          b' (Sum.inr j) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
          (algebraMap C _ (z j))) := by
  classical

  let π' : C := algebraMap R C π
  let J : Ideal C := Ideal.span (insert (algebraMap R C π) (Set.range z))
  let C' := AffineDilatation.Ring J (algebraMap R C π)
  let ι := Fin r ⊕ Fin n
  let P := MvPolynomial ι R
  let x : ι → C := Sum.elim y z
  have hbx : ∀ k, b k = D R C (x k) := by
    rintro (i | j)
    · exact hby i
    · exact hbz j

  letI algPC : Algebra P C := (MvPolynomial.aeval x : P →ₐ[R] C).toRingHom.toAlgebra
  have hφ : ∀ p : P, algebraMap P C p = MvPolynomial.aeval x p := fun _ => rfl
  haveI : IsScalarTower R P C := IsScalarTower.of_algebraMap_eq fun s => by
    rw [hφ, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have hx : ∀ k, algebraMap P C (MvPolynomial.X k) = x k := fun k => by rw [hφ, MvPolynomial.aeval_X]
  haveI : Algebra.Etale P C := Algebra.Etale.of_basis_eq_D x b hbx hx
  haveI : Module.Flat P C := inferInstance

  let IP : Ideal P := Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : Fin n => (MvPolynomial.X (Sum.inr j) : P)))
  have hCπ : (MvPolynomial.C π : P) ∈ IP := Ideal.subset_span (Set.mem_insert _ _)
  let P' := AffineDilatation.Ring IP (MvPolynomial.C π : P)
  have hπimg : algebraMap P C (MvPolynomial.C π) = algebraMap R C π := by rw [hφ, MvPolynomial.aeval_C]
  have hcompz : (algebraMap P C) ∘ (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : P)) = z := by
    funext j
    show algebraMap P C (MvPolynomial.X (Sum.inr j)) = z j
    rw [hx]; rfl
  have hIPJ : IP.map (algebraMap P C) = J := by
    show IP.map (algebraMap P C) = Ideal.span (insert (algebraMap R C π) (Set.range z))
    rw [Ideal.map_span, Set.image_insert_eq, hπimg, ← Set.range_comp, hcompz]
  obtain ⟨e₂, he₂⟩ := AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq IP (MvPolynomial.C π) hCπ
    (C := C) J (algebraMap R C π) hIPJ hπimg

  have hπreg : IsSMulRegular R π := by
    intro s t hst
    have hne : π ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_isField R
      rw [IsLocalRing.isField_iff_maximalIdeal_eq, hπ, h0, Ideal.span_singleton_eq_bot]
    exact mul_left_cancel₀ hne hst
  obtain ⟨e₃, he₃Y, he₃T, he₃Z⟩ := AffineDilatation.nonempty_algEquiv_mvPolynomial_sum π hπreg (Fin r) (Fin n)

  obtain ⟨bC', hbC'⟩ := DilatationKaehlerBasis.exists_basis_assemble (R := R) (P := P) (P' := P') (C := C) (C' := C') e₂ e₃
    (fun k : ι => (MvPolynomial.X k : MvPolynomial ι R)) (KaehlerDifferential.mvPolynomialBasis R ι)
    (fun k => KaehlerDifferential.mvPolynomialBasis_apply R ι k)
  have h1P : ∀ p : P, ((1 : C) ⊗ₜ[P] algebraMap P P' p : C ⊗[P] P') = algebraMap P (C ⊗[P] P') p := by
    intro p
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      tmul_smul, smul_tmul']
  refine ⟨bC', fun i => ?_, fun j => ?_⟩
  ·
    rw [hbC']
    have h1 : e₃.symm (MvPolynomial.X (Sum.inl i)) = algebraMap P P' (MvPolynomial.X (Sum.inl i)) := by
      rw [AlgEquiv.symm_apply_eq]; exact (he₃Y i).symm
    rw [h1, h1P, IsScalarTower.algebraMap_apply P C (C ⊗[P] P'), AlgEquiv.commutes, hx]
    rfl
  ·
    rw [hbC']
    have h1 : e₃.symm (MvPolynomial.X (Sum.inr j)) =
        AffineDilatation.divElem IP (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)) := by
      rw [AlgEquiv.symm_apply_eq]; exact (he₃T j).symm
    have h2 := he₂ (MvPolynomial.X (Sum.inr j)) (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
    rw [h1, h2, DilatationKaehlerBasis.smul_D_eq, IsScalarTower.algebraMap_apply R C C' π, AffineDilatation.algebraMap_mul_divElem, hx]
    rfl
end S_AffineDilatation_exists_basis_kaehlerDifferential_of_smooth_of_basis
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct KaehlerDifferential

universe u

theorem AffineDilatation.exists_basis_kaehlerDifferential_of_smooth_of_basis
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j)) :
    ∃ b' : Module.Basis (Fin r ⊕ Fin n)
        (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
        Ω[AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π)⁄R],
      (∀ i, b' (Sum.inl i) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
          (algebraMap C _ (y i))) ∧
      (∀ j, (algebraMap R
          (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π)) π) •
          b' (Sum.inr j) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z))) (algebraMap R C π))
          (algebraMap C _ (z j))) := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_exists_basis_kaehlerDifferential_of_smooth_of_basis.solution
end
section
namespace FermatProofs.S_AffineDilatation_exists_algHom_surjective_ker_iff_of_surjective

set_option autoImplicit false

universe u

namespace DilatationQuotient

open AffineDilatation

variable {R : Type u} [CommRing R] (π : R)
  {C : Type u} (A : Type u) [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]

local notation "a" => algebraMap R C π
local notation "a'" => algebraMap R A π
local notation "q" => algebraMap C A
local notation "LC" => Localization.Away (algebraMap R C π)
local notation "LA" => Localization.Away (algebraMap R A π)

theorem q_a : q a = a' := (IsScalarTower.algebraMap_apply R C A π).symm

noncomputable def Φ : LC →ₐ[C] LA :=
  IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := Algebra.ofId C LA) (fun y => by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp y.2
    change IsUnit (algebraMap C LA y)
    rw [← hn, map_pow, IsScalarTower.algebraMap_apply C A LA, q_a π A]
    exact IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit (S := LA) (algebraMap R A π)))

theorem Φ_algebraMap (c : C) : Φ π A (algebraMap C LC c) = algebraMap A LA (q c) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply C A LA]

theorem Φ_mk' (c : C) (n : ℕ) :
    Φ π A (IsLocalization.mk' LC c (⟨a ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers a)) =
      IsLocalization.mk' LA (q c) (⟨a' ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers a') := by
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have h : IsLocalization.mk' LC c (⟨a ^ n, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers a) * algebraMap C LC (a ^ n) =
      algebraMap C LC c := IsLocalization.mk'_spec LC c ⟨a ^ n, pow_mem (Submonoid.mem_powers _) n⟩
  have h2 := congrArg (Φ π A) h
  rw [map_mul, Φ_algebraMap, Φ_algebraMap, map_pow, q_a π A] at h2
  rw [← h2]

theorem Φ_mem_subalgebra (J : Ideal C) (x : LC) (hx : x ∈ subalgebra J a) :
    Φ π A x ∈ subalgebra (J.map q) a' := by
  have hle : (subalgebra J a).map (Φ π A) ≤ (subalgebra (J.map q) a').restrictScalars C := by
    rw [subalgebra_eq_adjoin, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    change Φ π A _ ∈ subalgebra (J.map q) a'
    have : Φ π A (IsLocalization.mk' LC g (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)) =
        IsLocalization.mk' LA (q g) (⟨a', Submonoid.mem_powers a'⟩ : Submonoid.powers a') := by
      have h := Φ_mk' π A g 1
      simp only [pow_one] at h
      exact h
    rw [this]
    exact gen_subset _ _ ⟨q g, Ideal.mem_map_of_mem _ hg, rfl⟩
  exact hle ⟨x, hx, rfl⟩

noncomputable def θ (J : Ideal C) :
    AffineDilatation.Ring J a →ₐ[C] AffineDilatation.Ring (J.map q) a' where
  toFun x := ⟨Φ π A x.1, Φ_mem_subalgebra π A J x.1 x.2⟩
  map_one' := Subtype.ext (by change Φ π A 1 = 1; exact map_one _)
  map_mul' x y := Subtype.ext (by change Φ π A (x.1 * y.1) = Φ π A x.1 * Φ π A y.1; exact map_mul _ _ _)
  map_zero' := Subtype.ext (by change Φ π A 0 = 0; exact map_zero _)
  map_add' x y := Subtype.ext (by change Φ π A (x.1 + y.1) = Φ π A x.1 + Φ π A y.1; exact map_add _ _ _)
  commutes' c := Subtype.ext (by
    change Φ π A (algebraMap C LC c) = algebraMap C LA c
    exact AlgHom.commutes _ _)

theorem coe_θ (J : Ideal C) (x : AffineDilatation.Ring J a) : ((θ π A J x : AffineDilatation.Ring (J.map q) a') : LA) = Φ π A x.1 := rfl

theorem θ_surjective (J : Ideal C) (hsurj : Function.Surjective q) : Function.Surjective (θ π A J) := by
  intro y

  suffices h : ∀ z : LA, z ∈ subalgebra (J.map q) a' → ∃ x : AffineDilatation.Ring J a, Φ π A x.1 = z by
    obtain ⟨x, hx⟩ := h y.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  intro z hz
  rw [subalgebra_eq_adjoin] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨h, hh, rfl⟩ := hz
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hsurj).mp hh
    refine ⟨divElem J a g hg, ?_⟩
    have h := Φ_mk' π A g 1
    simp only [pow_one] at h
    exact h
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := hsurj r
    exact ⟨algebraMap C _ c, Φ_algebraMap π A c⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx; obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [← hx', ← hy']; exact map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx; obtain ⟨y', hy'⟩ := hy
    exact ⟨x' * y', by rw [← hx', ← hy']; exact map_mul _ _ _⟩

theorem θ_eq_zero_iff (J : Ideal C) (x : AffineDilatation.Ring J a) :
    θ π A J x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
      (RingHom.ker q).map (algebraMap C (AffineDilatation.Ring J a)) := by
  constructor
  · intro h0
    have h0' : Φ π A x.1 = 0 := by
      have := congrArg Subtype.val h0
      exact this

    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x.1
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    have hs : s = ⟨a ^ m, pow_mem (Submonoid.mem_powers _) m⟩ := Subtype.ext hm.symm
    subst hs
    simp only at hcs
    rw [← hcs, Φ_mk', IsLocalization.mk'_eq_zero_iff] at h0'
    obtain ⟨⟨t, ht⟩, hct⟩ := h0'
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp ht

    have hker : a ^ k * c ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_mul, map_pow, q_a π A, hk]
      exact hct
    refine ⟨m + k, ?_⟩
    have heq : (algebraMap R (AffineDilatation.Ring J a) π) ^ (m + k) * x =
        algebraMap C (AffineDilatation.Ring J a) (a ^ k * c) := by
      apply Subtype.ext
      change (algebraMap R LC π) ^ (m + k) * x.1 = algebraMap C LC (a ^ k * c)
      have hspec : algebraMap C LC (a ^ m) *
          IsLocalization.mk' LC c (⟨a ^ m, pow_mem (Submonoid.mem_powers _) m⟩ : Submonoid.powers a) =
          algebraMap C LC c :=
        IsLocalization.mk'_spec' LC c ⟨a ^ m, pow_mem (Submonoid.mem_powers _) m⟩
      rw [IsScalarTower.algebraMap_apply R C LC, ← map_pow, add_comm, pow_add, map_mul, mul_assoc, ← hcs, hspec,
        ← map_mul]
    rw [heq]
    exact Ideal.mem_map_of_mem _ hker
  · rintro ⟨ν, hν⟩

    have hkill : ∀ y ∈ (RingHom.ker q).map (algebraMap C (AffineDilatation.Ring J a)), θ π A J y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        rw [AlgHom.commutes]
        apply Subtype.ext
        change algebraMap C LA i = 0
        rw [IsScalarTower.algebraMap_apply C A LA, RingHom.mem_ker.mp hi, map_zero]
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]
    have h := hkill _ hν
    rw [map_mul, map_pow] at h

    have hunit : IsUnit ((θ π A J) (algebraMap R (AffineDilatation.Ring J a) π) : AffineDilatation.Ring (J.map q) a').1 := by
      rw [coe_θ]
      change IsUnit (Φ π A (algebraMap R LC π))
      rw [IsScalarTower.algebraMap_apply R C LC, Φ_algebraMap, q_a π A]
      exact IsLocalization.Away.algebraMap_isUnit (S := LA) (algebraMap R A π)
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change (((θ π A J) (algebraMap R _ π)).1) ^ ν * (θ π A J x).1 = 0 at h'
    exact (hunit.pow ν).mul_right_eq_zero.mp h'

theorem main (hsurj : Function.Surjective q) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J a →ₐ[C] AffineDilatation.Ring (J.map q) a',
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J a,
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker q).map (algebraMap C (AffineDilatation.Ring J a)) :=
  ⟨θ π A J, θ_surjective π A J hsurj, θ_eq_zero_iff π A J⟩

end DilatationQuotient

theorem solution
    {R : Type u} [CommRing R] (π : R)
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A)) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J (algebraMap R C π) →ₐ[C]
        AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π),
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J (algebraMap R C π),
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C π))) :=
  DilatationQuotient.main π A hsurj J
end S_AffineDilatation_exists_algHom_surjective_ker_iff_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AffineDilatation.exists_algHom_surjective_ker_iff_of_surjective
    {R : Type u} [CommRing R] (π : R)
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A)) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J (algebraMap R C π) →ₐ[C]
        AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π),
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J (algebraMap R C π),
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C π))) := by p2m_exact_reverting @_root_.FermatProofs.S_AffineDilatation_exists_algHom_surjective_ker_iff_of_surjective.solution
end
section
namespace FermatProofs.SmoothnessDefectDilatation

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

open KaehlerDifferential IsLocalRing

noncomputable section

namespace NeronJacobiSkeleton

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (CommRingCat.of R') ⟶ X)

abbrev globalAlgebra : Algebra R Γ(X, ⊤) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

abbrev globalPointAlgebra : Algebra Γ(X, ⊤) R' :=
  ((Scheme.stalkClosedPointTo a).hom.comp
    (X.presheaf.germ ⊤ (a (IsLocalRing.closedPoint R')) trivial).hom).toAlgebra

theorem smoothnessDefect_eq_length_torsion_global [IsAffine X] :
    smoothnessDefect f a =
      (letI : Algebra R Γ(X, ⊤) := globalAlgebra f
       letI : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
       Module.length R' (Submodule.torsion R' (R' ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]))) := by
  rw [smoothnessDefect_def]

  set x : X := a (IsLocalRing.closedPoint R') with hx
  letI iRA : Algebra R Γ(X, ⊤) := globalAlgebra f
  letI iAR' : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
  letI iRO : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  letI iOR' : Algebra (X.presheaf.stalk x) R' := pointAlgebra a
  letI iAO : Algebra Γ(X, ⊤) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
  haveI : IsScalarTower R Γ(X, ⊤) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower Γ(X, ⊤) (X.presheaf.stalk x) R' :=
    IsScalarTower.of_algebraMap_eq' rfl

  haveI : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((isAffineOpen_top X).primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  haveI : Algebra.FormallyEtale Γ(X, ⊤) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization
      (((isAffineOpen_top X).primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal.primeCompl)

  let e₁ : (X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R] ≃ₗ[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(X, ⊤) (X.presheaf.stalk x)
  let e₂ : R' ⊗[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄R] ≃ₗ[R']
      R' ⊗[X.presheaf.stalk x] ((X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]) :=
    (e₁.symm.baseChange (X.presheaf.stalk x) R' _ _)
  let e₃ : R' ⊗[X.presheaf.stalk x] ((X.presheaf.stalk x) ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R]) ≃ₗ[R']
      R' ⊗[Γ(X, ⊤)] Ω[Γ(X, ⊤)⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X, ⊤) (X.presheaf.stalk x) R' R' Ω[Γ(X, ⊤)⁄R]
  exact length_torsion_eq_of_equiv' (e₂.trans e₃)
where

  length_torsion_eq_of_equiv' {S : Type u} [CommRing S] {M M' : Type u}
      [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
      Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
    have : (Submodule.torsion S M).map (e : M →ₗ[S] M') = Submodule.torsion S M' := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
      constructor
      · rintro ⟨x, ⟨a, ha⟩, rfl⟩
        refine ⟨a, ?_⟩
        change (a : S) • (e : M →ₗ[S] M') x = 0
        change (a : S) • x = 0 at ha
        rw [← map_smul, ha, map_zero]
      · rintro ⟨a, ha⟩
        refine ⟨e.symm y, ⟨a, ?_⟩, by simp⟩
        change (a : S) • e.symm y = 0
        change (a : S) • y = 0 at ha
        rw [← map_smul, ha, map_zero]
    rw [← this]
    exact (e.submoduleMap (Submodule.torsion S M)).length_eq

theorem algebraMap_globalPointAlgebra_globalAlgebra [Algebra R R']
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R'))) (r : R) :
    (letI : Algebra R Γ(X, ⊤) := globalAlgebra f
     letI : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
     algebraMap Γ(X, ⊤) R' (algebraMap R Γ(X, ⊤) r)) = algebraMap R R' r := by
  letI iRA : Algebra R Γ(X, ⊤) := globalAlgebra f
  letI iAR' : Algebra Γ(X, ⊤) R' := globalPointAlgebra a
  change (Scheme.stalkClosedPointTo a).hom ((X.presheaf.germ ⊤ (a (IsLocalRing.closedPoint R')) trivial).hom
    (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = algebraMap R R' r

  have h1 := Scheme.Hom.germ_stalkMap_apply f ⊤ (a (IsLocalRing.closedPoint R')) trivial
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)

  change (Scheme.stalkClosedPointTo a).hom ((X.presheaf.germ (f ⁻¹ᵁ ⊤) (a (IsLocalRing.closedPoint R')) trivial).hom
    ((f.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = algebraMap R R' r
  rw [← h1]

  rw [← CommRingCat.comp_apply, ← Scheme.stalkClosedPointTo_comp]
  have key : ∀ (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)),
      g = Spec.map (CommRingCat.ofHom (algebraMap R R')) → ∀ s,
      (Scheme.stalkClosedPointTo g).hom
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R')) trivial).hom s) =
        algebraMap R R' ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s) := by
    rintro g rfl s
    have h3 := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom (algebraMap R R'))
    have := congrArg (fun φ : (Spec (CommRingCat.of R)).presheaf.obj (Opposite.op ⊤) ⟶ CommRingCat.of R' =>
      φ.hom s) h3
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
    exact this
  refine (key (a ≫ f) ha _).trans ?_
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

theorem smoothnessDefect_Spec_eq {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (φ : A →+* R') :
    smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom φ)) =
      (letI : Algebra A R' := φ.toAlgebra
       Module.length R' (Submodule.torsion R' (R' ⊗[A] Ω[A⁄R]))) := by
  rw [smoothnessDefect_eq_length_torsion_global]
  set Γ' : Type u := Γ(Spec (CommRingCat.of A), ⊤) with hΓ
  letI iRΓ : Algebra R Γ(Spec (CommRingCat.of A), ⊤) :=
    globalAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  letI iΓR' : Algebra Γ(Spec (CommRingCat.of A), ⊤) R' := globalPointAlgebra (Spec.map (CommRingCat.ofHom φ))
  letI iAR' : Algebra A R' := φ.toAlgebra
  letI iΓA : Algebra Γ(Spec (CommRingCat.of A), ⊤) A := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  haveI : IsScalarTower R Γ(Spec (CommRingCat.of A), ⊤) A := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext; intro r
    change algebraMap R A r = (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply (Scheme.ΓSpecIso (CommRingCat.of R)).inv, Iso.inv_hom_id]
    rfl)
  haveI : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) A R' := IsScalarTower.of_algebraMap_eq' (by
    change ((Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ))).hom.comp
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ _ trivial).hom) =
      φ.comp (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    rw [← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec]
    rfl)
  haveI : IsLocalization.Away (1 : Γ(Spec (CommRingCat.of A), ⊤)) A :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
  haveI : Algebra.FormallyEtale Γ(Spec (CommRingCat.of A), ⊤) A :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : Γ(Spec (CommRingCat.of A), ⊤)))
  let e₁ : A ⊗[Γ(Spec (CommRingCat.of A), ⊤)] Ω[Γ(Spec (CommRingCat.of A), ⊤)⁄R] ≃ₗ[A] Ω[A⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(Spec (CommRingCat.of A), ⊤) A
  let e₂ := (e₁.symm.baseChange A R' _ _)
  let e₃ := TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(Spec (CommRingCat.of A), ⊤) A R' R'
    Ω[Γ(Spec (CommRingCat.of A), ⊤)⁄R]
  exact (smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' (e₂.trans e₃)).symm

theorem length_torsion_baseChange_kaehler_eq_of_formallyEtale
    (R : Type u) [CommRing R] (A S R' : Type u) [CommRing A] [CommRing S] [CommRing R']
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [Algebra A R'] [Algebra S R'] [IsScalarTower A S R'] [Algebra.FormallyEtale A S] :
    Module.length R' (Submodule.torsion R' (R' ⊗[S] Ω[S⁄R])) =
      Module.length R' (Submodule.torsion R' (R' ⊗[A] Ω[A⁄R])) := by
  let e₁ : S ⊗[A] Ω[A⁄R] ≃ₗ[S] Ω[S⁄R] := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S
  let e₂ := (e₁.symm.baseChange S R' _ _)
  let e₃ := TensorProduct.AlgebraTensorModule.cancelBaseChange A S R' R' Ω[A⁄R]
  exact smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' (e₂.trans e₃)

theorem length_torsion_quotient_mono_of_forall_exists_smul_mem
    {S : Type u} [CommRing S] [IsDomain S] {M : Type u} [AddCommGroup M] [Module S M]
    (N₁ N₂ : Submodule S M) (hle : N₁ ≤ N₂) (htor : ∀ x ∈ N₂, ∃ s : S, s ≠ 0 ∧ s • x ∈ N₁) :
    Module.length S (Submodule.torsion S (M ⧸ N₂)) ≤ Module.length S (Submodule.torsion S (M ⧸ N₁)) := by

  let q : (M ⧸ N₁) →ₗ[S] (M ⧸ N₂) := Submodule.factor hle
  have hq : ∀ y : M ⧸ N₂, y ∈ Submodule.torsion S (M ⧸ N₂) →
      ∃ x ∈ Submodule.torsion S (M ⧸ N₁), q x = y := by
    intro y hy
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N₂ y
    obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff _).mp hy
    change (a : S) • (Submodule.Quotient.mk m : M ⧸ N₂) = 0 at hay
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hay
    obtain ⟨s, hs, hsm⟩ := htor _ hay
    refine ⟨Submodule.Quotient.mk m, ?_, rfl⟩
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨s * a, mul_ne_zero hs (nonZeroDivisors.ne_zero ha) |>
      mem_nonZeroDivisors_of_ne_zero⟩, ?_⟩
    change (s * (a : S)) • (Submodule.Quotient.mk m : M ⧸ N₁) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul]
    exact hsm
  let q' : Submodule.torsion S (M ⧸ N₁) →ₗ[S] Submodule.torsion S (M ⧸ N₂) :=
    (q.restrict fun x hx => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
      exact (Submodule.mem_torsion_iff _).mpr ⟨a, by
        change (a : S) • q x = 0; rw [← map_smul]; change q ((a : S) • x) = 0
        rw [show (a : S) • (x : M ⧸ N₁) = 0 from ha, map_zero]⟩)
  have hq' : Function.Surjective q' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := hq y hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact Module.length_le_of_surjective q' hq'

theorem one_tmul_smul_eq {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] {M : Type u} [AddCommGroup M]
    [Module S M] (c : S) (m : M) :
    ((1 : T) ⊗ₜ[S] (c • m) : T ⊗[S] M) = algebraMap S T c • ((1 : T) ⊗ₜ[S] m) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

end NeronJacobiSkeleton

end

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 16000000 in
open NeronJacobiSkeleton in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (J : Ideal A) (hπJ : algebraMap R A π ∈ J)
    [Algebra (IsLocalRing.ResidueField R) (A ⧸ J)] [IsScalarTower R (IsLocalRing.ResidueField R) (A ⧸ J)]
    (hN : ∀ g : A,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : A →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (hR' : IsIndexOneExtension R R')
    (φ : A →ₐ[R] R') (hgen : PrimeSpectrum.comap φ.toRingHom (⊥ : PrimeSpectrum R') ∈ Algebra.smoothLocus R A)
    (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) = (IsLocalRing.maximalIdeal R').comap φ)
    (hsmooth : Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮)
    (hfree : (⟨𝔮, ‹_›⟩ : PrimeSpectrum (A ⧸ J)) ∈
      Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] Ω[A⁄R]))
    (φ' : AffineDilatation.Ring J (algebraMap R A π) →ₐ[R] R')
    (hφ' : ∀ a : A, φ' (algebraMap A (AffineDilatation.Ring J (algebraMap R A π)) a) = φ a) :
    smoothnessDefect
        (Spec.map (CommRingCat.ofHom (algebraMap R (AffineDilatation.Ring J (algebraMap R A π)))))
        (Spec.map (CommRingCat.ofHom φ'.toRingHom)) + 1 ≤
      max 1 (smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom φ.toRingHom)))  := by
  classical

  let 𝔭 : Ideal A := (IsLocalRing.maximalIdeal R').comap φ.toRingHom
  haveI : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮' : 𝔮.comap (Ideal.Quotient.mk J) = 𝔭 := h𝔮

  obtain ⟨g, hg, r, n, C, iC, iRC, iCAg, iT, hCsm, hθ, y, z, b, hby, hbz, hJC, hlin⟩ :=
    Algebra.exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span
      π hπ J hπJ 𝔭 𝔮 h𝔮' hsmooth hfree
  letI := iC; letI := iRC; letI := iCAg; haveI := iT
  set Ag : Type u := Localization.Away g with hAg

  have hgunit : IsUnit (φ g) := IsLocalRing.notMem_maximalIdeal.mp hg
  let φg : Ag →+* R' := IsLocalization.Away.lift g (g := φ.toRingHom) hgunit
  have hφg : ∀ a : A, φg (algebraMap A Ag a) = φ a := fun a => IsLocalization.Away.lift_eq g hgunit a

  set JC : Ideal C := Ideal.span (insert (algebraMap R C π) (Set.range z)) with hJCdef
  have hπJC : algebraMap R C π ∈ JC := Ideal.subset_span (Set.mem_insert _ _)

  have hNC : ∀ g₀ : C,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : C →ₐ[R] R'', RingHom.ker (algebraMap C Ag) ≤ RingHom.ker c.toRingHom →
          JC ≤ (IsLocalRing.maximalIdeal R'').comap c → g₀ ∈ (IsLocalRing.maximalIdeal R'').comap c) →
      g₀ ∈ JC := by
    intro g₀ hg₀
    rw [← hJC, Ideal.mem_comap]
    obtain ⟨⟨a₀, ⟨_, ⟨m, rfl⟩⟩⟩, ha₀⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) (algebraMap C Ag g₀)
    have hclaim : a₀ * g ∈ J := by
      apply hN
      intro R'' _ _ _ _ _ hR'' c hJc
      by_cases hcg : c g ∈ IsLocalRing.maximalIdeal R''
      · exact Ideal.mem_comap.mpr (by rw [map_mul]; exact Ideal.mul_mem_left _ _ hcg)
      · have hu : IsUnit (c.toRingHom g) := IsLocalRing.notMem_maximalIdeal.mp hcg
        let cg : Ag →+* R'' := IsLocalization.Away.lift g (g := c.toRingHom) hu
        have hcg_eq : ∀ a, cg (algebraMap A Ag a) = c a := IsLocalization.Away.lift_eq g hu
        let ct : C →ₐ[R] R'' := AlgHom.mk (cg.comp (algebraMap C Ag)) (fun r' => by
          change cg (algebraMap C Ag (algebraMap R C r')) = algebraMap R R'' r'
          rw [← IsScalarTower.algebraMap_apply R C Ag, IsScalarTower.algebraMap_apply R A Ag, hcg_eq,
            AlgHom.commutes])
        have hker : RingHom.ker (algebraMap C Ag) ≤ RingHom.ker ct.toRingHom := by
          intro f hf
          simp only [RingHom.mem_ker] at hf ⊢
          change cg (algebraMap C Ag f) = 0
          rw [hf, map_zero]
        have hJle : JC ≤ (IsLocalRing.maximalIdeal R'').comap ct := by
          rw [← hJC]
          intro j hj
          rw [Ideal.mem_comap] at hj ⊢
          change cg (algebraMap C Ag j) ∈ IsLocalRing.maximalIdeal R''
          have : J.map (algebraMap A Ag) ≤ (IsLocalRing.maximalIdeal R'').comap cg := by
            rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
            intro a ha
            rw [Ideal.mem_comap, RingHom.comp_apply, hcg_eq]
            exact hJc ha
          exact this hj
        have h1 := hg₀ R'' hR'' ct hker hJle
        rw [Ideal.mem_comap] at h1
        change cg (algebraMap C Ag g₀) ∈ IsLocalRing.maximalIdeal R'' at h1
        rw [← ha₀] at h1
        have h2 : cg (IsLocalization.mk' Ag a₀ (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)) *
            cg (algebraMap A Ag (g ^ m)) = c a₀ := by
          rw [← map_mul, IsLocalization.mk'_spec, hcg_eq]
        rw [Ideal.mem_comap, map_mul, ← h2, mul_assoc]
        exact Ideal.mul_mem_right _ _ h1

    have h3 : algebraMap C Ag g₀ =
        algebraMap A Ag (a₀ * g) * IsLocalization.mk' Ag 1 (⟨g ^ (m + 1), m + 1, rfl⟩ : Submonoid.powers g) := by
      rw [← ha₀, ← IsLocalization.mk'_one (M := Submonoid.powers g) Ag, ← IsLocalization.mk'_mul]
      rw [IsLocalization.mk'_eq_iff_eq]
      simp only [one_mul, mul_one]
      congr 1
      ring
    rw [h3]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hclaim)
  have hIJ : RingHom.ker (algebraMap C Ag) ≤ JC := by
    rw [← hJC]; exact fun f hf => by
      simp only [Ideal.mem_comap, RingHom.mem_ker] at hf ⊢; rw [hf]; exact Ideal.zero_mem _
  have hIJ2 : RingHom.ker (algebraMap C Ag) ≤ JC ^ 2 :=
    NeronModelInfra.le_sq_of_linearIndependent_tmul_D_of_forall_indexOne π hπ hθ z hIJ hlin hNC

  obtain ⟨b', hb'y, hb'z⟩ :=
    AffineDilatation.exists_basis_kaehlerDifferential_of_smooth_of_basis π hπ y z b hby hbz

  obtain ⟨θ', hθ's, hθ'k⟩ :=
    AffineDilatation.exists_algHom_surjective_ker_iff_of_surjective (R := R) π (C := C) (A := Ag) hθ JC

  have hImap : JC.map (algebraMap C Ag) = J.map (algebraMap A Ag) := by
    rw [← hJC, Ideal.map_comap_of_surjective _ hθ]
  have hπeq : algebraMap R Ag π = algebraMap A Ag (algebraMap R A π) := IsScalarTower.algebraMap_apply R A Ag π
  have h5 : ∃ θ' : AffineDilatation.Ring JC (algebraMap R C π) →ₐ[C]
      AffineDilatation.Ring (J.map (algebraMap A Ag)) (algebraMap A Ag (algebraMap R A π)),
      Function.Surjective θ' ∧ ∀ x, θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
        (RingHom.ker (algebraMap C Ag)).map (algebraMap C (AffineDilatation.Ring JC (algebraMap R C π))) := by
    have h := AffineDilatation.exists_algHom_surjective_ker_iff_of_surjective (R := R) π (C := C) (A := Ag) hθ JC
    rw [hImap, hπeq] at h
    exact h
  clear θ' hθ's hθ'k
  obtain ⟨θ', hθ's, hθ'k⟩ := h5
  obtain ⟨lam, hlam⟩ := AffineDilatation.exists_algHom_isLocalization_map J (algebraMap R A π) hπJ
    (Submonoid.powers g) Ag

  let A' : Type u := AffineDilatation.Ring J (algebraMap R A π)
  let B : Type u := AffineDilatation.Ring (J.map (algebraMap A Ag)) (algebraMap A Ag (algebraMap R A π))
  let C' : Type u := AffineDilatation.Ring JC (algebraMap R C π)

  letI iA'B : Algebra A' B := lam.toRingHom.toAlgebra
  haveI hlam' : IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers g)) B := hlam
  haveI : Algebra.FormallyEtale A' B := Algebra.FormallyEtale.of_isLocalization
    (Algebra.algebraMapSubmonoid A' (Submonoid.powers g))
  have hunits : ∀ s : Algebra.algebraMapSubmonoid A' (Submonoid.powers g), IsUnit (φ'.toRingHom s) := by
    rintro ⟨_, ⟨s, ⟨k, rfl⟩, rfl⟩⟩
    change IsUnit (φ' (algebraMap A A' (g ^ k)))
    rw [hφ', map_pow]; exact hgunit.pow k
  let φB : B →+* R' := IsLocalization.lift (M := Algebra.algebraMapSubmonoid A' (Submonoid.powers g)) hunits
  have hφB : ∀ a' : A', φB (algebraMap A' B a') = φ' a' :=
    fun a' => IsLocalization.lift_eq (M := Algebra.algebraMapSubmonoid A' (Submonoid.powers g)) hunits a'

  letI iAgR' : Algebra Ag R' := φg.toAlgebra
  letI iAR' : Algebra A R' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower A Ag R' := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => (hφg a).symm)
  letI iCR' : Algebra C R' := (φg.comp (algebraMap C Ag)).toAlgebra
  haveI : IsScalarTower C Ag R' := IsScalarTower.of_algebraMap_eq' rfl
  have hδφ : smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) =
      Module.length R' (Submodule.torsion R' (R' ⊗[Ag] Ω[Ag⁄R])) := by
    rw [smoothnessDefect_Spec_eq]
    haveI : Algebra.FormallyEtale A Ag := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    exact (length_torsion_baseChange_kaehler_eq_of_formallyEtale R A Ag R').symm

  letI iC'B : Algebra C' B := θ'.toRingHom.toAlgebra
  haveI : IsScalarTower C C' B := IsScalarTower.of_algebraMap_eq' (θ'.comp_algebraMap).symm
  haveI : IsScalarTower R C' B := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R C C', ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq C C' B,
      IsScalarTower.algebraMap_eq R C B])
  haveI : IsScalarTower R A' B := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A A', ← RingHom.comp_assoc]
    have hl : (algebraMap A' B).comp (algebraMap A A') = algebraMap A B := lam.comp_algebraMap
    rw [hl, ← IsScalarTower.algebraMap_eq R A B])

  have hφBAg : φB.comp (algebraMap Ag B) = φg := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    simp only [RingHom.comp_apply]
    rw [hφg, ← IsScalarTower.algebraMap_apply A Ag B, IsScalarTower.algebraMap_apply A A' B, hφB, hφ']
  letI iBR' : Algebra B R' := φB.toAlgebra
  letI iA'R' : Algebra A' R' := φ'.toRingHom.toAlgebra
  haveI : IsScalarTower A' B R' := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a' => (hφB a').symm)
  letI iC'R' : Algebra C' R' := (φB.comp θ'.toRingHom).toAlgebra
  haveI : IsScalarTower C' B R' := IsScalarTower.of_algebraMap_eq' rfl
  have hδφ' : smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A')))
      (Spec.map (CommRingCat.ofHom φ'.toRingHom)) =
      Module.length R' (Submodule.torsion R' (R' ⊗[B] Ω[B⁄R])) := by
    rw [smoothnessDefect_Spec_eq]
    exact (length_torsion_baseChange_kaehler_eq_of_formallyEtale R A' B R').symm

  have hψ : ∀ c : C, algebraMap C' R' (algebraMap C C' c) = algebraMap C R' c := by
    intro c
    change φB (θ' (algebraMap C C' c)) = φg (algebraMap C Ag c)
    rw [θ'.commutes, IsScalarTower.algebraMap_apply C Ag B, ← RingHom.comp_apply, hφBAg]

  obtain ⟨eF⟩ := KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    (R := R) (C := C) (A := Ag) (R' := R') hθ
  obtain ⟨eF'⟩ := KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
    (R := R) (C := C') (A := B) (R' := R') hθ's
  rw [hδφ, hδφ', smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' eF,
    smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' eF']

  obtain ⟨hregC', hJC'⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton JC (algebraMap R C π) hπJC
  have hπJ' : algebraMap A Ag (algebraMap R A π) ∈ J.map (algebraMap A Ag) := Ideal.mem_map_of_mem _ hπJ
  obtain ⟨hregB, -⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton (J.map (algebraMap A Ag))
    (algebraMap A Ag (algebraMap R A π)) hπJ'
  set πC' : C' := algebraMap R C' π with hπC'
  have hιπ : algebraMap C C' (algebraMap R C π) = πC' := (IsScalarTower.algebraMap_apply R C C' π).symm
  have hex : ∀ f : RingHom.ker (algebraMap C Ag), ∃ f' : C', πC' ^ 2 * f' = algebraMap C C' (f : C) := by
    rintro ⟨f, hf⟩
    have h1 : algebraMap C C' f ∈ (JC.map (algebraMap C C')) ^ 2 := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hIJ2 hf)
    rw [hJC', hιπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨f', hf'⟩ := h1
    exact ⟨f', by rw [mul_comm]; exact hf'⟩
  choose fp hfp using hex
  have hθ'ι : ∀ f : RingHom.ker (algebraMap C Ag), θ' (algebraMap C C' (f : C)) = 0 := by
    rintro ⟨f, hf⟩
    rw [θ'.commutes, IsScalarTower.algebraMap_apply C Ag B, RingHom.mem_ker.mp hf, map_zero]
  have hθ'fp : ∀ f : RingHom.ker (algebraMap C Ag), θ' (fp f) = 0 := by
    intro f
    have h1 : θ' (πC' ^ 2 * fp f) = 0 := by rw [hfp, hθ'ι]
    rw [map_mul, map_pow] at h1
    have hπB : θ' πC' = algebraMap Ag B (algebraMap A Ag (algebraMap R A π)) := by
      rw [hπC', IsScalarTower.algebraMap_apply R C C' π, θ'.commutes, ← IsScalarTower.algebraMap_apply R C B,
        IsScalarTower.algebraMap_apply R Ag B, IsScalarTower.algebraMap_apply R A Ag]
    have h2 : (algebraMap A Ag (algebraMap R A π)) ^ 2 • θ' (fp f) = 0 := by
      rw [Algebra.smul_def, map_pow, ← hπB]; exact h1
    exact (hregB.pow 2) (show (algebraMap A Ag (algebraMap R A π)) ^ 2 • θ' (fp f) =
      (algebraMap A Ag (algebraMap R A π)) ^ 2 • (0 : B) by rw [h2, smul_zero])

  let N : Submodule R' (R' ⊗[C] Ω[C⁄R]) :=
    Submodule.span R' (Set.range fun f : RingHom.ker (algebraMap C Ag) => (1 : R') ⊗ₜ[C] D R C (f : C))
  let N'full : Submodule R' (R' ⊗[C'] Ω[C'⁄R]) :=
    Submodule.span R' (Set.range fun f' : RingHom.ker (algebraMap C' B) => (1 : R') ⊗ₜ[C'] D R C' (f' : C'))
  let N'' : Submodule R' (R' ⊗[C'] Ω[C'⁄R]) :=
    Submodule.span R' (Set.range fun f : RingHom.ker (algebraMap C Ag) => (1 : R') ⊗ₜ[C'] D R C' (fp f))
  change Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'full)) + 1 ≤
    max 1 (Module.length R' (Submodule.torsion R' ((R' ⊗[C] Ω[C⁄R]) ⧸ N)))

  have hRC' : ∀ r : R, algebraMap C' R' (algebraMap R C' r) = algebraMap R R' r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R C C' r, hψ]
    change φg (algebraMap C Ag (algebraMap R C r)) = algebraMap R R' r
    rw [← IsScalarTower.algebraMap_apply R C Ag, IsScalarTower.algebraMap_apply R A Ag, hφg, AlgHom.commutes]
  set π' : R' := algebraMap R R' π with hπ'def
  have hπ'irr : Irreducible π' := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hR'.map_maximalIdeal, hπ, Ideal.map_span,
      Set.image_singleton]
  have hπ'ne : π' ≠ 0 := hπ'irr.ne_zero
  have hψπ : algebraMap C' R' πC' = π' := by rw [hπC', hRC']

  have hN''le : N'' ≤ N'full := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨⟨fp f, RingHom.mem_ker.mpr (hθ'fp f)⟩, rfl⟩

  have htmul : ∀ (c : C') (m : Ω[C'⁄R]),
      ((1 : R') ⊗ₜ[C'] (c • m) : R' ⊗[C'] Ω[C'⁄R]) = algebraMap C' R' c • ((1 : R') ⊗ₜ[C'] m) :=
    fun c m => one_tmul_smul_eq c m
  have hπC'sq : πC' ^ 2 = algebraMap R C' (π ^ 2) := by rw [hπC', map_pow]
  have hIC' : ∀ x ∈ (RingHom.ker (algebraMap C Ag)).map (algebraMap C C'),
      θ' x = 0 ∧ ((1 : R') ⊗ₜ[C'] D R C' x) ∈ N'' := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => θ' x = 0 ∧ ((1 : R') ⊗ₜ[C'] D R C' x) ∈ N'') ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨hθ'ι ⟨f, hf⟩, ?_⟩
      rw [← hfp ⟨f, hf⟩, Derivation.leibniz, hπC'sq, Derivation.map_algebraMap, smul_zero, add_zero, htmul]
      exact N''.smul_mem _ (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)
    · exact ⟨map_zero _, by rw [map_zero, TensorProduct.tmul_zero]; exact Submodule.zero_mem _⟩
    · rintro x y - - ⟨hx0, hx⟩ ⟨hy0, hy⟩
      exact ⟨by rw [map_add, hx0, hy0, add_zero], by rw [map_add, TensorProduct.tmul_add]; exact N''.add_mem hx hy⟩
    · rintro c x - ⟨hx0, hx⟩
      refine ⟨by rw [smul_eq_mul, map_mul, hx0, mul_zero], ?_⟩
      rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, htmul, htmul]
      have hψx : algebraMap C' R' x = 0 := by
        change φB (θ' x) = 0
        rw [hx0, map_zero]
      rw [hψx, zero_smul, add_zero]
      exact N''.smul_mem _ hx

  have htors : ∀ x ∈ N'full, ∃ s : R', s ≠ 0 ∧ s • x ∈ N'' := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∃ s : R', s ≠ 0 ∧ s • x ∈ N'') ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨f', hf'⟩, rfl⟩
      have h0 : θ' f' = 0 := RingHom.mem_ker.mp hf'
      obtain ⟨ν, hν⟩ := (hθ'k f').mp h0
      refine ⟨π' ^ ν, pow_ne_zero ν hπ'ne, ?_⟩
      have h1 := (hIC' _ hν).2
      rw [Derivation.leibniz, TensorProduct.tmul_add, htmul, htmul, map_pow, hψπ] at h1
      have h2 : (D R C') ((algebraMap R _ π) ^ ν) = 0 := by
        rw [← map_pow]; exact Derivation.map_algebraMap _ _
      rw [h2, TensorProduct.tmul_zero, smul_zero, add_zero] at h1
      simpa only using h1
    · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact Submodule.zero_mem _⟩
    · rintro x y - - ⟨s, hs, hsx⟩ ⟨t, ht, hty⟩
      refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
      rw [smul_add]
      exact N''.add_mem (by rw [mul_comm, mul_smul]; exact N''.smul_mem t hsx)
        (by rw [mul_smul]; exact N''.smul_mem s hty)
    · rintro a x - ⟨s, hs, hsx⟩
      refine ⟨s, hs, ?_⟩
      rw [smul_comm]
      exact N''.smul_mem _ hsx
  have hmono : Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'full)) ≤
      Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'')) :=
    length_torsion_quotient_mono_of_forall_exists_smul_mem N'' N'full hN''le htors

  haveI : IsScalarTower C C' R' := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => (hψ c).symm)
  let bF := Algebra.TensorProduct.basis R' b
  let bF' := Algebra.TensorProduct.basis R' b'
  let e0 : (Fin r ⊕ Fin n → R') ≃ₗ[R'] ((Fin r → R') × (Fin n → R')) := LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin n) R' R'
  let κ : (R' ⊗[C] Ω[C⁄R]) ≃ₗ[R'] ((Fin r → R') × (Fin n → R')) := bF.equivFun.trans e0
  let κ' : (R' ⊗[C'] Ω[C'⁄R]) ≃ₗ[R'] ((Fin r → R') × (Fin n → R')) := bF'.equivFun.trans e0
  let Dm : ((Fin r → R') × (Fin n → R')) →ₗ[R'] ((Fin r → R') × (Fin n → R')) := (LinearMap.id : (Fin r → R') →ₗ[R'] (Fin r → R')).prodMap
    (π' • (LinearMap.id : (Fin n → R') →ₗ[R'] (Fin n → R')))
  have he0 : ∀ f : Fin r ⊕ Fin n → R', e0 f = (fun i => f (Sum.inl i), fun j => f (Sum.inr j)) :=
    fun f => rfl
  have hDmap : ∀ (u : Fin r → R') (w : Fin n → R'), Dm (u, w) = (u, π' • w) := fun u w => rfl

  let Φ : (R' ⊗[C] Ω[C⁄R]) →ₗ[R'] (R' ⊗[C'] Ω[C'⁄R]) :=
    ((KaehlerDifferential.mapBaseChange R C C').baseChange R').comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange C C' R' R' Ω[C⁄R]).symm.toLinearMap
  have hΦ : ∀ m : Ω[C⁄R], Φ ((1 : R') ⊗ₜ[C] m) = (1 : R') ⊗ₜ[C'] KaehlerDifferential.map R R C C' m := by
    intro m
    change ((KaehlerDifferential.mapBaseChange R C C').baseChange R')
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange C C' R' R' Ω[C⁄R]).symm ((1 : R') ⊗ₜ[C] m)) = _
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
      KaehlerDifferential.mapBaseChange_tmul]
    exact congrArg ((1 : R') ⊗ₜ[C'] ·) (one_smul C' ((KaehlerDifferential.map R R C C') m))
  have hmap_y : ∀ i, KaehlerDifferential.map R R C C' (b (Sum.inl i)) = b' (Sum.inl i) := by
    intro i; rw [hby, KaehlerDifferential.map_D, hb'y]
  have hmap_z : ∀ j, KaehlerDifferential.map R R C C' (b (Sum.inr j)) = πC' • b' (Sum.inr j) := by
    intro j; rw [hbz, KaehlerDifferential.map_D, hπC', hb'z]
  have hKC : (κ'.toLinearMap.comp Φ) = Dm.comp κ.toLinearMap := by
    refine bF.ext fun k => ?_
    rcases k with i | j
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have h1 : Φ (bF (Sum.inl i)) = bF' (Sum.inl i) := by
        rw [Algebra.TensorProduct.basis_apply, hΦ, hmap_y, (Algebra.TensorProduct.basis_apply b' _).symm]
      change κ' (Φ (bF (Sum.inl i))) = Dm (κ (bF (Sum.inl i)))
      rw [h1]
      change e0 (bF'.equivFun (bF' (Sum.inl i))) = Dm (e0 (bF.equivFun (bF (Sum.inl i))))
      refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
      · simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, he0, hDmap]
        try simp [Finsupp.single_apply, Prod.smul_mk, Pi.smul_apply, smul_ite]
      · simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, he0, hDmap]
        try simp [Finsupp.single_apply, Prod.smul_mk, Pi.smul_apply, smul_ite]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have h1 : Φ (bF (Sum.inr j)) = π' • bF' (Sum.inr j) := by
        rw [Algebra.TensorProduct.basis_apply, hΦ, hmap_z, htmul, hψπ, (Algebra.TensorProduct.basis_apply b' _).symm]
      change κ' (Φ (bF (Sum.inr j))) = Dm (κ (bF (Sum.inr j)))
      rw [h1, map_smul]
      change π' • e0 (bF'.equivFun (bF' (Sum.inr j))) = Dm (e0 (bF.equivFun (bF (Sum.inr j))))
      refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
      · simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, he0, hDmap]
        try simp [Finsupp.single_apply, Prod.smul_mk, Pi.smul_apply, smul_ite]
      · simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, he0, hDmap]
        try simp [Finsupp.single_apply, Prod.smul_mk, Pi.smul_apply, smul_ite]
  have hKC' : ∀ x, κ' (Φ x) = Dm (κ x) := fun x => congrArg (fun L => L x) hKC |> fun h => by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using h

  let I2 : Ideal R' := Ideal.span {π' ^ 2}
  have hΦgen : ∀ f : RingHom.ker (algebraMap C Ag),
      Φ ((1 : R') ⊗ₜ[C] D R C (f : C)) = (π' ^ 2) • ((1 : R') ⊗ₜ[C'] D R C' (fp f)) := by
    intro f
    rw [hΦ, KaehlerDifferential.map_D, ← hfp f, Derivation.leibniz, hπC'sq, Derivation.map_algebraMap, smul_zero,
      add_zero, ← hπC'sq, htmul, map_pow, hψπ]
  have hNΦ : N.map Φ = I2 • N'' := by
    apply le_antisymm
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
      rw [hΦgen]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (Submodule.subset_span ⟨f, rfl⟩)
    · rw [Submodule.smul_le]
      rintro a ha x hx
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [mul_smul]
      refine Submodule.smul_mem _ t ?_
      have hle : N'' ≤ (N.map Φ).comap ((π' ^ 2) • LinearMap.id) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨f, rfl⟩
        change ((1 : R') ⊗ₜ[C'] D R C' (fp f)) ∈ Submodule.comap ((π' ^ 2) • LinearMap.id) (N.map Φ)
        rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, ← hΦgen]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨f, rfl⟩)
      simpa only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply] using hle hx
  have hNcDm : (N.map κ.toLinearMap).map Dm = I2 • N''.map κ'.toLinearMap := by
    rw [← Submodule.map_comp, ← hKC, Submodule.map_comp, hNΦ, Submodule.map_smul'']

  let Fsub : Submodule R' ((Fin r → R') × (Fin n → R')) := (⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π'} : Ideal R') • ⊤)
  have hOff_Dm_mem_Iv : ∀ v : ((Fin r → R') × (Fin n → R')), Dm v ∈ Fsub := by
    rintro ⟨u, w⟩
    refine ⟨trivial, ?_⟩
    change π' • w ∈ (Ideal.span {π'} : Ideal R') • (⊤ : Submodule R' (Fin n → R'))
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  have hFinrank_ker_aeval_minpoly_le : Function.Injective Dm := by
    rintro ⟨u, w⟩ ⟨u', w'⟩ h
    simp only [Dm, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : w = w' := smul_right_injective (Fin n → R') hπ'ne h2
    rw [this]
  have hDm_surj : ∀ y ∈ Fsub, ∃ v, Dm v = y := by
    rintro ⟨u, w'⟩ ⟨-, hw'⟩
    change w' ∈ (Ideal.span {π'} : Ideal R') • (⊤ : Submodule R' (Fin n → R')) at hw'
    rw [Submodule.ideal_span_singleton_smul] at hw'
    obtain ⟨w, -, rfl⟩ := hw'
    exact ⟨(u, w), rfl⟩
  let Dm' : ((Fin r → R') × (Fin n → R')) ≃ₗ[R'] Fsub := LinearEquiv.ofBijective (Dm.codRestrict Fsub hOff_Dm_mem_Iv)
    ⟨fun a b h => hFinrank_ker_aeval_minpoly_le (congrArg Subtype.val h), fun y => by
      obtain ⟨v, hv⟩ := hDm_surj y.1 y.2; exact ⟨v, Subtype.ext hv⟩⟩

  have hyp193 : I2 • N''.map κ'.toLinearMap ≤ Fsub := by
    rw [← hNcDm]; rintro _ ⟨v, -, rfl⟩; exact hOff_Dm_mem_Iv v
  have hJ1 := IsDiscreteValuationRing.length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod π' hπ'irr r n
    (N''.map κ'.toLinearMap) hyp193
  have eq1 : Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'')) =
      Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N''.map κ'.toLinearMap)) :=
    smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' (Submodule.Quotient.equiv _ _ κ' rfl)
  have hmapDm' : (N.map (κ.trans Dm').toLinearMap) = (I2 • N''.map κ'.toLinearMap).comap Fsub.subtype := by
    rw [← hNcDm]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨κ x, Submodule.mem_map_of_mem hx, rfl⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩, hv⟩
      refine ⟨x, hx, Subtype.ext ?_⟩
      change Dm (κ x) = Fsub.subtype y
      exact hv
  have eq2 : Module.length R' (Submodule.torsion R' ((R' ⊗[C] Ω[C⁄R]) ⧸ N)) =
      Module.length R' (Submodule.torsion R' (Fsub ⧸ (I2 • N''.map κ'.toLinearMap).comap Fsub.subtype)) :=
    smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv'
      (Submodule.Quotient.equiv _ _ (κ.trans Dm') hmapDm')
  have key : Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'')) +
      Module.finrank R' (N''.map κ'.toLinearMap) ≤
      Module.length R' (Submodule.torsion R' ((R' ⊗[C] Ω[C⁄R]) ⧸ N)) := by
    rw [eq1, eq2]; exact hJ1

  by_cases hρ : Module.finrank R' (N''.map κ'.toLinearMap) = 0
  · have hbot : N''.map κ'.toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨a, ha, hax⟩ := (Module.finrank_eq_zero_iff.mp hρ) ⟨x, hx⟩
      have h' : a • x = 0 := congrArg Subtype.val hax
      exact (smul_eq_zero.mp h').resolve_left ha
    have h0 : Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N''.map κ'.toLinearMap)) = 0 := by
      rw [hbot]
      have e := (Submodule.quotEquivOfEqBot (⊥ : Submodule R' ((Fin r → R') × (Fin n → R'))) rfl)
      rw [smoothnessDefect_eq_length_torsion_global.length_torsion_eq_of_equiv' e,
        Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance]
      exact Module.length_bot
    have h0' : Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'full)) = 0 :=
      le_antisymm (hmono.trans (by rw [eq1, h0])) bot_le
    rw [h0', zero_add]
    exact le_max_left _ _
  · have h1 : (1 : ℕ∞) ≤ Module.finrank R' (N''.map κ'.toLinearMap) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hρ
    calc Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'full)) + 1
        ≤ Module.length R' (Submodule.torsion R' ((R' ⊗[C'] Ω[C'⁄R]) ⧸ N'')) +
            Module.finrank R' (N''.map κ'.toLinearMap) := add_le_add hmono h1
      _ ≤ Module.length R' (Submodule.torsion R' ((R' ⊗[C] Ω[C⁄R]) ⧸ N)) := key
      _ ≤ _ := le_max_right _ _
end SmoothnessDefectDilatation
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

theorem NeronModelInfra.smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (J : Ideal A) (hπJ : algebraMap R A π ∈ J)
    [Algebra (IsLocalRing.ResidueField R) (A ⧸ J)] [IsScalarTower R (IsLocalRing.ResidueField R) (A ⧸ J)]
    (hN : ∀ g : A,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : A →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (hR' : IsIndexOneExtension R R')
    (φ : A →ₐ[R] R') (hgen : PrimeSpectrum.comap φ.toRingHom (⊥ : PrimeSpectrum R') ∈ Algebra.smoothLocus R A)
    (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) = (IsLocalRing.maximalIdeal R').comap φ)
    (hsmooth : Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮)
    (hfree : (⟨𝔮, ‹_›⟩ : PrimeSpectrum (A ⧸ J)) ∈
      Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] Ω[A⁄R]))
    (φ' : AffineDilatation.Ring J (algebraMap R A π) →ₐ[R] R')
    (hφ' : ∀ a : A, φ' (algebraMap A (AffineDilatation.Ring J (algebraMap R A π)) a) = φ a) :
    smoothnessDefect
        (Spec.map (CommRingCat.ofHom (algebraMap R (AffineDilatation.Ring J (algebraMap R A π)))))
        (Spec.map (CommRingCat.ofHom φ'.toRingHom)) + 1 ≤
      max 1 (smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom φ.toRingHom))) := by p2m_exact_reverting @_root_.FermatProofs.SmoothnessDefectDilatation.solution
end
