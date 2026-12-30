import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullTorsionPointsCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.PointCountEqRank
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelClosedSubscheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
theorem iso_setup {T : Type} [CommRing T] {K : SmallScheme₄} (c : K ⟶ Sp T) [IsFinite c] {B : Type} [CommRing B]
    [Algebra T B] (k : Sp B ⟶ K) [IsClosedImmersion k] (hk : k ≫ c = spm (algebraMap T B)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra T C) (_ : Module.Finite T C) (e : Sp C ≅ K) (π : C →ₐ[T] B),
      Function.Surjective π ∧ e.hom ≫ c = spm (algebraMap T C) ∧ spm π.toRingHom ≫ e.hom = k := by
  have : IsAffine K := isAffine_of_isAffineHom c
  obtain ⟨C, _, ⟨e⟩⟩ := Md.aff_iso K
  obtain ⟨α, hα⟩ := Md.exists_specMap_eq (e.hom ≫ c)
  obtain ⟨β, hβ⟩ := Md.exists_specMap_eq (k ≫ e.inv)
  have hs : Function.Surjective β := by
    have : IsClosedImmersion (spm β) := by rw [hβ]; infer_instance
    exact IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
      RingHom.surjective_respectsIso (CommRingCat.ofHom β) |>.1 this
  have hf : α.Finite := by
    have : IsFinite (spm α) := by rw [hα]; infer_instance
    exact (IsFinite.SpecMap_iff _).1 this
  let _ := α.toAlgebra
  have hc : β.comp α = algebraMap T B := Md.eq_of_specMap_eq₄ (by
    rw [Md.specMap_ringHom_comp₂, hα, hβ, ← hk]; simp)
  have : Module.Finite T C := hf
  refine ⟨C, _, _, this, e, ⟨β, fun r => RingHom.congr_fun hc r⟩, hs, hα.symm, ?_⟩
  change spm β ≫ e.hom = k
  rw [hβ]; simp
theorem isIso_specMap_of_bijective {C B : Type} [CommRing C] [CommRing B] (β : C →+* B) (h : Function.Bijective β) :
    IsIso (spm β) := by
  have : IsIso (CommRingCat.ofHom β) := (ConcreteCategory.isIso_iff_bijective _).2 h
  infer_instance
variable {T : Type} [CommRing T] {g : ℕ}
theorem tors_of_iso {X : AbS T g} {K : SmallScheme₄} {B : Type} [CommRing B] {n : ℕ} {ι : K ⟶ X.A} {j : Sp B ⟶ X.A}
    (k : Sp B ⟶ K) [IsIso k] (hk : k ≫ ι = j)
    (hE : ∀ (W : SmallScheme₄) (t : W ⟶ Sp T) (y : SchemeHomOver t X.f), X.L.nsmul t n y = X.L.one t ↔ ∃ z : W ⟶ Sp B, z ≫ j = y.1)
    {W : SmallScheme₄} {t : W ⟶ Sp T} (x : X.Pt t) (h : ∃ k₀ : W ⟶ K, k₀ ≫ ι = x.1) : n • x = 0 := by
  obtain ⟨k₀, hk₀⟩ := h
  exact (hE W t x).2 ⟨k₀ ≫ inv k, by rw [← hk, Category.assoc, IsIso.inv_hom_id_assoc, hk₀]⟩
theorem card_tors {κ : Type} [Field κ] [IsAlgClosed κ] (X : AbS κ g) (n : ℕ) (hn : (n : κ) ≠ 0) :
    Nat.card {x : X.P κ // n • x = 0} = n ^ (2 * g) := by
  have h := natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq X.L X.comm X.bundle g X.dim κ n hn
  rw [← h]
  exact Nat.card_congr ⟨fun x => ⟨AlgPoints.ofPoint x.1, (AlgPoints.mem_torsionBy_iff n _).2 x.2⟩,
    fun y => ⟨AlgPoints.toPoint y.1, (AlgPoints.mem_torsionBy_iff n _).1 y.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem finrank_tors {κ : Type} [Field κ] [IsAlgClosed κ] (X : AbS κ g) (n : ℕ) (hn : (n : κ) ≠ 0)
    {B : Type} [CommRing B] [Algebra κ B] [Algebra.Etale κ B] (j : Sp B ⟶ X.A) (hj : j ≫ X.f = spm (algebraMap κ B))
    [Mono j] (hE : ∀ (W : SmallScheme₄) (t : W ⟶ Sp κ) (y : SchemeHomOver t X.f), X.L.nsmul t n y = X.L.one t ↔
      ∃ z : W ⟶ Sp B, z ≫ j = y.1) : Module.finrank κ B = n ^ (2 * g) := by
  rw [← Algebra.Etale.natCard_algHom_eq_finrank_of_isAlgClosed κ B, ← card_tors X n hn]
  let Φ : (B →ₐ[κ] κ) → {x : X.P κ // n • x = 0} := fun w =>
    ⟨⟨spm w.toRingHom ≫ j, by
      rw [Category.assoc, hj, ← Md.specMap_ringHom_comp₂]; congr 1; exact w.comp_algebraMap⟩,
      (hE _ _ _).2 ⟨_, rfl⟩⟩
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨fun w w' h => ?_, fun x => ?_⟩)
  · have h1 : spm w.toRingHom ≫ j = spm w'.toRingHom ≫ j := congrArg (fun z => z.1.1) h
    rw [cancel_mono] at h1
    exact AlgHom.coe_ringHom_injective (Md.eq_of_specMap_eq₄ h1)
  · obtain ⟨z, hz⟩ := (hE _ _ x.1).1 x.2
    obtain ⟨w, rfl⟩ := Md.exists_specMap_eq z
    have h2 : w.comp (algebraMap κ B) = algebraMap κ κ := Md.eq_of_specMap_eq₄ (by
      rw [Md.specMap_ringHom_comp₂, ← hj, ← Category.assoc, hz]; exact x.1.2)
    exact ⟨⟨w, fun r => RingHom.congr_fun h2 r⟩, Subtype.ext (Subtype.ext hz)⟩
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
variable {g : ℕ}
theorem kernelEq_of_torsion_subset {κ : Type} [Field κ] [IsAlgClosed κ] (X : AbS κ g) {M : X.A.Modules} (hM : Inv M)
    (hv : Scheme.Modules.ClosedImmersionBySections M X.f) (t : ℕ) (ht0 : 0 < t) (ht : (t : κ) ≠ 0)
    (hd : Scheme.Modules.geomFibreH0Finrank X.f M κ (RingHom.id κ) = t ^ g)
    (hsub : ∀ (S : Type) [CommRing S] [Algebra κ S] (x : X.P S), t • x = 0 → MemPolarisationKernel X M x) : KEq X M t := by
  have := Md.smoothOfRelativeDimension_structureMap X
  obtain ⟨𝒰, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq κ X.f X.bundle g
  have hχ : Md.chi X 𝒰 M = ((t ^ g : ℕ) : ℤ) := (Md.eulerChar_eq_geomFibreH0Finrank X 𝒰 hM hv).trans (by rw [hd])
  have h0 : Md.chi X 𝒰 M ≠ 0 := by rw [hχ]; exact_mod_cast (pow_pos ht0 g).ne'
  obtain ⟨K, ι, hι, hf, hK⟩ :=
    X.L.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero κ X.bundle M hM 𝒰 h0
  have hsq := AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero κ X.f X.L
    X.comm X.bundle g 𝒰 M hM ι hι hf fun _ _ t x => hK t x
  have hK' : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp κ) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x := fun R _ s x =>
    (hK s x).trans (Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing
      κ X.f X.L M hM R s x)
  obtain ⟨B, _, _, _, _, j, hj, hjc, hE⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm
      X.bundle g X.dim t ht0 (Ne.isUnit ht)
  let e : X.P B := ⟨j, hj⟩
  obtain ⟨k, hk⟩ := (hK' _ _ e).2 (hsub B e ((hE _ _ e).2 ⟨𝟙 _, Category.id_comp _⟩))
  have hk' : k ≫ ι = j := hk
  have : IsClosedImmersion (k ≫ ι) := by rw [hk']; exact hjc
  have : IsClosedImmersion k := IsClosedImmersion.of_comp k ι
  obtain ⟨C, _, _, _, e₀, π, hs, hc, hπ⟩ := iso_setup (ι ≫ X.f) k (by rw [← Category.assoc, hk', hj])
  have hB := finrank_tors X t ht j hj hE
  have hC : Module.finrank κ C = t ^ (2 * g) := by
    have h1 := Scheme.Hom.finrank_SpecMap_algebraMap κ C (IsLocalRing.closedPoint κ)
    rw [Module.rankAtStalk_eq_finrank_of_free] at h1
    rw [show Md.chi X 𝒰 M = _ from rfl] at hχ
    have h2 := hsq
    rw [← Scheme.Hom.finrank_comp_left_of_isIso e₀.hom, hc] at h2
    erw [h1] at h2
    rw [show (OModulePresheaf.ofModules X.f M).eulerChar 𝒰 = Md.chi X 𝒰 M from rfl, hχ] at h2
    have h3 : (t ^ g) ^ 2 = Module.finrank κ C := by exact_mod_cast h2
    rw [← h3, ← pow_mul, mul_comm]
  have hinj : Function.Injective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := π.toLinearMap) (hC.trans hB.symm)).2 hs
  have : IsIso (spm π.toRingHom) := isIso_specMap_of_bijective _ ⟨hinj, hs⟩
  have : IsIso k := by rw [← hπ]; infer_instance
  intro S _ _ x
  refine ⟨fun h => tors_of_iso k hk' hE x ((hK' _ _ x).2 h), hsub S x⟩
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
variable {T : Type} [CommRing T] {g : ℕ}
def FibAt (X : AbS T g) (M : X.A.Modules) (t : ℕ) {Ω : Type} [Field Ω] (φ : T →+* Ω) : Prop :=
  ∃ (X' : AbS Ω g) (gA : X'.A ⟶ X.A) (L' : X'.A.Modules), IsBC φ X X' gA ∧ Inv L' ∧ LocallyIsomorphicOnBase X' (pb gA M) L' ∧
    KEq X' L' t
theorem memKernel_iff_nsmul_eq_zero {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {t : ℕ} {Ω : Type} [Field Ω] [Algebra T Ω]
    (h : FibAt X M t (algebraMap T Ω)) {S : Type} [CommRing S] [Algebra T S] [Algebra Ω S] [IsScalarTower T Ω S]
    (z : X.P S) : Polarisation.MemKernel X.f X.L M _ z ↔ t • z = 0 := by
  obtain ⟨X', gA, L', hb, hL', hi, hk⟩ := h
  have hs : spm (algebraMap Ω S) ≫ spm (algebraMap T Ω) = spm (algebraMap T S) := by
    rw [← Md.specMap_ringHom_comp₂, ← IsScalarTower.algebraMap_eq]
  obtain ⟨y, rfl⟩ := exists_pu_eq hb _ _ hs z
  rw [← memKernel_baseChange_iff hb hM hL' hi, ← map_nsmul, ← map_zero (pu hb _ _ hs), (pushforwardPoint_injective hb _ _ hs).eq_iff]
  exact hk S y
theorem inc_comp {C Ω : Type} [CommRing C] [Algebra T C] [Field Ω] [Algebra T Ω] :
    spm (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).toRingHom ≫ spm (algebraMap T C) =
      spm (algebraMap T (Ω ⊗[T] C)) := by
  rw [← Md.specMap_ringHom_comp₂]; congr 1
  exact (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).comp_algebraMap
theorem sub_of_fam {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {K : SmallScheme₄} (ι : K ⟶ X.A) [IsClosedImmersion ι]
    (hK : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x)
    {B : Type} [CommRing B] [Algebra T B] [Module.Projective T B] (j : Sp B ⟶ X.A)
    (hj : j ≫ X.f = spm (algebraMap T B)) {t : ℕ} (ht : t • (show X.P B from ⟨j, hj⟩) = 0)
    (Fam : ∀ b : T, b ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ b ≠ 0 ∧ FibAt X M t φ) :
    ∃ k : Sp B ⟶ K, k ≫ ι = j := by
  obtain ⟨J, hJ⟩ := Md.IsClosedCondition.of_closed (pullback.snd ι j) inferInstance
  have hJ0 : J = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_family (T := T) a fun b hb => ?_
    obtain ⟨Ω, _, φ, h1, h2⟩ := Fam b hb
    refine ⟨Ω, inferInstance, φ, h1, fun f => ?_⟩
    let _ : Algebra T Ω := φ.toAlgebra
    let inc := (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := B)).toRingHom
    have hz : t • Pt.res X (spm inc) inc_comp (show X.P B from ⟨j, hj⟩) = 0 := by rw [← map_nsmul, ht, map_zero]
    obtain ⟨k, hk⟩ := (hK _ _ _).2 ((memKernel_iff_nsmul_eq_zero hM h2 (S := Ω ⊗[T] B) _).2 hz)
    have hk' : k ≫ ι = spm inc ≫ j := hk
    have h3 := (hJ (Ω ⊗[T] B) inc).1 ⟨pullback.lift k (spm inc) hk', pullback.lift_snd _ _ _⟩
    have h4 : (1 : Ω) ⊗ₜ[T] a = 0 := h3 ha
    exact dual_zero a h4 f
  obtain ⟨y, hy⟩ := (hJ B (RingHom.id B)).2 (hJ0 ▸ bot_le)
  refine ⟨y ≫ pullback.fst ι j, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Md.specMap_ringHom_id₆, Category.id_comp]
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
variable {T : Type} [CommRing T] {g : ℕ}
theorem finite_K {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {K : SmallScheme₄} (ι : K ⟶ X.A) [IsClosedImmersion ι]
    (hK : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x)
    {t : ℕ} (ht0 : 0 < t) (htu : IsUnit (t : T))
    (Fib : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω), FibAt X M t φ) : IsFinite (ι ≫ X.f) := by
  have := X.bundle.proper
  suffices LocallyQuasiFinite (ι ≫ X.f) from IsFinite.of_isProper_of_locallyQuasiFinite _
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff, eq_top_iff]
  intro x _
  refine ValuativeTestSquares.quasiFiniteAt_of_finite_fibre (ι ≫ X.f) x ?_
  let q : Sp T := (ι ≫ X.f).base x
  let Ω := AlgebraicClosure q.asIdeal.ResidueField
  let φ : T →+* Ω := (algebraMap _ Ω).comp (algebraMap T q.asIdeal.ResidueField)
  have h2 : (spm φ).base (⊥ : PrimeSpectrum Ω) = q := by
    apply PrimeSpectrum.ext; ext a
    change φ a = 0 ↔ _
    simp [φ, Ideal.algebraMap_residueField_eq_zero]
  have hfin : {y : Sp Ω ⟶ K | y ≫ ι ≫ X.f = spm φ}.Finite := by
    obtain ⟨X', gA, L', hb, hL', hi, hk⟩ := Fib Ω φ
    have hs : spm (algebraMap Ω Ω) ≫ spm φ = spm φ := by
      rw [← Md.specMap_ringHom_comp₂]
    have hne : (t : Ω) ≠ 0 := by simpa using (htu.map φ).ne_zero
    have hc := card_tors X' t hne
    have : Finite {y : X'.P Ω // t • y = 0} := Nat.finite_of_card_ne_zero (by
      rw [hc]; exact (pow_pos ht0 _).ne')
    let pt : {y : Sp Ω ⟶ K // y ≫ ι ≫ X.f = spm φ} → X.Pt (spm φ) := fun y =>
      ⟨y.1 ≫ ι, by rw [Category.assoc]; exact y.2⟩
    have hex : ∀ y, ∃ z : X'.P Ω, pu hb _ _ hs z = pt y := fun y => exists_pu_eq hb _ _ hs _
    choose F hF using hex
    have hm : ∀ y, t • F y = 0 := fun y => (hk Ω (F y)).1 ((memKernel_baseChange_iff hb hM hL' hi _ _ hs _).2 (by
      rw [hF]; exact (hK _ _ _).1 ⟨y.1, rfl⟩))
    have : Finite {y : Sp Ω ⟶ K // y ≫ ι ≫ X.f = spm φ} :=
      Finite.of_injective (fun y => (⟨F y, hm y⟩ : {y : X'.P Ω // t • y = 0})) fun y y' h => by
        have h1 : F y = F y' := congrArg Subtype.val h
        have h2 : pt y = pt y' := by rw [← hF, ← hF, h1]
        have h3 : y.1 ≫ ι = y'.1 ≫ ι := congrArg Subtype.val h2
        exact Subtype.ext ((cancel_mono ι).1 h3)
    exact Set.finite_coe_iff.1 this
  have := ValuativeTestSquares.finite_fibre (ι ≫ X.f) (spm φ) hfin (⊥ : PrimeSpectrum Ω)
  erw [h2] at this
  exact this
theorem of_fib [IsNoetherianRing T] (X : AbS T g) {M : X.A.Modules} (hM : Inv M)
    {t : ℕ} (ht0 : 0 < t) (htu : IsUnit (t : T))
    (hsub : ∀ {K : SmallScheme₄} (ι : K ⟶ X.A) [IsClosedImmersion ι],
      (∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
        (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x) →
      ∀ {B : Type} [CommRing B] [Algebra T B] [Module.Projective T B] (j : Sp B ⟶ X.A)
      (hj : j ≫ X.f = spm (algebraMap T B)), t • (show X.P B from ⟨j, hj⟩) = 0 → ∃ k : Sp B ⟶ K, k ≫ ι = j)
    (Fib : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω), FibAt X M t φ) : KEq X M t := by
  obtain ⟨K, ι, hι, hK⟩ :=
    AbelianSchemePropertyBundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
      X.bundle X.L M hM
  have hK' : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x := fun R _ s x => hK R s x
  obtain ⟨B, _, _, _, _, j, hj, hjc, hE⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm
      X.bundle g X.dim t ht0 htu
  have : Module.FinitePresentation T B := Module.finitePresentation_of_finite T B
  have : Module.Projective T B := Module.Flat.projective_of_finitePresentation
  obtain ⟨k, hk⟩ := hsub ι hK' j hj ((hE _ _ _).2 ⟨𝟙 _, Category.id_comp _⟩)
  have : IsClosedImmersion (k ≫ ι) := by rw [hk]; exact hjc
  have : IsClosedImmersion k := IsClosedImmersion.of_comp k ι
  have : IsFinite (ι ≫ X.f) := finite_K hM ι hK' ht0 htu Fib
  obtain ⟨C, _, _, _, e₀, π, hs, hc, hπ⟩ := iso_setup (ι ≫ X.f) k (by rw [← Category.assoc, hk, hj])
  have hinj : Function.Injective π := inj_of_geom π hs fun m hm => by
    let _ := Ideal.Quotient.field m
    let Ω := AlgebraicClosure (T ⧸ m)
    let φ : T →+* Ω := (algebraMap (T ⧸ m) Ω).comp (Ideal.Quotient.mk m)
    let _ : Algebra T Ω := φ.toAlgebra
    refine ⟨Ω, inferInstance, inferInstance, fun a ha => ?_, fun a h0 => ?_⟩
    · change φ a = 0
      simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    let inc := (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).toRingHom
    let y : X.P C := ⟨e₀.hom ≫ ι, by rw [Category.assoc]; exact hc⟩
    have h1 := (memKernel_iff_nsmul_eq_zero hM (Fib Ω φ) (S := Ω ⊗[T] C) (Pt.res X (spm inc) inc_comp y)).1
      ((hK' _ _ _).1 ⟨spm inc ≫ e₀.hom, by simp [y]⟩)
    obtain ⟨w, hw⟩ := (hE _ _ _).1 h1
    obtain ⟨v, rfl⟩ := Md.exists_specMap_eq w
    have hw' : spm v ≫ j = spm inc ≫ e₀.hom ≫ ι := hw
    rw [← hk, ← hπ, Category.assoc] at hw'
    have h5 : spm v ≫ spm π.toRingHom = spm inc := by
      rw [← cancel_mono (e₀.hom ≫ ι), Category.assoc, hw']
    rw [← Md.specMap_ringHom_comp₂] at h5
    have h2 : v.comp π.toRingHom = inc := Md.eq_of_specMap_eq₄ h5
    have h3 := RingHom.congr_fun h2 a
    have h4 : v (π a) = (1 : Ω) ⊗ₜ[T] a := h3
    rw [← h4, h0, map_zero]
  have : IsIso (spm π.toRingHom) := isIso_specMap_of_bijective _ ⟨hinj, hs⟩
  have : IsIso k := by rw [← hπ]; infer_instance
  intro S _ _ x
  refine ⟨fun h => tors_of_iso k hk hE x ((hK' _ _ x).2 h), fun h => ?_⟩
  obtain ⟨z, hz⟩ := (hE _ _ x).1 h
  exact (hK' _ _ x).1 ⟨z ≫ k, by rw [Category.assoc, hk, hz]⟩
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
theorem Obj.sub_pts {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} (X : AbS T g) {M : X.A.Modules} (hM : Inv M)
    {t : ℕ} (ht0 : 0 < t) (htu : IsUnit (t : T))
    (Fam : ∀ b : T, b ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ b ≠ 0 ∧ Obj.FibAt X M t φ)
    {R : Type} [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s) (h : t • x = 0) :
    Polarisation.MemKernel X.f X.L M s x := by
  obtain ⟨K, ι, hι, hK⟩ :=
    AbelianSchemePropertyBundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
      X.bundle X.L M hM
  have hK' : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x := fun R _ s x => hK R s x
  obtain ⟨B, _, _, _, _, j, hj, hjc, hE⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit X.L X.comm
      X.bundle g X.dim t ht0 htu
  have : Module.FinitePresentation T B := Module.finitePresentation_of_finite T B
  have : Module.Projective T B := Module.Flat.projective_of_finitePresentation
  obtain ⟨k, hk⟩ := Obj.sub_of_fam hM ι hK' j hj ((hE _ _ _).2 ⟨𝟙 _, Category.id_comp _⟩) Fam
  obtain ⟨z, hz⟩ := (hE _ _ x).1 h
  exact (hK' _ _ x).1 ⟨z ≫ k, by rw [Category.assoc, hk, hz]⟩
theorem kernelDescent_of_jointlyInjective (bh : HomBaseChange) : DescInjK := by
  intro k _ _ D i T _ _ s u hok H
  have hM : Inv u.u.pol := u.u.pol_isInvertible
  have ht0 : 0 < i.t := by have := i.ht; omega
  have htu : IsUnit (i.t : T) := hok.2.1
  have Fam : ∀ b : T, b ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ b ≠ 0 ∧ Obj.FibAt u.X u.u.pol i.t φ := by
    intro b hb
    obtain ⟨Ω, _, _, φ, u', gA, h1, h2, -, h4⟩ := H b hb
    exact ⟨Ω, inferInstance, φ, h1, u'.X, gA, u'.u.pol, h2.1, u'.u.pol_isInvertible,
      locIso_of_iso _ h2.2.2.1, h4⟩
  refine Obj.of_fib u.X hM ht0 htu (fun ι _ hK _ _ _ _ j hj ht => Obj.sub_of_fam hM ι hK j hj ht Fam) ?_
  intro Ω _ _ φ
  obtain ⟨u', gA, hb⟩ := Obj.exists_naiveModuliObject_baseChange₂ symmetricPullback_holds rosatiCompatiblePullback_holds bh D i φ u
  have hM' : Inv u'.u.pol := u'.u.pol_isInvertible
  have hi : LocallyIsomorphicOnBase u'.X (pb gA u.u.pol) u'.u.pol := locIso_of_iso _ hb.2.2.1
  refine ⟨u'.X, gA, u'.u.pol, hb.1, hM', hi, Obj.kernelEq_of_torsion_subset u'.X hM' u'.u.pol_veryAmple i.t ht0
    (by simpa using (htu.map φ).ne_zero) ?_ fun S _ _ x hx => ?_⟩
  · exact (u'.u.pol_finrank Ω (RingHom.id Ω)).trans (Nat.sub_add_cancel (Nat.one_le_pow _ _ ht0))
  · refine (Obj.memKernel_baseChange_iff hb.1 hM hM' hi _ _ rfl x).2 (Obj.sub_pts u.X hM ht0 htu Fam _ _ ?_)
    rw [← map_nsmul, hx, map_zero]
theorem injectiveDescent_of_homBaseChange (bh : HomBaseChange) : DescInj := injectiveDescent_of_kernelDescent (kernelDescent_of_jointlyInjective bh)
theorem injectiveDescent_holds : DescInj := injectiveDescent_of_homBaseChange bcHom_holds
end UnitaryShimuraModels
end
end
