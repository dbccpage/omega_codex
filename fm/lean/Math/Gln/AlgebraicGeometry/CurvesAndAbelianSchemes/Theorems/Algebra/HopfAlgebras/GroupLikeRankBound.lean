import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GroupScheme.HopfKernelHopfAlgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.AntipodeInvolutive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.TranslationBijective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.PrimeSpectrum.OpenContainingMaximalIdeals
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.FlatLocusOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.FaithfullyFlatOverSubalgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.CartierReducedness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.LaurentPolynomialKrullDimension
section
namespace FermatProofs.S_Subalgebra_faithfullyFlat_of_faithfullyFlat_range_baseChange

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

open scoped TensorProduct

universe u v w

namespace SubalgebraBaseChangeFlatness

universe u₁ u₂ u₃

section Descent

variable (R : Type u₁) [CommRing R] (S : Type u₂) [CommRing S] [Algebra R S]
variable (M : Type u₃) [AddCommGroup M] [Module R M]

noncomputable def cancelIso (N : Type*) [AddCommGroup N] [Module R N] :
    (S ⊗[R] M) ⊗[S] (S ⊗[R] N) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S (S ⊗[R] M) N).trans
    (TensorProduct.AlgebraTensorModule.assoc R R S S M N)

theorem cancelIso_tmul {N : Type*} [AddCommGroup N] [Module R N] (s s' : S) (m : M) (n : N) :
    cancelIso R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (s' ⊗ₜ[R] n)) = (s' * s) ⊗ₜ[R] (m ⊗ₜ[R] n) := by
  simp [cancelIso, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.assoc_tmul, TensorProduct.smul_tmul', smul_eq_mul]

theorem cancelIso_naturality {N : Type*} [AddCommGroup N] [Module R N] {N' : Type*} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (z : (S ⊗[R] M) ⊗[S] (S ⊗[R] N)) :
    cancelIso R S M N' (((f.baseChange S).lTensor (S ⊗[R] M)) z)
      = (f.lTensor M).lTensor S (cancelIso R S M N z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
      induction x with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul s m =>
          induction y with
          | zero => simp
          | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul s' n =>
              rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, cancelIso_tmul, cancelIso_tmul,
                LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

theorem faithfullyFlat_of_faithfullyFlat_baseChange [Module.FaithfullyFlat R S]
    [Module.FaithfullyFlat S (S ⊗[R] M)] : Module.FaithfullyFlat R M := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  constructor
  ·
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
    have hfS : Function.Injective (f.baseChange S) := Module.Flat.lTensor_preserves_injective_linearMap f hf
    have hg : Function.Injective ((f.baseChange S).lTensor (S ⊗[R] M)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hfS
    have hcomp : ((f.lTensor M).lTensor S : S ⊗[R] (M ⊗[R] N) → S ⊗[R] (M ⊗[R] N'))
        = (cancelIso R S M N') ∘ ((f.baseChange S).lTensor (S ⊗[R] M)) ∘ (cancelIso R S M N).symm := by
      funext z
      simp only [Function.comp_apply]
      rw [cancelIso_naturality, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact (cancelIso R S M N').injective.comp (hg.comp (cancelIso R S M N).symm.injective)
  ·
    intro I hI hIM
    let J : Ideal S := I.map (algebraMap R S)
    have hJ : J ≠ ⊤ := by
      intro hJ
      have h1 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp inferInstance).2 I hI
      apply h1
      have hJ' : Ideal.map (algebraMap R S) I = ⊤ := hJ
      rw [Ideal.smul_top_eq_map, hJ']
      rfl
    have h2 := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal S (S ⊗[R] M)).mp inferInstance).2 J hJ
    apply h2

    have hone : ∀ m : M, (1 : S) ⊗ₜ[R] m ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
      intro m
      have hm : m ∈ I • (⊤ : Submodule R M) := by rw [hIM]; exact Submodule.mem_top
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro i hi n _
        have : (1 : S) ⊗ₜ[R] (i • n) = (algebraMap R S i) • ((1 : S) ⊗ₜ[R] n) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [this]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) Submodule.mem_top
      · intro x y hx hy
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
    rw [eq_top_iff]
    rintro z -
    induction z with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul s m =>
        have : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ s (hone m)

end Descent

end SubalgebraBaseChangeFlatness

namespace SubalgebraBaseChangeFlatness

section Plumbing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
variable (k' : Type w) [Field k'] [Algebra k k']

noncomputable abbrev φ : k' ⊗[k] ↥K →ₐ[k'] k' ⊗[k] H := Algebra.TensorProduct.map (AlgHom.id k' k') K.val

noncomputable abbrev K' : Subalgebra k' (k' ⊗[k] H) := (φ K k').range

theorem φ_tmul (c : k') (x : ↥K) : φ K k' (c ⊗ₜ[k] x) = c ⊗ₜ[k] (x : H) := by
  rw [Algebra.TensorProduct.map_tmul]; rfl

theorem tmul_mem (c : k') {y : H} (hy : y ∈ K) : c ⊗ₜ[k] y ∈ K' K k' :=
  ⟨c ⊗ₜ[k] ⟨y, hy⟩, φ_tmul K k' c ⟨y, hy⟩⟩

noncomputable def ι : ↥K →ₐ[k] ↥(K' K k') :=
  (((φ K k').rangeRestrict).restrictScalars k).comp Algebra.TensorProduct.includeRight

theorem ι_apply_coe (x : ↥K) : ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) = (1 : k') ⊗ₜ[k] (x : H) := by
  show φ K k' ((1 : k') ⊗ₜ[k] x) = _
  exact φ_tmul K k' 1 x

end Plumbing

end SubalgebraBaseChangeFlatness

set_option maxHeartbeats 16000000 in
open SubalgebraBaseChangeFlatness in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    (k' : Type w) [Field k'] [Algebra k k']
    (hff : Module.FaithfullyFlat
      ↥((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) (k' ⊗[k] H)) :
    Module.FaithfullyFlat ↥K H := by
  classical
  haveI := hff

  letI algKK' : Algebra ↥K ↥(K' K k') := (ι K k').toRingHom.toAlgebra
  have hsmulK' : ∀ (x : ↥K) (κ : ↥(K' K k')), x • κ = ι K k' x * κ := fun _ _ => rfl
  haveI towerk : IsScalarTower k ↥K ↥(K' K k') := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    apply Subtype.ext
    show algebraMap k (k' ⊗[k] H) c = ((ι K k' (algebraMap k ↥K c) : ↥(K' K k')) : k' ⊗[k] H)
    rw [ι_apply_coe, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

  let g : ↥K →ₗ[↥K] k' →ₗ[k] ↥(K' K k') :=
    LinearMap.mk₂' ↥K k (fun x c => ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩)
      (fun x y c => Subtype.ext (by
        show c ⊗ₜ[k] ((x + y : ↥K) : H) = c ⊗ₜ[k] (x : H) + c ⊗ₜ[k] (y : H)
        rw [Subalgebra.coe_add, TensorProduct.tmul_add]))
      (fun y x c => Subtype.ext (by
        show c ⊗ₜ[k] ((y • x : ↥K) : H) = ((ι K k' y * ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩ : ↥(K' K k')) : k' ⊗[k] H)
        rw [Subalgebra.coe_mul, ι_apply_coe, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul,
          Subalgebra.coe_mul]))
      (fun x c₁ c₂ => Subtype.ext (by
        show (c₁ + c₂) ⊗ₜ[k] (x : H) = c₁ ⊗ₜ[k] (x : H) + c₂ ⊗ₜ[k] (x : H)
        rw [TensorProduct.add_tmul]))
      (fun a x c => Subtype.ext (by
        show (a • c) ⊗ₜ[k] (x : H) = a • (c ⊗ₜ[k] (x : H))
        rw [TensorProduct.smul_tmul']))
  let f : ↥K ⊗[k] k' →ₗ[↥K] ↥(K' K k') := TensorProduct.AlgebraTensorModule.lift g
  have hf : ∀ (x : ↥K) (c : k'), f (x ⊗ₜ[k] c) = ⟨c ⊗ₜ[k] (x : H), tmul_mem K k' c x.2⟩ := fun x c => by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
  have hfsurj : Function.Surjective f := by
    have key : ∀ t : k' ⊗[k] ↥K, ∃ s, f s = ⟨φ K k' t, t, rfl⟩ := by
      intro t
      induction t with
      | zero => exact ⟨0, by rw [map_zero]; exact Subtype.ext (show ((0 : ↥(K' K k')) : k' ⊗[k] H) = φ K k' 0 by rw [map_zero]; rfl)⟩
      | tmul c x => exact ⟨x ⊗ₜ[k] c, by rw [hf]; exact Subtype.ext (φ_tmul K k' c x).symm⟩
      | add t₁ t₂ h₁ h₂ =>
          obtain ⟨s₁, hs₁⟩ := h₁
          obtain ⟨s₂, hs₂⟩ := h₂
          exact ⟨s₁ + s₂, by
            rw [map_add, hs₁, hs₂]
            exact Subtype.ext (show φ K k' t₁ + φ K k' t₂ = φ K k' (t₁ + t₂) by rw [map_add])⟩
    rintro ⟨y, t, rfl⟩
    obtain ⟨s, hs⟩ := key t
    exact ⟨s, hs⟩
  have hfval : ∀ s, ((f s : ↥(K' K k')) : k' ⊗[k] H)
      = (K.val.toLinearMap.lTensor k') (TensorProduct.comm k ↥K k' s) := by
    intro s
    induction s with
    | zero => simp
    | add x y hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add, map_add]
    | tmul x c => rw [hf, TensorProduct.comm_tmul, LinearMap.lTensor_tmul]; rfl
  have hfinj : Function.Injective f := by
    intro s₁ s₂ h
    have h' : ((f s₁ : ↥(K' K k')) : k' ⊗[k] H) = f s₂ := congrArg Subtype.val h
    rw [hfval, hfval] at h'
    exact (TensorProduct.comm k ↥K k').injective
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h')
  let e : ↥K ⊗[k] k' ≃ₗ[↥K] ↥(K' K k') := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  haveI : Module.FaithfullyFlat ↥K ↥(K' K k') := Module.FaithfullyFlat.of_linearEquiv ↥K (↥K ⊗[k] k') e.symm

  letI modKH' : Module ↥K (k' ⊗[k] H) := Module.compHom (k' ⊗[k] H) (ι K k').toRingHom
  have hsmulH' : ∀ (x : ↥K) (z : k' ⊗[k] H), x • z = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * z := fun _ _ => rfl
  haveI : IsScalarTower ↥K ↥(K' K k') (k' ⊗[k] H) :=
    ⟨fun x κ z => by
      show (((ι K k' x * κ : ↥(K' K k')) : k' ⊗[k] H)) * z = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * ((κ : k' ⊗[k] H) * z)
      rw [Subalgebra.coe_mul, mul_assoc]⟩
  let g' : ↥(K' K k') →ₗ[↥(K' K k')] H →ₗ[↥K] (k' ⊗[k] H) :=
    LinearMap.mk₂' ↥(K' K k') ↥K (fun κ h => (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] h))
      (fun κ₁ κ₂ h => by rw [Subalgebra.coe_add, add_mul])
      (fun κ' κ h => by
        show ((κ' * κ : ↥(K' K k')) : k' ⊗[k] H) * _ = (κ' : k' ⊗[k] H) * ((κ : k' ⊗[k] H) * _)
        rw [Subalgebra.coe_mul, mul_assoc])
      (fun κ h₁ h₂ => by rw [TensorProduct.tmul_add, mul_add])
      (fun x κ h => by
        show (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] ((x : H) * h)) = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * ((κ : k' ⊗[k] H) * _)
        rw [ι_apply_coe, ← mul_one (1 : k'), ← Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        ring)
  let Φ₀ : ↥(K' K k') ⊗[↥K] H →ₗ[↥(K' K k')] (k' ⊗[k] H) := TensorProduct.AlgebraTensorModule.lift g'
  have hΦ₀ : ∀ (κ : ↥(K' K k')) (h : H), Φ₀ (κ ⊗ₜ[↥K] h) = (κ : k' ⊗[k] H) * ((1 : k') ⊗ₜ[k] h) := fun κ h => by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
  have hΦ₀surj : Function.Surjective Φ₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro z -
    induction z with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul c h =>
        refine ⟨(⟨c ⊗ₜ[k] (1 : H), tmul_mem K k' c K.one_mem⟩ : ↥(K' K k')) ⊗ₜ[↥K] h, ?_⟩
        rw [hΦ₀]
        show (c ⊗ₜ[k] (1 : H)) * ((1 : k') ⊗ₜ[k] h) = c ⊗ₜ[k] h
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

  let cK : k' → ↥(K' K k') := fun c => ⟨c ⊗ₜ[k] (1 : H), tmul_mem K k' c K.one_mem⟩
  have cK_zero_eq_one : cK 0 = 0 := Subtype.ext (TensorProduct.zero_tmul _ (1 : H))
  have cK_add_eq_mul : ∀ c₁ c₂, cK (c₁ + c₂) = cK c₁ + cK c₂ := fun c₁ c₂ => Subtype.ext (TensorProduct.add_tmul c₁ c₂ (1 : H))
  let ψ₂ : k' →+ H →+ (↥(K' K k') ⊗[↥K] H) :=
    { toFun := fun c => (TensorProduct.mk ↥K ↥(K' K k') H (cK c)).toAddMonoidHom
      map_zero' := by
        ext h
        show cK 0 ⊗ₜ[↥K] h = 0
        rw [cK_zero_eq_one, TensorProduct.zero_tmul]
      map_add' := fun c₁ c₂ => by
        ext h
        show cK (c₁ + c₂) ⊗ₜ[↥K] h = cK c₁ ⊗ₜ[↥K] h + cK c₂ ⊗ₜ[↥K] h
        rw [cK_add_eq_mul, TensorProduct.add_tmul] }
  have cK_smul : ∀ (a : k) (c : k'), (algebraMap k ↥K a) • cK c = cK (a • c) := by
    intro a c
    apply Subtype.ext
    show ((ι K k' (algebraMap k ↥K a) : ↥(K' K k')) : k' ⊗[k] H) * (c ⊗ₜ[k] (1 : H)) = (a • c) ⊗ₜ[k] (1 : H)
    rw [TensorProduct.smul_tmul, ι_apply_coe, Subalgebra.coe_algebraMap, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.algebraMap_eq_smul_one]
  let Ψ : k' ⊗[k] H →+ (↥(K' K k') ⊗[↥K] H) := TensorProduct.liftAddHom ψ₂ (fun a c h => by
    show cK (a • c) ⊗ₜ[↥K] h = cK c ⊗ₜ[↥K] (a • h)
    have e1 : ((algebraMap k ↥K a) • cK c) ⊗ₜ[↥K] h = cK c ⊗ₜ[↥K] ((algebraMap k ↥K a) • h) :=
      TensorProduct.smul_tmul _ _ _
    have e2 : (algebraMap k ↥K a) • h = a • h := algebraMap_smul (↥K) a h
    rw [← e2, ← e1, cK_smul])
  have hΨ : ∀ (c : k') (h : H), Ψ (c ⊗ₜ[k] h) = cK c ⊗ₜ[↥K] h := fun c h =>
    TensorProduct.liftAddHom_tmul _ _ _ _
  have hL : ∀ (t : k' ⊗[k] ↥K) (h : H),
      Ψ (φ K k' t * ((1 : k') ⊗ₜ[k] h)) = (⟨φ K k' t, t, rfl⟩ : ↥(K' K k')) ⊗ₜ[↥K] h := by
    intro t h
    induction t with
    | zero =>
        have h0 : (⟨φ K k' 0, (0 : k' ⊗[k] ↥K), rfl⟩ : ↥(K' K k')) = 0 := Subtype.ext (map_zero _)
        rw [h0, TensorProduct.zero_tmul, map_zero, zero_mul, map_zero]
    | tmul c x =>
        have h1 : (⟨φ K k' (c ⊗ₜ[k] x), c ⊗ₜ[k] x, rfl⟩ : ↥(K' K k')) = x • cK c := by
          apply Subtype.ext
          show φ K k' (c ⊗ₜ[k] x) = ((ι K k' x : ↥(K' K k')) : k' ⊗[k] H) * (c ⊗ₜ[k] (1 : H))
          rw [φ_tmul, ι_apply_coe, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [h1, φ_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hΨ, TensorProduct.smul_tmul]
        rfl
    | add t₁ t₂ h₁ h₂ =>
        have h2 : (⟨φ K k' (t₁ + t₂), t₁ + t₂, rfl⟩ : ↥(K' K k'))
            = ⟨φ K k' t₁, t₁, rfl⟩ + ⟨φ K k' t₂, t₂, rfl⟩ := Subtype.ext (map_add _ _ _)
        rw [h2, TensorProduct.add_tmul, map_add, add_mul, map_add, h₁, h₂]
  have hΨΦ : ∀ w, Ψ (Φ₀ w) = w := by
    intro w
    induction w with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul κ h =>
        obtain ⟨t, ht⟩ := κ.2
        have hκ : κ = ⟨φ K k' t, t, rfl⟩ := Subtype.ext ht.symm
        rw [hκ, hΦ₀]
        exact hL t h
  have hΦ₀inj : Function.Injective Φ₀ := fun w₁ w₂ h => by
    rw [← hΨΦ w₁, ← hΨΦ w₂, h]
  let Φ : ↥(K' K k') ⊗[↥K] H ≃ₗ[↥(K' K k')] (k' ⊗[k] H) := LinearEquiv.ofBijective Φ₀ ⟨hΦ₀inj, hΦ₀surj⟩
  haveI : Module.FaithfullyFlat ↥(K' K k') (↥(K' K k') ⊗[↥K] H) :=
    Module.FaithfullyFlat.of_linearEquiv ↥(K' K k') (k' ⊗[k] H) Φ

  exact faithfullyFlat_of_faithfullyFlat_baseChange ↥K ↥(K' K k') H
end S_Subalgebra_faithfullyFlat_of_faithfullyFlat_range_baseChange
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    (k' : Type w) [Field k'] [Algebra k k']
    (hff : Module.FaithfullyFlat
      ↥((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) (k' ⊗[k] H)) :
    Module.FaithfullyFlat ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_Subalgebra_faithfullyFlat_of_faithfullyFlat_range_baseChange.solution
end
section
namespace FermatProofs.S_Subalgebra_faithfullyFlat_of_directed_of_forall_faithfullyFlat

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct

universe u v w

set_option maxHeartbeats 4000000 in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    {ι : Type w} [Nonempty ι] (F : ι → Subalgebra k H) (hdir : Directed (· ≤ ·) F)
    (hle : ∀ i, F i ≤ K) (hcov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (hff : ∀ i, Module.FaithfullyFlat ↥(F i) H) :
    Module.FaithfullyFlat ↥K H := by
  classical

  have hfin : ∀ (n : ℕ) (g : Fin n → ↥K), ∃ i, ∀ a, ((g a : ↥K) : H) ∈ F i := by
    intro n g
    choose j hj using fun a => hcov _ (g a).2
    obtain ⟨i, hi⟩ := hdir.finset_le (Finset.univ.image j)
    exact ⟨i, fun a => hi (j a) (Finset.mem_image_of_mem j (Finset.mem_univ a)) (hj a)⟩
  have hfin' : ∀ {α : Type _} [Fintype α] (g : α → ↥K), ∃ i, ∀ a, ((g a : ↥K) : H) ∈ F i := by
    intro α _ g
    obtain ⟨i, hi⟩ := hfin _ (g ∘ (Fintype.equivFin α).symm)
    exact ⟨i, fun a => by simpa using hi (Fintype.equivFin α a)⟩
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨?_, ?_⟩
  ·
    rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
    intro I hI
    obtain ⟨S, hS⟩ := hI
    let g : ↥S → ↥K := fun s => s.1
    have hgI : ∀ s : ↥S, g s ∈ I := fun s => hS ▸ Ideal.subset_span s.2
    obtain ⟨i, hi⟩ := hfin' g
    haveI := hff i

    have hsurj : ∀ z : ↥I ⊗[↥K] H, ∃ h : ↥S → H, z = ∑ s, (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul m h =>
          have hm : (m : ↥K) ∈ Submodule.span ↥K (Set.range g) := by
            have hr : Set.range g = (↑S : Set ↥K) := by
              ext x; constructor
              · rintro ⟨s, rfl⟩; exact s.2
              · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
            rw [hr]
            show (m : ↥K) ∈ Ideal.span (↑S : Set ↥K)
            rw [hS]; exact m.2
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥K).mp hm
          refine ⟨fun s => c s • h, ?_⟩
          have hm' : m = ∑ s, c s • (⟨g s, hgI s⟩ : ↥I) := by
            apply Subtype.ext
            rw [← hc]
            simp
          rw [hm', TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun s _ => by rw [TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ =>
          obtain ⟨f₁, rfl⟩ := h₁
          obtain ⟨f₂, rfl⟩ := h₂
          refine ⟨f₁ + f₂, ?_⟩
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [Pi.add_apply, TensorProduct.tmul_add]
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨h, rfl⟩ := hsurj z

    have hrel : ∑ s, ((g s : ↥K) : H) * h s = 0 := by
      rw [map_sum] at hz
      simp [TensorProduct.lift.tmul] at hz
      exact hz

    let g' : ↥S → ↥(F i) := fun s => ⟨(g s : H), hi s⟩
    let J : Ideal ↥(F i) := Ideal.span (Set.range g')
    have hJ : J.FG := ⟨Finset.univ.image g', by simp [J]⟩
    have hinjJ := Module.Flat.iff_lift_lsmul_comp_subtype_injective.mp
      (inferInstance : Module.Flat ↥(F i) H) hJ
    let z' : ↥J ⊗[↥(F i)] H := ∑ s, (⟨g' s, Ideal.subset_span ⟨s, rfl⟩⟩ : ↥J) ⊗ₜ[↥(F i)] h s
    have hz' : z' = 0 := by
      apply hinjJ
      rw [map_zero, map_sum]
      simp [TensorProduct.lift.tmul] at hrel
      exact hrel

    have hJI : ∀ j : ↥(F i), j ∈ J → (Subalgebra.inclusion (hle i) j) ∈ I := by
      intro j hj
      induction hj using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨s, rfl⟩ := hx
          have : Subalgebra.inclusion (hle i) (g' s) = g s := Subtype.ext rfl
          rw [this]; exact hgI s
      | zero => rw [map_zero]; exact I.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact I.add_mem hx hy
      | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hx

    let θ₀ : ↥J →+ H →+ ↥I ⊗[↥K] H :=
      { toFun := fun j =>
          { toFun := fun x => (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), hJI _ j.2⟩ : ↥I) ⊗ₜ[↥K] x
            map_zero' := by simp
            map_add' := fun x y => by simp [TensorProduct.tmul_add] }
        map_zero' := by
          ext x
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
          have : (⟨Subalgebra.inclusion (hle i) ((0 : ↥J) : ↥(F i)), hJI _ (0 : ↥J).2⟩ : ↥I) = 0 :=
            Subtype.ext (map_zero _)
          rw [this, TensorProduct.zero_tmul]
        map_add' := fun j j' => by
          ext x
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, ← TensorProduct.add_tmul]
          congr 1 }
    let θ : ↥J ⊗[↥(F i)] H →+ ↥I ⊗[↥K] H := TensorProduct.liftAddHom θ₀ (by
      intro r j x
      show (⟨Subalgebra.inclusion (hle i) ((r • j : ↥J) : ↥(F i)), _⟩ : ↥I) ⊗ₜ[↥K] x
        = (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), _⟩ : ↥I) ⊗ₜ[↥K] (r • x)
      have e1 : (⟨Subalgebra.inclusion (hle i) ((r • j : ↥J) : ↥(F i)), hJI _ (r • j).2⟩ : ↥I)
          = (Subalgebra.inclusion (hle i) r) • (⟨Subalgebra.inclusion (hle i) (j : ↥(F i)), hJI _ j.2⟩ : ↥I) := by
        apply Subtype.ext
        show Subalgebra.inclusion (hle i) (r * (j : ↥(F i))) = Subalgebra.inclusion (hle i) r * _
        exact map_mul _ _ _
      rw [e1, TensorProduct.smul_tmul]
      rfl)
    have hθ : ∀ s, θ ((⟨g' s, Ideal.subset_span ⟨s, rfl⟩⟩ : ↥J) ⊗ₜ[↥(F i)] h s)
        = (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s := by
      intro s
      rw [TensorProduct.liftAddHom_tmul]
      show (⟨Subalgebra.inclusion (hle i) (g' s), _⟩ : ↥I) ⊗ₜ[↥K] h s = _
      congr 1
    calc (∑ s, (⟨g s, hgI s⟩ : ↥I) ⊗ₜ[↥K] h s) = θ z' := by
          rw [map_sum]; exact Finset.sum_congr rfl fun s _ => (hθ s).symm
      _ = 0 := by rw [hz', map_zero]
  ·
    intro I hI1
    have h1 : (1 : H) ∈ I.map (algebraMap ↥K H) := by
      have : (1 : H) ∈ I • (⊤ : Submodule ↥K H) := by rw [hI1]; exact Submodule.mem_top
      rw [Ideal.smul_top_eq_map] at this
      exact this

    obtain ⟨n, x, m₀, hsum⟩ := Submodule.mem_span_set'.mp h1
    have hm₀ : ∀ t, ∃ m ∈ I, (m₀ t : H) = algebraMap ↥K H m := fun t => by
      obtain ⟨m, hm, hmt⟩ := (m₀ t).2
      exact ⟨m, hm, hmt.symm⟩
    choose m hmI hm using hm₀
    obtain ⟨i, hi⟩ := hfin n m
    haveI := hff i
    let m' : Fin n → ↥(F i) := fun t => ⟨(m t : H), hi t⟩
    let J : Ideal ↥(F i) := Ideal.span (Set.range m')

    have hJ1 : J • (⊤ : Submodule ↥(F i) H) = ⊤ := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, Ideal.eq_top_iff_one, ← hsum]
      refine Ideal.sum_mem _ fun t _ => ?_
      rw [smul_eq_mul]
      refine Ideal.mul_mem_left _ _ ?_
      rw [hm t]
      have : algebraMap ↥K H (m t) = algebraMap ↥(F i) H (m' t) := rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, rfl⟩)
    have hJ : J = ⊤ := ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mp (hff i)).2 J hJ1

    have h1J : (1 : ↥(F i)) ∈ J := by rw [hJ]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1J
    rw [Ideal.eq_top_iff_one]
    have : (1 : ↥K) = ∑ t, Subalgebra.inclusion (hle i) (c t) * m t := by
      apply Subtype.ext
      have := congrArg (fun y : ↥(F i) => (y : H)) hc
      simp only [Subalgebra.coe_one] at this
      rw [Subalgebra.coe_one, ← this]
      simp [m']
    rw [this]
    exact I.sum_mem fun t _ => I.mul_mem_left _ (hmI t)
end S_Subalgebra_faithfullyFlat_of_directed_of_forall_faithfullyFlat
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat
    {k : Type u} [Field k] {H : Type v} [CommRing H] [Algebra k H] (K : Subalgebra k H)
    {ι : Type w} [Nonempty ι] (F : ι → Subalgebra k H) (hdir : Directed (· ≤ ·) F)
    (hle : ∀ i, F i ≤ K) (hcov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (hff : ∀ i, Module.FaithfullyFlat ↥(F i) H) :
    Module.FaithfullyFlat ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_Subalgebra_faithfullyFlat_of_directed_of_forall_faithfullyFlat.solution
end
section
namespace FermatProofs.S_Coalgebra_exists_finiteDimensional_le_comul_mem_span

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace FiniteDimensionalSubcoalgebra

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

noncomputable def cR (ψ : Module.Dual k C) : C ⊗[k] C →ₗ[k] C :=
  (TensorProduct.rid k C).toLinearMap ∘ₗ LinearMap.lTensor C ψ

@[scoped simp] theorem cR_tmul (ψ : Module.Dual k C) (a b : C) : cR ψ (a ⊗ₜ[k] b) = ψ b • a := by
  simp [cR]

noncomputable def cL (φ : Module.Dual k C) : C ⊗[k] C →ₗ[k] C :=
  (TensorProduct.lid k C).toLinearMap ∘ₗ LinearMap.rTensor C φ

@[scoped simp] theorem cL_tmul (φ : Module.Dual k C) (a b : C) : cL φ (a ⊗ₜ[k] b) = φ a • b := by
  simp [cL]

theorem lTensor_contractRight_assoc (ψ : Module.Dual k C) (z : C ⊗[k] C) (r : C) :
    LinearMap.lTensor C (cR ψ) (TensorProduct.assoc k C C C (z ⊗ₜ[k] r)) = ψ r • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, smul_add]

theorem rTensor_cL_assoc_symm (φ : Module.Dual k C) (p : C) (z : C ⊗[k] C) :
    LinearMap.rTensor C (cL φ) ((TensorProduct.assoc k C C C).symm (p ⊗ₜ[k] z)) = φ p • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul q r => simp [TensorProduct.smul_tmul']
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]

theorem exists_dual_family {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → C) (he : LinearIndependent k e) :
    ∃ ψ : ι → Module.Dual k C, ∀ i j, ψ i (e j) = if i = j then 1 else 0 := by
  classical
  let b := Module.Basis.span he
  have hb : ∀ j, (b j : C) = e j := fun j => congrArg Subtype.val (Module.Basis.span_apply he j)

  have hext : ∀ i, ∃ g : C →ₗ[k] k, g ∘ₗ (Submodule.span k (Set.range e)).subtype = b.coord i := fun i =>
    LinearMap.exists_extend (b.coord i)
  choose ψ hψ using hext
  refine ⟨ψ, fun i j => ?_⟩
  have : ψ i (b j : C) = b.coord i (b j) := by
    rw [← hψ i]; rfl
  rw [← hb, this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

theorem eq_sum_contractRight_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → C) (ψ : ι → Module.Dual k C)
    (hψ : ∀ i j, ψ i (e j) = if i = j then 1 else 0)
    (A : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ Submodule.span k (Set.range e), s = a ⊗ₜ[k] b}) :
    t = ∑ l, cR (ψ l) t ⊗ₜ[k] e l := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, -, b, hb, rfl⟩ := hs

      have hbexp : b = ∑ l, ψ l b • e l := by
        induction hb using Submodule.span_induction with
        | mem c hc =>
            obtain ⟨j, rfl⟩ := hc
            rw [Finset.sum_eq_single j]
            · rw [hψ, if_pos rfl, one_smul]
            · intro l _ hlj; rw [hψ, if_neg hlj, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
        | zero => simp
        | add c d _ _ hc hd =>
            conv_lhs => rw [hc, hd]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_add, add_smul]
        | smul r c _ hc =>
            conv_lhs => rw [hc]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, smul_eq_mul, mul_smul]
      conv_lhs => rw [hbexp]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [cR_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | zero => simp
  | add s t _ _ hs ht =>
      conv_lhs => rw [hs, ht]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_add, TensorProduct.add_tmul]
  | smul r s _ hs =>
      conv_lhs => rw [hs]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, TensorProduct.smul_tmul']

theorem eq_sum_tmul_cL {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → C) (φ : ι → Module.Dual k C)
    (hφ : ∀ i j, φ i (u j) = if i = j then 1 else 0)
    (B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ Submodule.span k (Set.range u), ∃ b ∈ B, s = a ⊗ₜ[k] b}) :
    t = ∑ j, u j ⊗ₜ[k] cL (φ j) t := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, ha, b, -, rfl⟩ := hs
      have haexp : a = ∑ j, φ j a • u j := by
        induction ha using Submodule.span_induction with
        | mem c hc =>
            obtain ⟨j, rfl⟩ := hc
            rw [Finset.sum_eq_single j]
            · rw [hφ, if_pos rfl, one_smul]
            · intro l _ hlj; rw [hφ, if_neg hlj, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
        | zero => simp
        | add c d _ _ hc hd =>
            conv_lhs => rw [hc, hd]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_add, add_smul]
        | smul r c _ hc =>
            conv_lhs => rw [hc]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_smul, smul_eq_mul, mul_smul]
      conv_lhs => rw [haexp]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cL_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | zero => simp
  | add s t _ _ hs ht =>
      conv_lhs => rw [hs, ht]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_add, TensorProduct.tmul_add]
  | smul r s _ hs =>
      conv_lhs => rw [hs]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, TensorProduct.tmul_smul]

theorem contractRight_mem_of_mem_span_tmul (ψ : Module.Dual k C) (A B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}) : cR ψ t ∈ A := by
  induction ht using Submodule.span_induction with
  | mem s hs => obtain ⟨a, ha, b, -, rfl⟩ := hs; rw [cR_tmul]; exact A.smul_mem _ ha
  | zero => simp
  | add s t _ _ hs ht => rw [map_add]; exact A.add_mem hs ht
  | smul r s _ hs => rw [map_smul]; exact A.smul_mem _ hs

theorem cL_mem (φ : Module.Dual k C) (A B : Submodule k C) (t : C ⊗[k] C)
    (ht : t ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}) : cL φ t ∈ B := by
  induction ht using Submodule.span_induction with
  | mem s hs => obtain ⟨a, -, b, hb, rfl⟩ := hs; rw [cL_tmul]; exact B.smul_mem _ hb
  | zero => simp
  | add s t _ _ hs ht => rw [map_add]; exact B.add_mem hs ht
  | smul r s _ hs => rw [map_smul]; exact B.smul_mem _ hs

theorem span_tmul_mono {A A' B B' : Submodule k C} (hA : A ≤ A') (hB : B ≤ B') :
    Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b}
      ≤ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A', ∃ b ∈ B', s = a ⊗ₜ[k] b} :=
  Submodule.span_mono fun s ⟨a, ha, b, hb, hs⟩ => ⟨a, hA ha, b, hB hb, hs⟩

theorem tmul_mem_span {A B : Submodule k C} {a b : C} (ha : a ∈ A) (hb : b ∈ B) :
    a ⊗ₜ[k] b ∈ Submodule.span k {s : C ⊗[k] C | ∃ a ∈ A, ∃ b ∈ B, s = a ⊗ₜ[k] b} :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

end FiniteDimensionalSubcoalgebra
p2m_reactivate "FermatProofs.S_Coalgebra_exists_finiteDimensional_le_comul_mem_span.FiniteDimensionalSubcoalgebra"

open FiniteDimensionalSubcoalgebra in
theorem solution
    {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (K : Submodule k C)
    (hK : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (x : C) (hx : x ∈ K) :
    ∃ D : Submodule k C, D ≤ K ∧ FiniteDimensional k ↥D ∧ x ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈
        Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b} := by
  classical
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp (hK x hx)
  choose a ha b hb hab using (fun i => (g i).2)

  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent k (Set.range b)
  have ht_fin : t.Finite := (Set.finite_range b).subset ht_sub
  haveI : Fintype ↥t := ht_fin.fintype
  let e : ↥t → C := Subtype.val
  obtain ⟨ψ, hψ⟩ := exists_dual_family e ht_li
  have hrange_e : Set.range e = t := Subtype.range_coe
  have hb_mem : ∀ i, b i ∈ Submodule.span k (Set.range e) := fun i => by
    rw [hrange_e, ht_span]; exact Submodule.subset_span ⟨i, rfl⟩
  have he_mem_K : ∀ l, e l ∈ K := fun l => by
    have : e l ∈ Submodule.span k (Set.range b) := by
      rw [← ht_span]; exact Submodule.subset_span (hrange_e ▸ ⟨l, rfl⟩)
    exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)) this
  have hΔx : Coalgebra.comul (R := k) x ∈
      Submodule.span k {s : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ Submodule.span k (Set.range e), s = a ⊗ₜ[k] b} := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [hab i]
    exact tmul_mem_span (ha i) (hb_mem i)

  let a' : ↥t → C := fun l => cR (ψ l) (Coalgebra.comul (R := k) x)
  have ha'K : ∀ l, a' l ∈ K := fun l => contractRight_mem_of_mem_span_tmul (ψ l) K _ _ hΔx
  have hdag : Coalgebra.comul (R := k) x = ∑ l, a' l ⊗ₜ[k] e l := eq_sum_contractRight_tmul e ψ hψ K _ hΔx

  have hx_eq : x = ∑ l, Coalgebra.counit (R := k) (e l) • a' l := by
    have h1 : (TensorProduct.rid k C) (LinearMap.lTensor C (Coalgebra.counit (R := k) (A := C))
        (Coalgebra.comul (R := k) x)) = x := by
      rw [Coalgebra.lTensor_counit_comul]; simp
    rw [hdag, map_sum, map_sum] at h1
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
    exact h1.symm

  have hΔe : ∀ l, Coalgebra.comul (R := k) (e l) ∈
      Submodule.span k {s : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, s = a ⊗ₜ[k] b} := fun l => hK _ (he_mem_K l)
  let w : ↥t → ↥t → C := fun l m => cR (ψ m) (Coalgebra.comul (R := k) (e l))
  have hwK : ∀ l m, w l m ∈ K := fun l m => contractRight_mem_of_mem_span_tmul _ K K _ (hΔe l)
  have hΔa' : ∀ m, Coalgebra.comul (R := k) (a' m) = ∑ l, a' l ⊗ₜ[k] w l m := by
    intro m
    have hco := Coalgebra.coassoc_apply (R := k) x
    have h2 := congrArg (LinearMap.lTensor C (cR (ψ m))) hco
    rw [hdag] at h2
    simp only [map_sum] at h2
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, lTensor_contractRight_assoc, hψ, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
    exact h2
  let N : Submodule k C := Submodule.span k (Set.range a')
  have hNK : N ≤ K := Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact ha'K l)
  have hxN : x ∈ N := by
    rw [hx_eq]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hΔN : ∀ y ∈ N, Coalgebra.comul (R := k) y ∈
      Submodule.span k {s : C ⊗[k] C | ∃ a ∈ N, ∃ b ∈ K, s = a ⊗ₜ[k] b} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨m, rfl⟩ := hz
        rw [hΔa' m]
        exact Submodule.sum_mem _ fun l _ => tmul_mem_span (Submodule.subset_span ⟨l, rfl⟩) (hwK l m)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

  obtain ⟨t', ht'_sub, ht'_span, ht'_li⟩ := exists_linearIndependent k (Set.range a')
  haveI : Fintype ↥t' := ((Set.finite_range a').subset ht'_sub).fintype
  let u : ↥t' → C := Subtype.val
  obtain ⟨φ, hφ⟩ := exists_dual_family u ht'_li
  have hspan_u : Submodule.span k (Set.range u) = N := by
    show Submodule.span k (Set.range (Subtype.val : ↥t' → C)) = N
    rw [Subtype.range_coe]; exact ht'_span
  have hu_N : ∀ j, u j ∈ N := fun j => by rw [← hspan_u]; exact Submodule.subset_span ⟨j, rfl⟩
  let v : ↥t' → ↥t' → C := fun j m => cL (φ j) (Coalgebra.comul (R := k) (u m))
  have hvK : ∀ j m, v j m ∈ K := fun j m => cL_mem _ N K _ (hΔN _ (hu_N m))
  have hddag : ∀ m, Coalgebra.comul (R := k) (u m) = ∑ j, u j ⊗ₜ[k] v j m := by
    intro m
    apply eq_sum_tmul_cL u φ hφ K
    rw [hspan_u]
    exact hΔN _ (hu_N m)

  let D : Submodule k C := Submodule.span k (Set.range fun jm : ↥t' × ↥t' => v jm.1 jm.2)
  have hvD : ∀ j m, v j m ∈ D := fun j m => Submodule.subset_span ⟨(j, m), rfl⟩
  have hu_eq : ∀ m, u m = ∑ j, Coalgebra.counit (R := k) (u j) • v j m := by
    intro m
    have h1 : (TensorProduct.lid k C) (LinearMap.rTensor C (Coalgebra.counit (R := k) (A := C))
        (Coalgebra.comul (R := k) (u m))) = u m := by
      rw [Coalgebra.rTensor_counit_comul]; simp
    rw [hddag, map_sum, map_sum] at h1
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
    exact h1.symm
  have huD : ∀ m, u m ∈ D := fun m => by
    rw [hu_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvD j m)
  have hND : N ≤ D := by
    rw [← hspan_u]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact huD j)
  have hΔv : ∀ l m, Coalgebra.comul (R := k) (v l m) = ∑ j, v l j ⊗ₜ[k] v j m := by
    intro l m
    have hco := Coalgebra.coassoc_apply (R := k) (u m)
    have h2 : LinearMap.rTensor C (cL (φ l))
        (LinearMap.rTensor C (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) (u m)))
        = ∑ j, v l j ⊗ₜ[k] v j m := by
      rw [hddag, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hddag j, map_sum]
      simp only [cL_tmul, hφ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h3 : LinearMap.rTensor C (cL (φ l)) ((TensorProduct.assoc k C C C).symm
        (LinearMap.lTensor C (Coalgebra.comul (R := k)) (Coalgebra.comul (R := k) (u m))))
        = Coalgebra.comul (R := k) (v l m) := by
      rw [hddag, map_sum, map_sum, map_sum]
      simp only [LinearMap.lTensor_tmul, rTensor_cL_assoc_symm, hφ, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hco, LinearEquiv.symm_apply_apply] at h3
    rw [← h3, h2]
  refine ⟨D, ?_, ?_, hND hxN, ?_⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨⟨j, m⟩, rfl⟩; exact hvK j m)
  · exact FiniteDimensional.span_of_finite k (Set.finite_range _)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨⟨l, m⟩, rfl⟩ := hz
        show Coalgebra.comul (R := k) (v l m) ∈ _
        rw [hΔv l m]
        exact Submodule.sum_mem _ fun j _ => tmul_mem_span (hvD l j) (hvD j m)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
end S_Coalgebra_exists_finiteDimensional_le_comul_mem_span
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v

theorem Coalgebra.exists_finiteDimensional_le_comul_mem_span
    {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (K : Submodule k C)
    (hK : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (x : C) (hx : x ∈ K) :
    ∃ D : Submodule k C, D ≤ K ∧ FiniteDimensional k ↥D ∧ x ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈
        Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b} := by p2m_exact_reverting @_root_.FermatProofs.S_Coalgebra_exists_finiteDimensional_le_comul_mem_span.solution
end
section
namespace FermatProofs.S_HopfAlgebra_exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace FinitelyGeneratedHopfSubalgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

def spanTmul (A B : Submodule k H) : Submodule k (H ⊗[k] H) :=
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ A, ∃ b ∈ B, t = a ⊗ₜ[k] b}

theorem spanTmul_def (A B : Submodule k H) :
    spanTmul A B = Submodule.span k {t : H ⊗[k] H | ∃ a ∈ A, ∃ b ∈ B, t = a ⊗ₜ[k] b} := rfl

theorem spanTmul_mono {A A' B B' : Submodule k H} (hA : A ≤ A') (hB : B ≤ B') : spanTmul A B ≤ spanTmul A' B' :=
  Submodule.span_mono fun s ⟨a, ha, b, hb, hs⟩ => ⟨a, hA ha, b, hB hb, hs⟩

theorem tmul_mem_spanTmul {A B : Submodule k H} {a b : H} (ha : a ∈ A) (hb : b ∈ B) : a ⊗ₜ[k] b ∈ spanTmul A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem map_comm_mem_spanTmul (A B : Submodule k H) (t : H ⊗[k] H) (ht : t ∈ spanTmul A B) :
    TensorProduct.comm k H H (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) t)
      ∈ spanTmul (B.map (HopfAlgebra.antipode k (A := H))) (A.map (HopfAlgebra.antipode k (A := H))) := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul]
      exact tmul_mem_spanTmul (Submodule.mem_map_of_mem hb) (Submodule.mem_map_of_mem ha)
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht
  | smul r s _ hs => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hs

theorem mul_mem_spanTmul (A : Subalgebra k H) {x y : H ⊗[k] H}
    (hx : x ∈ spanTmul A.toSubmodule A.toSubmodule) (hy : y ∈ spanTmul A.toSubmodule A.toSubmodule) :
    x * y ∈ spanTmul A.toSubmodule A.toSubmodule := by
  induction hx using Submodule.span_induction generalizing y with
  | mem s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      induction hy using Submodule.span_induction with
      | mem t ht =>
          obtain ⟨a', ha', b', hb', rfl⟩ := ht
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact tmul_mem_spanTmul (A.mul_mem ha ha') (A.mul_mem hb hb')
      | zero => simp
      | add t t' _ _ ht ht' => rw [mul_add]; exact Submodule.add_mem _ ht ht'
      | smul r t _ ht => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ht
  | zero => simp
  | add s s' _ _ hs hs' => rw [add_mul]; exact Submodule.add_mem _ (hs hy) (hs' hy)
  | smul r s _ hs => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hs hy)

end FinitelyGeneratedHopfSubalgebra

open FinitelyGeneratedHopfSubalgebra in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (s : Finset H) (hs : (↑s : Set H) ⊆ K) :
    ∃ K₀ : Subalgebra k H, K₀ ≤ K ∧ K₀.FG ∧ (↑s : Set H) ⊆ K₀ ∧
      (∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K₀, ∃ b ∈ K₀, t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀) := by
  classical

  have hK' : ∀ x ∈ K.toSubmodule, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K.toSubmodule, ∃ b ∈ K.toSubmodule, t = a ⊗ₜ[k] b} := hΔ
  have hloc : ∀ x : ↥s, ∃ D : Submodule k H, D ≤ K.toSubmodule ∧ FiniteDimensional k ↥D ∧ (x : H) ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈ spanTmul D D :=
    fun x => Coalgebra.exists_finiteDimensional_le_comul_mem_span K.toSubmodule hK' x (hs x.2)
  choose Dx hDxK hDxfin hxDx hΔDx using hloc

  let D : Submodule k H := ⨆ x : ↥s, Dx x
  have hDK : D ≤ K.toSubmodule := iSup_le hDxK
  haveI : FiniteDimensional k ↥D := Submodule.finiteDimensional_iSup _
  have hsD : ∀ x ∈ s, x ∈ D := fun x hx => (le_iSup Dx ⟨x, hx⟩) (hxDx ⟨x, hx⟩)
  have hΔD : ∀ y ∈ D, Coalgebra.comul (R := k) y ∈ spanTmul D D := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem x y hy => exact spanTmul_mono (le_iSup Dx x) (le_iSup Dx x) (hΔDx x y hy)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz

  let SD : Submodule k H := D.map (HopfAlgebra.antipode k (A := H))
  let D' : Submodule k H := D ⊔ SD
  have hD'K : D' ≤ K.toSubmodule := by
    refine sup_le hDK ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hS z (hDK hz)
  haveI : FiniteDimensional k ↥D' := Submodule.finiteDimensional_sup D SD
  have hΔSD : ∀ y ∈ SD, Coalgebra.comul (R := k) y ∈ spanTmul SD SD := by
    rintro _ ⟨z, hz, rfl⟩
    rw [HopfAlgebra.comul_antipode]
    exact map_comm_mem_spanTmul D D _ (hΔD z hz)
  have hΔD' : ∀ y ∈ D', Coalgebra.comul (R := k) y ∈ spanTmul D' D' := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.add_mem _ (spanTmul_mono le_sup_left le_sup_left (hΔD y₁ hy₁))
      (spanTmul_mono le_sup_right le_sup_right (hΔSD y₂ hy₂))
  have hSD' : ∀ y ∈ D', HopfAlgebra.antipode k y ∈ D' := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hy₁)) ?_
    obtain ⟨z, hz, rfl⟩ := hy₂
    rw [HopfAlgebra.antipode_antipode]
    exact Submodule.mem_sup_left hz

  obtain ⟨tfin, htfin⟩ := (Submodule.fg_iff_finiteDimensional D').mpr inferInstance
  let K₀ : Subalgebra k H := Algebra.adjoin k (D' : Set H)
  have hK₀t : K₀ = Algebra.adjoin k (↑tfin : Set H) := by
    show Algebra.adjoin k (D' : Set H) = _
    rw [← htfin, Algebra.adjoin_span]
  have hD'K₀ : (D' : Set H) ⊆ K₀ := Algebra.subset_adjoin

  have hΔK₀ : ∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈ spanTmul K₀.toSubmodule K₀.toSubmodule := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        exact spanTmul_mono (fun z hz => hD'K₀ hz) (fun z hz => hD'K₀ hz) (hΔD' y hy)
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one]
        exact Submodule.smul_mem _ _ (tmul_mem_spanTmul K₀.one_mem K₀.one_mem)
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | mul y z _ _ hy hz => rw [Bialgebra.comul_mul]; exact mul_mem_spanTmul K₀ hy hz

  have hSK₀ : ∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hD'K₀ (hSD' y hy)
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
        exact K₀.smul_mem K₀.one_mem r
    | add y z _ _ hy hz => rw [map_add]; exact K₀.add_mem hy hz
    | mul y z _ _ hy hz => rw [HopfAlgebra.antipode_mul]; exact K₀.mul_mem hz hy
  refine ⟨K₀, ?_, ⟨tfin, hK₀t.symm⟩, fun x hx => hD'K₀ (Submodule.mem_sup_left (hsD x hx)), hΔK₀, hSK₀⟩
  exact Algebra.adjoin_le fun y hy => hD'K hy
end S_HopfAlgebra_exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset
end FermatProofs
end
section
attribute [-instance] HopfAlgebra.HopfKerHopf.instHopfAlgebra HopfAlgebra.HopfKerHopf.instCoalgebra HopfAlgebra.HopfKerHopf.instIsCocomm HopfAlgebra.HopfKerHopf.instBialgebra
attribute [-simp] HopfAlgebra.HopfKerHopf.ι₂_comulK HopfAlgebra.HopfKerHopf.ι₃_tmul HopfAlgebra.HopfKerHopf.counitK_apply HopfAlgebra.HopfKerHopf.coe_antipodeK HopfAlgebra.HopfKerHopf.ι₂_tmul HopfAlgebra.HopfKerHopf.coe_antipode HopfAlgebra.HopfKerHopf.hopfKerVal_apply HopfAlgebra.HopfKerHopf.valL_apply HopfAlgebra.HopfKerHopf.ι₂_comul HopfAlgebra.canAlgHom_tmul HopfAlgebra.canMap_tmul

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (s : Finset H) (hs : (↑s : Set H) ⊆ K) :
    ∃ K₀ : Subalgebra k H, K₀ ≤ K ∧ K₀.FG ∧ (↑s : Set H) ⊆ K₀ ∧
      (∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K₀, ∃ b ∈ K₀, t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀) := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset.solution
end
section
namespace FermatProofs.S_HopfAlgebra_faithfullyFlat_of_flat_of_injective_of_isAlgClosed

set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace TakeuchiHopfFaithfulFlatness

variable {k : Type u} [Field k]

theorem isOpen_range_comap (K : Type v) [CommRing K] [Algebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [Algebra k H] [Algebra.FiniteType k H] [Algebra K H] [IsScalarTower k K H]
    [Module.Flat K H] : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap K H))) := by
  haveI : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  haveI : Algebra.FiniteType K H := Algebra.FiniteType.of_restrictScalars_finiteType k K H
  haveI : Algebra.FinitePresentation K H := (Algebra.FinitePresentation.of_finiteType (R := K) (A := H)).mp inferInstance
  haveI : Algebra.HasGoingDown K H := Algebra.HasGoingDown.of_flat
  exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := K) (S := H)).isOpen_range

theorem algHom_eq_of_ker_eq {A : Type*} [CommRing A] [Algebra k A] (z z' : A →ₐ[k] k)
    (h : RingHom.ker z = RingHom.ker z') : z = z' := by
  apply AlgHom.ext
  intro x
  have hx : x - algebraMap k A (z x) ∈ RingHom.ker z := by simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker, map_sub, AlgHom.commutes] at hx
  exact (sub_eq_zero.mp hx).symm

theorem exists_algHom_of_finiteType [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Nontrivial A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  haveI := hM
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  haveI : Algebra.FiniteType k (A ⧸ M) := inferInstance
  haveI : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  haveI : Algebra.IsIntegral k (A ⧸ M) := Algebra.IsIntegral.of_finite k (A ⧸ M)
  have hbij : Function.Bijective (algebraMap k (A ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : (A ⧸ M) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M)) hbij).symm
  exact ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k M)⟩

theorem mem_range_comap_iff_exists_lift [IsAlgClosed k] (K : Type v) [CommRing K] [Algebra k K]
    (H : Type w) [CommRing H] [Algebra k H] [Algebra.FiniteType k H] [Algebra K H] [IsScalarTower k K H]
    (z : K →ₐ[k] k) :
    (⟨RingHom.ker z.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum K) ∈
        Set.range (PrimeSpectrum.comap (algebraMap K H)) ↔
      ∃ y : H →ₐ[k] k, y.comp (IsScalarTower.toAlgHom k K H) = z := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    haveI := hM
    haveI : Nontrivial (H ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
    obtain ⟨y₀⟩ := exists_algHom_of_finiteType (k := k) (A := H ⧸ M)
    refine ⟨y₀.comp (Ideal.Quotient.mkₐ k M), ?_⟩
    have hzmax : (RingHom.ker z.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective z.toRingHom (fun c => ⟨algebraMap k K c, by simp⟩)
    symm
    apply algHom_eq_of_ker_eq
    apply hzmax.eq_of_le (RingHom.ker_ne_top _)
    intro x hx
    have hPx : (algebraMap K H x) ∈ P.asIdeal := by
      have := congrArg (fun Q : PrimeSpectrum K => x ∈ Q.asIdeal) hP
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, eq_iff_iff] at this
      exact this.mpr hx
    rw [RingHom.mem_ker]
    show y₀ (Ideal.Quotient.mk M (algebraMap K H x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hPM hPx), map_zero]
  · rintro ⟨y, rfl⟩
    refine ⟨⟨RingHom.ker y.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
    ext x
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]

theorem faithfullyFlat_of_range_eq_univ (K : Type v) [CommRing K] (H : Type w) [CommRing H] [Algebra K H]
    [Module.Flat K H] (h : Set.range (PrimeSpectrum.comap (algebraMap K H)) = Set.univ) :
    Module.FaithfullyFlat K H :=
  Module.FaithfullyFlat.of_comap_surjective (Set.range_eq_univ.mp h)

end TakeuchiHopfFaithfulFlatness

namespace TakeuchiHopfFaithfulFlatness

variable {k : Type u} [Field k]

section Points
variable (K : Type v) [CommRing K] [HopfAlgebra k K]

noncomputable def antipodeAlgHom : K →ₐ[k] K :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k (A := K)) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul, mul_comm])

theorem antipodeAlgHom_apply (a : K) : antipodeAlgHom (k := k) K a = HopfAlgebra.antipode k a := rfl

theorem antipodeAlgHom_bijective : Function.Bijective (antipodeAlgHom (k := k) K) :=
  Function.Involutive.bijective (fun a => HopfAlgebra.antipode_antipode (R := k) a)

noncomputable def transl (g : K →ₐ[k] k) : K →ₐ[k] K :=
  (Algebra.TensorProduct.lid k K).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k K)).comp (Bialgebra.comulAlgHom k K))

theorem transl_spec (g : K →ₐ[k] k) (h : K) :
    transl K g h = Algebra.TensorProduct.lid k K (Algebra.TensorProduct.map g (AlgHom.id k K) (Coalgebra.comul h)) :=
  rfl

variable {K}
variable {A : Type w} [CommRing A] [Algebra k A]

theorem comp_transl (g : K →ₐ[k] k) (x : K →ₐ[k] A) :
    x.comp (transl K g) = WithConv.ofConv (WithConv.toConv ((Algebra.ofId k A).comp g) * WithConv.toConv x) := by
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply, transl_spec]
  induction (Coalgebra.comul (R := k) c) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lift_tmul,
        map_smul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.smul_def]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]

theorem comp_antipode_mul_self (x : K →ₐ[k] A) :
    WithConv.toConv (x.comp (antipodeAlgHom K)) * WithConv.toConv x = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : K ⊗[k] K, Algebra.TensorProduct.lift (x.comp (antipodeAlgHom K)) x (fun _ _ => Commute.all _ _) t
      = x (LinearMap.mul' k K (LinearMap.rTensor K (HopfAlgebra.antipode k (A := K)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, antipodeAlgHom_apply]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes]

theorem mul_comp_antipode_self (x : K →ₐ[k] A) :
    WithConv.toConv x * WithConv.toConv (x.comp (antipodeAlgHom K)) = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro c
  rw [AlgHom.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.convOne_apply]
  have h : ∀ t : K ⊗[k] K, Algebra.TensorProduct.lift x (x.comp (antipodeAlgHom K)) (fun _ _ => Commute.all _ _) t
      = x (LinearMap.mul' k K (LinearMap.lTensor K (HopfAlgebra.antipode k (A := K)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul, antipodeAlgHom_apply]
    | add y z hy hz => rw [map_add, hy, hz, map_add, map_add, map_add]
  rw [h, HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes]

def pt (z : K →ₐ[k] k) : PrimeSpectrum K := ⟨RingHom.ker z.toRingHom, RingHom.ker_isPrime _⟩

theorem pt_isMaximal (z : K →ₐ[k] k) : (pt z).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective z.toRingHom (fun c => ⟨algebraMap k K c, by simp⟩)

theorem comap_pt (β : K →ₐ[k] K) (z : K →ₐ[k] k) :
    PrimeSpectrum.comap β.toRingHom (pt z) = pt (z.comp β) := by
  ext x
  simp [pt, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]

end Points

theorem exists_pt_eq [IsAlgClosed k] (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (Q : PrimeSpectrum K) (hQ : Q.asIdeal.IsMaximal) : ∃ z : K →ₐ[k] k, pt z = Q := by
  haveI := hQ
  haveI : Nontrivial (K ⧸ Q.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  obtain ⟨y⟩ := exists_algHom_of_finiteType (k := k) (A := K ⧸ Q.asIdeal)
  refine ⟨y.comp (Ideal.Quotient.mkₐ k Q.asIdeal), ?_⟩
  apply PrimeSpectrum.ext
  show RingHom.ker _ = Q.asIdeal
  symm
  apply hQ.eq_of_le (RingHom.ker_ne_top _)
  intro x hx
  rw [RingHom.mem_ker]
  show y (Ideal.Quotient.mk Q.asIdeal x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem exists_isMaximal_mem (K : Type v) [CommRing K] [IsJacobsonRing K] (W : Set (PrimeSpectrum K))
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ P ∈ W, P.asIdeal.IsMaximal := by
  have h := JacobsonSpace.closure_inter_closedPoints_eq_closure (X := PrimeSpectrum K) hW.isLocallyClosed
  have hne' : (W ∩ closedPoints (PrimeSpectrum K)).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, closure_empty] at h
    exact hne.ne_empty (Set.eq_empty_of_subset_empty (h ▸ subset_closure))
  obtain ⟨P, hPW, hPc⟩ := hne'
  exact ⟨P, hPW, (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mp (mem_closedPoints_iff.mp hPc)⟩

theorem main [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H := by
  classical

  let ι : K →ₐ[k] H := IsScalarTower.toAlgHom k K H
  let ιb : K →ₐc[k] H :=
    BialgHom.mk
      { toLinearMap := ι.toLinearMap
        counit_comp := by ext x; exact hcounit x
        map_comp_comul := by ext x; exact (hcomul x).symm }
      (map_one ι) (map_mul ι)
  have hιb : ((ιb : K →ₐc[k] H) : K →ₐ[k] H) = ι := rfl

  let Lifts : (K →ₐ[k] k) → Prop := fun z => ∃ y : H →ₐ[k] k, y.comp ι = z
  have lifts_mul : ∀ z z', Lifts z → Lifts z' →
      Lifts (WithConv.ofConv (WithConv.toConv z * WithConv.toConv z')) := by
    rintro z z' ⟨y, rfl⟩ ⟨y', rfl⟩
    refine ⟨WithConv.ofConv (WithConv.toConv y * WithConv.toConv y'), ?_⟩
    rw [← hιb]
    exact AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv y) (WithConv.toConv y') ιb

  let U : Set (PrimeSpectrum K) := Set.range (PrimeSpectrum.comap (algebraMap K H))
  have hUopen : IsOpen U := isOpen_range_comap (k := k) K H
  have hUdense : Dense U := by
    have : DenseRange (PrimeSpectrum.comap (algebraMap K H)) :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    exact this
  have hU_iff : ∀ z : K →ₐ[k] k, pt z ∈ U ↔ Lifts z := fun z => mem_range_comap_iff_exists_lift K H z
  haveI : IsJacobsonRing K := isJacobsonRing_of_finiteType (A := k) (B := K)

  obtain ⟨hbij, -, -⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := K)
      (transl K) (fun g h => rfl)

  have key : ∀ z : K →ₐ[k] k, Lifts z := by
    intro z
    let β : K →ₐ[k] K := (antipodeAlgHom K).comp (transl K z)

    let V : Set (PrimeSpectrum K) := (PrimeSpectrum.comap β.toRingHom) ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage (PrimeSpectrum.continuous_comap β.toRingHom)
    have hβpt : ∀ x : K →ₐ[k] k, PrimeSpectrum.comap β.toRingHom (pt x) =
        pt (WithConv.ofConv (WithConv.toConv z * WithConv.toConv (x.comp (antipodeAlgHom K)))) := by
      intro x
      rw [comap_pt]
      congr 1
      show (x.comp (antipodeAlgHom K)).comp (transl K z) = _
      rw [comp_transl]
      congr 2
    have hzV : pt z ∈ V := by
      show PrimeSpectrum.comap β.toRingHom (pt z) ∈ U
      rw [hβpt, mul_comp_antipode_self, hU_iff]
      refine ⟨WithConv.ofConv 1, ?_⟩
      apply AlgHom.ext
      intro c
      rw [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.convOne_apply]
      exact congrArg _ (hcounit c)

    obtain ⟨P, ⟨hPV, hPU⟩, hPmax⟩ :=
      exists_isMaximal_mem K (V ∩ U) (hVopen.inter hUopen) (hUdense.inter_open_nonempty V hVopen ⟨_, hzV⟩)
    obtain ⟨x, rfl⟩ := exists_pt_eq (k := k) K P hPmax
    have hx : Lifts x := (hU_iff x).mp hPU
    have hw : Lifts (WithConv.ofConv (WithConv.toConv z * WithConv.toConv (x.comp (antipodeAlgHom K)))) := by
      rw [← hU_iff, ← hβpt]
      exact hPV
    have := lifts_mul _ _ hw hx
    rwa [WithConv.toConv_ofConv, mul_assoc, comp_antipode_mul_self, mul_one, WithConv.ofConv_toConv] at this

  have hU : U = Set.univ := by
    apply PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal U hUopen
    · obtain ⟨y⟩ : Nonempty (K →ₐ[k] k) := by
        haveI : Nontrivial K := nontrivial_of_ne 1 0 (fun h10 => by
          have := congrArg (Coalgebra.counit (R := k) (A := K)) h10
          rw [Bialgebra.counit_one, map_zero] at this
          exact one_ne_zero this)
        exact exists_algHom_of_finiteType
      exact ⟨pt y, (hU_iff y).mpr (key y)⟩
    · intro P Q _ hQ _
      obtain ⟨z, rfl⟩ := exists_pt_eq (k := k) K Q hQ
      exact (hU_iff z).mpr (key z)
  exact faithfullyFlat_of_range_eq_univ K H hU

end TakeuchiHopfFaithfulFlatness

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H :=
  TakeuchiHopfFaithfulFlatness.main K H hinj hcomul hcounit
end S_HopfAlgebra_faithfullyFlat_of_flat_of_injective_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    (K : Type v) [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
    (H : Type w) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra K H] [IsScalarTower k K H] (hinj : Function.Injective (algebraMap K H))
    (hcomul : ∀ x : K, Coalgebra.comul (R := k) (algebraMap K H x) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap (IsScalarTower.toAlgHom k K H).toLinearMap
        (Coalgebra.comul (R := k) x))
    (hcounit : ∀ x : K, Coalgebra.counit (R := k) (algebraMap K H x) = Coalgebra.counit (R := k) x)
    [Module.Flat K H] :
    Module.FaithfullyFlat K H := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_faithfullyFlat_of_flat_of_injective_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed

set_option autoImplicit false

open scoped TensorProduct

universe u v w

set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace TakeuchiHopfSubalgebraStructure

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (K : Subalgebra k H)

abbrev ι : ↥K →ₗ[k] H := K.val.toLinearMap

abbrev ι₂ : ↥K ⊗[k] ↥K →ₗ[k] H ⊗[k] H := TensorProduct.map (ι K) (ι K)

theorem ι_injective : Function.Injective (ι K) := Subtype.val_injective

theorem map_injective_of_injective {M N P Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [AddCommGroup Q] [Module k M] [Module k N] [Module k P] [Module k Q]
    (f : M →ₗ[k] P) (g : N →ₗ[k] Q) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  rw [← LinearMap.rTensor_comp_lTensor]
  exact (Module.Flat.rTensor_preserves_injective_linearMap f hf).comp
    (Module.Flat.lTensor_preserves_injective_linearMap g hg)

theorem ι₂_injective : Function.Injective (ι₂ K) :=
  map_injective_of_injective _ _ (ι_injective K) (ι_injective K)

theorem ι₂_tmul (a b : ↥K) : ι₂ K (a ⊗ₜ[k] b) = (a : H) ⊗ₜ[k] (b : H) := rfl

theorem span_le_range_ι₂ :
    Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b} ≤ LinearMap.range (ι₂ K) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩, rfl⟩

section comul
variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
include hΔ

theorem comul_mem_range (x : ↥K) : Coalgebra.comul (R := k) (x : H) ∈ LinearMap.range (ι₂ K) :=
  span_le_range_ι₂ K (hΔ x x.2)

noncomputable def comulLin : ↥K →ₗ[k] ↥K ⊗[k] ↥K :=
  (LinearEquiv.ofInjective (ι₂ K) (ι₂_injective K)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (ι₂ K)) (Coalgebra.comul ∘ₗ ι K) (comul_mem_range K hΔ)

@[scoped simp] theorem ι₂_comulLin (x : ↥K) : ι₂ K (comulLin K hΔ x) = Coalgebra.comul (R := k) (x : H) := by
  simp only [comulLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [← LinearEquiv.ofInjective_apply (ι₂ K) (h := ι₂_injective K), LinearEquiv.apply_symm_apply]
  rfl

end comul

def counitLin : ↥K →ₗ[k] k := Coalgebra.counit ∘ₗ ι K

@[scoped simp] theorem counitLin_apply (x : ↥K) : counitLin K x = Coalgebra.counit (R := k) (x : H) := rfl

theorem map_ι₂_ι_rTensor {f : ↥K →ₗ[k] ↥K ⊗[k] ↥K} {F : H →ₗ[k] H ⊗[k] H}
    (hfF : ∀ x, ι₂ K (f x) = F (x : H)) (z : ↥K ⊗[k] ↥K) :
    TensorProduct.map (ι₂ K) (ι K) (LinearMap.rTensor (↥K) f z) = LinearMap.rTensor H F (ι₂ K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, hfF]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem map_ι_ι₂_lTensor {f : ↥K →ₗ[k] ↥K ⊗[k] ↥K} {F : H →ₗ[k] H ⊗[k] H}
    (hfF : ∀ x, ι₂ K (f x) = F (x : H)) (z : ↥K ⊗[k] ↥K) :
    TensorProduct.map (ι K) (ι₂ K) (LinearMap.lTensor (↥K) f z) = LinearMap.lTensor H F (ι₂ K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, hfF]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

set_option maxHeartbeats 1600000 in
theorem map_ι_ι₂_assoc (w : (↥K ⊗[k] ↥K) ⊗[k] ↥K) :
    TensorProduct.map (ι K) (ι₂ K) (TensorProduct.assoc k _ _ _ w) =
      TensorProduct.assoc k H H H (TensorProduct.map (ι₂ K) (ι K) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z c =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul a b => simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ι₃_injective : Function.Injective (TensorProduct.map (ι K) (ι₂ K)) :=
  map_injective_of_injective _ _ (ι_injective K) (ι₂_injective K)

theorem lTensor_ι_rTensor_counit (z : ↥K ⊗[k] ↥K) :
    LinearMap.lTensor k (ι K) (LinearMap.rTensor (↥K) (counitLin K) z) =
      LinearMap.rTensor H Coalgebra.counit (ι₂ K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, counitLin_apply]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem rTensor_ι_lTensor_counit (z : ↥K ⊗[k] ↥K) :
    LinearMap.rTensor k (ι K) (LinearMap.lTensor (↥K) (counitLin K) z) =
      LinearMap.lTensor H Coalgebra.counit (ι₂ K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, counitLin_apply]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

section structures
variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

@[reducible] noncomputable def coalgebraStruct : CoalgebraStruct k ↥K where
  comul := comulLin K hΔ
  counit := counitLin K

set_option maxHeartbeats 1600000 in

@[reducible] noncomputable def coalgebra : Coalgebra k ↥K :=
  { coalgebraStruct K hΔ with
    coassoc := by
      apply LinearMap.ext
      intro x
      apply ι₃_injective K
      change TensorProduct.map (ι K) (ι₂ K) (TensorProduct.assoc k _ _ _
          (LinearMap.rTensor (↥K) (comulLin K hΔ) (comulLin K hΔ x))) =
        TensorProduct.map (ι K) (ι₂ K) (LinearMap.lTensor (↥K) (comulLin K hΔ) (comulLin K hΔ x))
      rw [map_ι_ι₂_assoc, map_ι₂_ι_rTensor K (ι₂_comulLin K hΔ), map_ι_ι₂_lTensor K (ι₂_comulLin K hΔ),
        ι₂_comulLin, Coalgebra.coassoc_apply]
    rTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro x
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := k) (ι K) (ι_injective K)
      change LinearMap.lTensor k (ι K) (LinearMap.rTensor (↥K) (counitLin K) (comulLin K hΔ x)) =
        LinearMap.lTensor k (ι K) ((1 : k) ⊗ₜ[k] x)
      rw [lTensor_ι_rTensor_counit, ι₂_comulLin, Coalgebra.rTensor_counit_comul]
      simp
    lTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro x
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := k) (ι K) (ι_injective K)
      change LinearMap.rTensor k (ι K) (LinearMap.lTensor (↥K) (counitLin K) (comulLin K hΔ x)) =
        LinearMap.rTensor k (ι K) (x ⊗ₜ[k] (1 : k))
      rw [rTensor_ι_lTensor_counit, ι₂_comulLin, Coalgebra.lTensor_counit_comul]
      simp }

end structures

theorem ι₂_eq_toLinearMap :
    ι₂ K = (Algebra.TensorProduct.map K.val K.val).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  rfl

theorem ι₂_mul (z w : ↥K ⊗[k] ↥K) : ι₂ K (z * w) = ι₂ K z * ι₂ K w := by
  rw [ι₂_eq_toLinearMap]
  exact map_mul (Algebra.TensorProduct.map K.val K.val) z w

theorem ι₂_one : ι₂ K 1 = 1 := by
  rw [ι₂_eq_toLinearMap]
  exact map_one (Algebra.TensorProduct.map K.val K.val)

section structures2
variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

theorem comulLin_mul (a b : ↥K) : comulLin K hΔ (a * b) = comulLin K hΔ a * comulLin K hΔ b := by
  apply ι₂_injective K
  rw [ι₂_mul, ι₂_comulLin, ι₂_comulLin, ι₂_comulLin, Subalgebra.coe_mul, Bialgebra.comul_mul]

theorem comulLin_one : comulLin K hΔ 1 = 1 := by
  apply ι₂_injective K
  rw [ι₂_comulLin, ι₂_one, Subalgebra.coe_one, Bialgebra.comul_one]

@[reducible] noncomputable def bialgebra : Bialgebra k ↥K :=
  { coalgebra K hΔ with
    counit_one := by
      change counitLin K 1 = 1
      rw [counitLin_apply, Subalgebra.coe_one, Bialgebra.counit_one]
    mul_compr₂_counit := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      change counitLin K (a * b) = counitLin K a * counitLin K b
      rw [counitLin_apply, counitLin_apply, counitLin_apply, Subalgebra.coe_mul, Bialgebra.counit_mul]
    comul_one := comulLin_one K hΔ
    mul_compr₂_comul := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      exact comulLin_mul K hΔ a b }

variable (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)

def antipodeLin : ↥K →ₗ[k] ↥K :=
  LinearMap.codRestrict K.toSubmodule ((HopfAlgebra.antipode k).comp (ι K)) (fun x => hS x x.2)

@[scoped simp] theorem coe_antipodeLin (x : ↥K) : (antipodeLin K hS x : H) = HopfAlgebra.antipode k (x : H) := rfl

theorem ι_mul'_rTensor (z : ↥K ⊗[k] ↥K) :
    ι K (LinearMap.mul' k ↥K (LinearMap.rTensor (↥K) (antipodeLin K hS) z)) =
      LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebra.antipode k) (ι₂ K z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ι_mul'_lTensor (z : ↥K ⊗[k] ↥K) :
    ι K (LinearMap.mul' k ↥K (LinearMap.lTensor (↥K) (antipodeLin K hS) z)) =
      LinearMap.mul' k H (LinearMap.lTensor H (HopfAlgebra.antipode k) (ι₂ K z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

set_option maxHeartbeats 1600000 in

@[reducible] noncomputable def hopfAlgebra : HopfAlgebra k ↥K :=
  { bialgebra K hΔ with
    antipode := antipodeLin K hS
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext; intro x
      apply ι_injective K
      change ι K (LinearMap.mul' k ↥K (LinearMap.rTensor (↥K) (antipodeLin K hS) (comulLin K hΔ x))) =
        ι K (algebraMap k ↥K (counitLin K x))
      rw [ι_mul'_rTensor, ι₂_comulLin, HopfAlgebra.mul_antipode_rTensor_comul_apply, counitLin_apply]
      rfl
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext; intro x
      apply ι_injective K
      change ι K (LinearMap.mul' k ↥K (LinearMap.lTensor (↥K) (antipodeLin K hS) (comulLin K hΔ x))) =
        ι K (algebraMap k ↥K (counitLin K x))
      rw [ι_mul'_lTensor, ι₂_comulLin, HopfAlgebra.mul_antipode_lTensor_comul_apply, counitLin_apply]
      rfl }

theorem val_comul (x : ↥K) :
    letI := hopfAlgebra K hΔ hS
    Coalgebra.comul (R := k) (x : H) =
      TensorProduct.map (IsScalarTower.toAlgHom k ↥K H).toLinearMap (IsScalarTower.toAlgHom k ↥K H).toLinearMap
        (Coalgebra.comul (R := k) x) := by
  letI := hopfAlgebra K hΔ hS
  change Coalgebra.comul (R := k) (x : H) = TensorProduct.map _ _ (comulLin K hΔ x)
  rw [← ι₂_comulLin K hΔ x]
  rfl

theorem val_counit (x : ↥K) :
    letI := hopfAlgebra K hΔ hS
    Coalgebra.counit (R := k) (x : H) = Coalgebra.counit (R := k) x := rfl

theorem val_antipode (x : ↥K) :
    letI := hopfAlgebra K hΔ hS
    ((HopfAlgebra.antipode k x : ↥K) : H) = HopfAlgebra.antipode k (x : H) := rfl

theorem algebraMap_injective : Function.Injective (algebraMap ↥K H) := Subtype.val_injective

end structures2

end TakeuchiHopfSubalgebraStructure
p2m_reactivate "FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed.TakeuchiHopfSubalgebraStructure"

namespace ReducedHopfSubalgebraFlatness

theorem flat_transport {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (σ : A ≃+* A) (e : B ≃+* B) (hcompat : ∀ a, e (algebraMap A B a) = algebraMap A B (σ a))
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hQP : ∀ x, x ∈ Q ↔ e x ∈ P)
    (hP : Module.Flat A (Localization.AtPrime P)) : Module.Flat A (Localization.AtPrime Q) := by
  have hmapS : Submonoid.map e.toMonoidHom Q.primeCompl = P.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => hx ((hQP x).mpr h)
    · intro hy
      refine ⟨e.symm y, fun h => hy ?_, ?_⟩
      · have := (hQP (e.symm y)).mp h
        simpa using this
      · simp
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := P.primeCompl)
      (Localization.AtPrime Q) (Localization.AtPrime P) e hmapS
  have hsq : ∀ x : A, eLoc (algebraMap A (Localization.AtPrime Q) x) =
      algebraMap A (Localization.AtPrime P) (σ x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q),
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime P),
      IsLocalization.ringEquivOfRingEquiv_eq, hcompat]
  have hflatP : (algebraMap A (Localization.AtPrime P)).Flat := RingHom.flat_algebraMap_iff.mpr hP
  have hcomp : algebraMap A (Localization.AtPrime Q) =
      (eLoc.symm.toRingHom.comp (algebraMap A (Localization.AtPrime P))).comp (σ : A →+* A) := by
    apply RingHom.ext
    intro x
    change algebraMap A (Localization.AtPrime Q) x = eLoc.symm (algebraMap A (Localization.AtPrime P) (σ x))
    rw [← hsq, RingEquiv.symm_apply_apply]
  rw [← RingHom.flat_algebraMap_iff, hcomp]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective σ.bijective)
    (RingHom.Flat.comp hflatP (RingHom.Flat.of_bijective eLoc.symm.bijective))

theorem exists_flat_localization_atPrime_of_isReduced_of_injective
    (K : Type v) [CommRing K] [IsReduced K]
    (H : Type w) [CommRing H] [Nontrivial H] [Algebra K H] (hinj : Function.Injective (algebraMap K H)) :
    ∃ Q : PrimeSpectrum H, Module.Flat K (Localization.AtPrime Q.asIdeal) := by
  classical
  haveI : Nontrivial K := (algebraMap K H).domain_nontrivial

  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal K)) bot_ne_top
  have hp' : p ∈ minimalPrimes K := hp
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hinj p hp'
  haveI : p.IsPrime := hp.1.1
  haveI : Q.IsPrime := hQ
  refine ⟨⟨Q, hQ⟩, ?_⟩

  let Kp := Localization.AtPrime p
  haveI : Ring.KrullDimLE 0 Kp := Ring.KrullDimLE.of_isLocalization p hp' Kp
  haveI : IsReduced Kp := inferInstance
  have hfield : IsField Kp := Ring.KrullDimLE.isField_of_isReduced
  letI : Field Kp := hfield.toField

  let φ : Kp →+* Localization.AtPrime Q := Localization.localRingHom p Q (algebraMap K H) hQp.symm
  letI : Algebra Kp (Localization.AtPrime Q) := φ.toAlgebra
  haveI : IsScalarTower K Kp (Localization.AtPrime Q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    show algebraMap K (Localization.AtPrime Q) x = φ (algebraMap K Kp x)
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply K H (Localization.AtPrime Q)]

  haveI : Module.Flat K Kp := IsLocalization.flat Kp p.primeCompl
  haveI : Module.Flat Kp (Localization.AtPrime Q) := inferInstance
  exact Module.Flat.trans K Kp (Localization.AtPrime Q)

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k H] (M : Ideal H) [hM : M.IsMaximal] :
    ∃ x : H →ₐ[k] k, RingHom.ker x = M := by
  letI : Field (H ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite k (H ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (H ⧸ M)
  haveI : Algebra.IsIntegral k (H ⧸ M) := inferInstance
  let e : k ≃ₐ[k] (H ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId k (H ⧸ M)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M), ?_⟩
  ext h
  simp only [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [show (e.symm.toAlgHom (Ideal.Quotient.mk M h) = 0) ↔ (Ideal.Quotient.mk M h = 0) from
    ⟨fun h0 => by simpa using congrArg e h0, fun h0 => by rw [h0, map_zero]⟩]
  exact Ideal.Quotient.eq_zero_iff_mem

noncomputable def τ (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

theorem τ_spec (g : H →ₐ[k] k) (h : H) :
    τ g h = Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H) (Coalgebra.comul h)) := rfl

end ReducedHopfSubalgebraFlatness
p2m_reactivate "FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed.TakeuchiHopfSubalgebraStructure"

set_option maxHeartbeats 1600000 in
attribute [-instance] Subalgebra.moduleLeft in
open ReducedHopfSubalgebraFlatness in
theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hfg : K.FG) [IsReduced ↥K] :
    Module.FaithfullyFlat ↥K H := by
  classical

  letI hK : HopfAlgebra k ↥K := TakeuchiHopfSubalgebraStructure.hopfAlgebra K hΔ hS
  haveI : Algebra.FiniteType k ↥K := (Subalgebra.fg_iff_finiteType K).mp hfg
  haveI : IsNoetherianRing ↥K := Algebra.FiniteType.isNoetherianRing k ↥K
  haveI : Algebra.FiniteType ↥K H := Algebra.FiniteType.of_restrictScalars_finiteType k ↥K H
  haveI : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k) (B := H)
  have hinj : Function.Injective (algebraMap ↥K H) := Subtype.val_injective
  have hH : Nontrivial H := ⟨⟨1, 0, fun h10 => by
    have := Bialgebra.counit_one (R := k) (A := H)
    rw [h10, map_zero] at this
    exact zero_ne_one this⟩⟩

  obtain ⟨hτbij, hτmem, hτtrans⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := H) τ τ_spec
  let τK : (↥K →ₐ[k] k) → (↥K →ₐ[k] ↥K) := fun g =>
    (Algebra.TensorProduct.lid k ↥K).toAlgHom.comp
      ((Algebra.TensorProduct.map g (AlgHom.id k ↥K)).comp (Bialgebra.comulAlgHom k ↥K))
  obtain ⟨hτKbij, -, -⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := ↥K) τK (fun g h => rfl)

  have hτK : ∀ (g : H →ₐ[k] k) (x : ↥K), ((τK (g.comp K.val) x : ↥K) : H) = τ g x := by
    intro g x
    change ((Algebra.TensorProduct.lid k ↥K (Algebra.TensorProduct.map (g.comp K.val) (AlgHom.id k ↥K)
      (Coalgebra.comul (R := k) x)) : ↥K) : H) =
      Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H) (Coalgebra.comul (R := k) (x : H)))
    rw [TakeuchiHopfSubalgebraStructure.val_comul K hΔ hS x]
    induction (Coalgebra.comul (R := k) x) using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.coe_id, id_eq, IsScalarTower.coe_toAlgHom',
        Subalgebra.coe_smul]
      rfl
    | add a b ha hb =>
      simp only [map_add, Subalgebra.coe_add, ha, hb]

  have hUopen : IsOpen {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} :=
    Module.Flat.isOpen_setOf_flat_localization_atPrime (A := ↥K) (B := H)
  have hUne : ({Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)}).Nonempty := by
    obtain ⟨Q, hQ⟩ := exists_flat_localization_atPrime_of_isReduced_of_injective ↥K H hinj
    exact ⟨Q, hQ⟩
  have hUtrans : ∀ P Q : PrimeSpectrum H, P.asIdeal.IsMaximal → Q.asIdeal.IsMaximal →
      P ∈ {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} → Q ∈ {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} := by
    intro P Q hP hQ hPU
    haveI := hP; haveI := hQ
    obtain ⟨xP, hxP⟩ := exists_algHom_ker_eq (k := k) P.asIdeal
    obtain ⟨xQ, hxQ⟩ := exists_algHom_ker_eq (k := k) Q.asIdeal
    obtain ⟨g, hg⟩ := hτtrans xP xQ
    let e : H ≃ₐ[k] H := AlgEquiv.ofBijective (τ g) (hτbij g)
    have he : ∀ h, e h = τ g h := fun _ => rfl
    have hQP : ∀ x : H, x ∈ Q.asIdeal ↔ e x ∈ P.asIdeal := by
      intro x
      rw [← hxQ, ← hxP, hg, RingHom.mem_ker, RingHom.mem_ker, he]
      rfl

    let σ : ↥K ≃ₐ[k] ↥K := AlgEquiv.ofBijective (τK (g.comp K.val)) (hτKbij _)
    have hσ : ∀ x : ↥K, ((σ x : ↥K) : H) = e x := fun x => hτK g x
    have hPU' : Module.Flat ↥K (Localization.AtPrime P.asIdeal) := hPU
    haveI : P.asIdeal.IsPrime := hP.isPrime
    haveI : Q.asIdeal.IsPrime := hQ.isPrime
    exact flat_transport (A := ↥K) (B := H) σ.toRingEquiv e.toRingEquiv (fun a => (hσ a).symm)
      P.asIdeal Q.asIdeal hQP hPU'
  have hU : {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} = Set.univ :=
    PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal _ hUopen hUne hUtrans
  haveI hflat : Module.Flat ↥K H := by
    apply Module.flat_of_isLocalized_maximal H H (fun P _ => Localization.AtPrime P)
      (fun P _ => Algebra.linearMap H (Localization.AtPrime P))
    intro P hP
    have hmem : (⟨P, hP.isPrime⟩ : PrimeSpectrum H) ∈ {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} := by
      rw [hU]; trivial
    exact hmem

  exact HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed ↥K H hinj
    (fun x => TakeuchiHopfSubalgebraStructure.val_comul K hΔ hS x) (fun x => TakeuchiHopfSubalgebraStructure.val_counit K hΔ hS x)
end S_HopfAlgebra_faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w

theorem HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hfg : K.FG) [IsReduced ↥K] :
    Module.FaithfullyFlat ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
attribute [-instance] HopfAlgebra.HopfKerHopf.instHopfAlgebra HopfAlgebra.HopfKerHopf.instCoalgebra HopfAlgebra.HopfKerHopf.instIsCocomm HopfAlgebra.HopfKerHopf.instBialgebra
attribute [-simp] HopfAlgebra.HopfKerHopf.ι₂_comulK HopfAlgebra.HopfKerHopf.ι₃_tmul HopfAlgebra.HopfKerHopf.counitK_apply HopfAlgebra.HopfKerHopf.coe_antipodeK HopfAlgebra.HopfKerHopf.ι₂_tmul HopfAlgebra.HopfKerHopf.coe_antipode HopfAlgebra.HopfKerHopf.hopfKerVal_apply HopfAlgebra.HopfKerHopf.valL_apply HopfAlgebra.HopfKerHopf.ι₂_comul HopfAlgebra.canAlgHom_tmul HopfAlgebra.canMap_tmul

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

open scoped TensorProduct

universe u v w

namespace StableSubalgebraFaithfulFlatness

abbrev ΔStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, Coalgebra.comul (R := k) x ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}

abbrev SStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K

theorem algClosed_case {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (K : Subalgebra k H) (hΔ : ΔStable K) (hS : SStable K) :
    Module.FaithfullyFlat ↥K H := by
  classical

  have key : ∀ K₀ : Subalgebra k H, ΔStable K₀ → SStable K₀ → K₀.FG → Module.FaithfullyFlat ↥K₀ H := by
    intro K₀ hΔ₀ hS₀ hfg
    obtain ⟨p, hp⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k p with hpr | rfl
    · haveI := Fact.mk hpr
      exact HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField p
        (fun K' hΔ' hS' hfg' _ => HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed K' hΔ' hS' hfg')
        K₀ hΔ₀ hS₀ hfg
    · haveI := CharP.charP_to_charZero k
      haveI : IsReduced H := HopfAlgebra.isReduced_of_finiteType_of_charZero k H
      haveI : IsReduced ↥K₀ := isReduced_of_injective K₀.val Subtype.val_injective
      exact HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed K₀ hΔ₀ hS₀ hfg

  let ι := {K₀ : Subalgebra k H // K₀ ≤ K ∧ K₀.FG ∧ ΔStable K₀ ∧ SStable K₀}
  have hex : ∀ s : Finset H, (↑s : Set H) ⊆ K → ∃ i : ι, (↑s : Set H) ⊆ i.1 := by
    intro s hs
    obtain ⟨K₀, hle, hfg, hsub, hΔ₀, hS₀⟩ :=
      HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset K hΔ hS s hs
    exact ⟨⟨K₀, hle, hfg, hΔ₀, hS₀⟩, hsub⟩
  haveI : Nonempty ι := by
    obtain ⟨i, -⟩ := hex ∅ (by simp)
    exact ⟨i⟩
  refine Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat K (fun i : ι => i.1) ?_ (fun i => i.2.1)
    ?_ (fun i => key i.1 i.2.2.2.1 i.2.2.2.2 i.2.2.1)
  ·
    intro i j
    obtain ⟨sᵢ, hsᵢ⟩ := i.2.2.1
    obtain ⟨sⱼ, hsⱼ⟩ := j.2.2.1
    have hsub : (↑(sᵢ ∪ sⱼ) : Set H) ⊆ K := by
      rw [Finset.coe_union]
      refine Set.union_subset ?_ ?_
      · exact (Algebra.subset_adjoin.trans (le_of_eq hsᵢ : Algebra.adjoin k ↑sᵢ ≤ i.1)).trans i.2.1
      · exact (Algebra.subset_adjoin.trans (le_of_eq hsⱼ : Algebra.adjoin k ↑sⱼ ≤ j.1)).trans j.2.1
    obtain ⟨m, hm⟩ := hex (sᵢ ∪ sⱼ) hsub
    refine ⟨m, ?_, ?_⟩
    · show i.1 ≤ m.1
      rw [← hsᵢ]
      exact Algebra.adjoin_le ((Finset.coe_subset.mpr Finset.subset_union_left).trans hm)
    · show j.1 ≤ m.1
      rw [← hsⱼ]
      exact Algebra.adjoin_le ((Finset.coe_subset.mpr Finset.subset_union_right).trans hm)
  ·
    intro x hx
    obtain ⟨i, hi⟩ := hex {x} (by simpa using hx)
    exact ⟨i, hi (by simp)⟩

theorem stable_range {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) (hΔ : ΔStable K) (hS : SStable K) (k' : Type w) [Field k'] [Algebra k k'] :
    ΔStable ((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) ∧
      SStable ((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) := by
  classical
  set φ := Algebra.TensorProduct.map (AlgHom.id k' k') K.val with hφ
  have hφ_tmul : ∀ (c : k') (y : ↥K), φ (c ⊗ₜ[k] y) = c ⊗ₜ[k] (y : H) := fun c y => by
    rw [hφ, Algebra.TensorProduct.map_tmul]; rfl
  have hmem : ∀ (c : k') (y : H), y ∈ K → c ⊗ₜ[k] y ∈ φ.range := fun c y hy =>
    ⟨c ⊗ₜ[k] ⟨y, hy⟩, hφ_tmul c ⟨y, hy⟩⟩
  set P : Submodule k' ((k' ⊗[k] H) ⊗[k'] (k' ⊗[k] H)) :=
    Submodule.span k' {t | ∃ a ∈ φ.range, ∃ b ∈ φ.range, t = a ⊗ₜ[k'] b} with hP
  constructor
  · rintro _ ⟨t, rfl⟩
    show Coalgebra.comul (R := k') (φ t) ∈ P
    induction t with
    | zero => rw [map_zero, map_zero]; exact P.zero_mem
    | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
    | tmul c y =>
        rw [hφ_tmul, TensorProduct.comul_tmul, CommSemiring.comul_apply]

        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hΔ (y : H) y.2)
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
          exact Submodule.subset_span ⟨_, hmem 1 a ha, _, hmem c b hb, rfl⟩
        · rw [TensorProduct.tmul_zero, map_zero]; exact P.zero_mem
        · intro z₁ z₂ _ _ h₁ h₂
          rw [TensorProduct.tmul_add, map_add]; exact P.add_mem h₁ h₂
        · intro r z _ hz
          rw [TensorProduct.tmul_smul, ← algebraMap_smul k' r, LinearEquiv.map_smul]
          exact P.smul_mem _ hz
  · rintro _ ⟨t, rfl⟩
    show HopfAlgebra.antipode k' (φ t) ∈ φ.range
    induction t with
    | zero => rw [map_zero, map_zero]; exact Subalgebra.zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
    | tmul c y =>
        rw [hφ_tmul, TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
          CommSemiring.antipode_eq_id, LinearMap.id_apply]
        exact hmem c _ (hS (y : H) y.2)

end StableSubalgebraFaithfulFlatness

open StableSubalgebraFaithfulFlatness in
theorem solution
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) :
    Module.FaithfullyFlat ↥K H := by
  obtain ⟨hΔ', hS'⟩ := stable_range K hΔ hS (AlgebraicClosure k)
  exact Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange K (AlgebraicClosure k)
    (algClosed_case _ hΔ' hS')
end S_HopfAlgebra_faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
end FermatProofs
end
section
attribute [-instance] HopfAlgebra.HopfKerHopf.instHopfAlgebra HopfAlgebra.HopfKerHopf.instCoalgebra HopfAlgebra.HopfKerHopf.instIsCocomm HopfAlgebra.HopfKerHopf.instBialgebra
attribute [-simp] HopfAlgebra.HopfKerHopf.ι₂_comulK HopfAlgebra.HopfKerHopf.ι₃_tmul HopfAlgebra.HopfKerHopf.counitK_apply HopfAlgebra.HopfKerHopf.coe_antipodeK HopfAlgebra.HopfKerHopf.ι₂_tmul HopfAlgebra.HopfKerHopf.coe_antipode HopfAlgebra.HopfKerHopf.hopfKerVal_apply HopfAlgebra.HopfKerHopf.valL_apply HopfAlgebra.HopfKerHopf.ι₂_comul HopfAlgebra.canAlgHom_tmul HopfAlgebra.canMap_tmul

universe u v

open scoped TensorProduct in

theorem HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) :
    Module.FaithfullyFlat ↥K H := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem.solution
end
section
namespace FermatProofs.S_HopfAlgebra_free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
attribute [-instance] HopfAlgebra.HopfKerHopf.instHopfAlgebra HopfAlgebra.HopfKerHopf.instCoalgebra HopfAlgebra.HopfKerHopf.instIsCocomm HopfAlgebra.HopfKerHopf.instBialgebra
attribute [-simp] HopfAlgebra.HopfKerHopf.ι₂_comulK HopfAlgebra.HopfKerHopf.ι₃_tmul HopfAlgebra.HopfKerHopf.counitK_apply HopfAlgebra.HopfKerHopf.coe_antipodeK HopfAlgebra.HopfKerHopf.ι₂_tmul HopfAlgebra.HopfKerHopf.coe_antipode HopfAlgebra.HopfKerHopf.hopfKerVal_apply HopfAlgebra.HopfKerHopf.valL_apply HopfAlgebra.HopfKerHopf.ι₂_comul HopfAlgebra.canAlgHom_tmul HopfAlgebra.canMap_tmul

set_option autoImplicit false

p2m_open "AlgebraicGeometry CategoryTheory Coalgebra CategoryTheory.Coalgebra"
p2m_open_scoped "TensorProduct Coalgebra.TensorProduct"

universe u v

namespace CharacterGroupRank

section Plumbing

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Algebra k H] (h : ℕ)
  (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H))

include hsm

theorem smoothOfRelativeDimension_specMap :
    SmoothOfRelativeDimension h (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension h)).mpr hsm

theorem finiteType : Algebra.FiniteType k H := by
  haveI := smoothOfRelativeDimension_specMap k H h hsm
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    SmoothOfRelativeDimension.smooth h _
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k H))) := inferInstance
  have hft : RingHom.FiniteType (algebraMap k H) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  exact RingHom.finiteType_algebraMap.mp hft

theorem isReduced : IsReduced H := by
  haveI := smoothOfRelativeDimension_specMap k H h hsm
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
    SmoothOfRelativeDimension.smooth h _
  have := AlgebraicGeometry.isReduced_of_smooth_of_field (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  exact (affine_isReduced_iff (CommRingCat.of H)).mp this

theorem ringKrullDim_le : ringKrullDim H ≤ h := by
  haveI := smoothOfRelativeDimension_specMap k H h hsm
  have := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) h
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact this

end Plumbing

theorem eq_zero_of_isIdempotentElem_of_basicOpen_eq_bot {R : Type u} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (h : PrimeSpectrum.basicOpen e = ⊥) : e = 0 := by
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff e).mp h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · exact absurd hn one_ne_zero
  · have : e ^ (n - 1 + 1) = 0 := by rw [Nat.sub_add_cancel hpos]; exact hn
    rwa [he.pow_succ_eq] at this

theorem eq_zero_or_eq_one_of_isIdempotentElem {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  rcases isClopen_iff.mp hclopen with h | h
  · left
    exact eq_zero_of_isIdempotentElem_of_basicOpen_eq_bot he (TopologicalSpace.Opens.ext h)
  · right
    have h1 : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      apply TopologicalSpace.Opens.ext
      change (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R)) = ∅
      rw [← PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem e he]
      have h2 : (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) =
          (PrimeSpectrum.zeroLocus {e})ᶜ := PrimeSpectrum.basicOpen_eq_zeroLocus_compl e
      rw [h2] at h

      have := congrArg compl h
      simpa using this
    have := eq_zero_of_isIdempotentElem_of_basicOpen_eq_bot he.one_sub h1
    exact (sub_eq_zero.mp this).symm

theorem nontrivial_of_hopf (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H] :
    Nontrivial H :=
  ⟨⟨0, 1, fun h => (zero_ne_one (α := k)) (by
    simpa using congrArg (Coalgebra.counit (R := k) (A := H)) h)⟩⟩

section Hopf

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

theorem linearIndependent_pow_of_orderOf (g : GroupLike k H) :
    LinearIndependent k (fun i : Fin (orderOf g) => (g ^ (i : ℕ)).val) := by
  have hinj : Function.Injective (fun i : Fin (orderOf g) => g ^ (i : ℕ)) := by
    intro i j hij
    apply Fin.ext
    have := pow_inj_mod.mp hij
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact (linearIndep_groupLikeVal (R := k) (A := H)).comp _ hinj

theorem orderOf_ne_of_cast_eq_zero [IsReduced H] (g : GroupLike k H) {q : ℕ} (hq : q.Prime)
    (hqk : (q : k) = 0) : orderOf g ≠ q := by
  intro hord

  haveI : Fact q.Prime := ⟨hq⟩
  have hchar : CharP k q := by
    have := (CharP.cast_eq_zero_iff k (ringChar k) q).mp hqk
    rcases (Nat.dvd_prime hq).mp this with h1 | h1
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact h1 ▸ (inferInstance : CharP k (ringChar k))
  haveI : Nontrivial H := nontrivial_of_hopf k H
  haveI : CharP H q := charP_of_injective_algebraMap (algebraMap k H).injective q
  have hpow : g.val ^ q = 1 := by
    have := pow_orderOf_eq_one g
    rw [hord] at this
    exact congrArg GroupLike.val this
  have hnil : IsNilpotent (g.val - 1) := ⟨q, by rw [sub_pow_char, hpow, one_pow, sub_self]⟩
  have h1 : g.val = 1 := sub_eq_zero.mp hnil.eq_zero
  have hg1 : g = 1 := GroupLike.ext h1
  rw [hg1, orderOf_one] at hord
  exact hq.one_lt.ne hord

theorem orderOf_ne_of_cast_ne_zero [ConnectedSpace (PrimeSpectrum H)] (g : GroupLike k H) {q : ℕ}
    (hq : q.Prime) (hqk : (q : k) ≠ 0) : orderOf g ≠ q := by
  intro hord
  haveI : Nontrivial H := nontrivial_of_hopf k H
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let x : H := g.val
  have hxq : x ^ q = 1 := by
    have := pow_orderOf_eq_one g
    rw [hord] at this
    exact congrArg GroupLike.val this

  let s : H := ∑ i : Fin q, x ^ (i : ℕ)
  have hxs : ∀ j : Fin q, x ^ (j : ℕ) * s = s := by
    intro j
    simp only [s, Finset.mul_sum]

    have : ∀ i : Fin q, x ^ (j : ℕ) * x ^ (i : ℕ) = x ^ ((j + i : Fin q) : ℕ) := by
      intro i
      rw [← pow_add, Fin.val_add]
      conv_lhs => rw [← Nat.mod_add_div ((j : ℕ) + i) q, pow_add, pow_mul, hxq, one_pow, mul_one]
    simp_rw [this]
    exact Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun i => rfl)
  have hss : s * s = (q : H) * s := by
    calc s * s = ∑ j : Fin q, x ^ (j : ℕ) * s := by rw [Finset.sum_mul]
      _ = ∑ _j : Fin q, s := Finset.sum_congr rfl fun j _ => hxs j
      _ = (q : H) * s := by simp
  have hqH : (q : H) ≠ 0 := by
    intro h0
    apply hqk
    apply (algebraMap k H).injective
    rw [map_natCast, h0, map_zero]
  haveI : Invertible (q : H) := invertibleOfNonzero (α := k) hqk |>.map (algebraMap k H) |>.copy _
    (by rw [map_natCast])
  let e : H := ⅟(q : H) * s
  have he : IsIdempotentElem e := by
    change ⅟(q : H) * s * (⅟(q : H) * s) = ⅟(q : H) * s
    calc ⅟(q : H) * s * (⅟(q : H) * s) = ⅟(q : H) * ⅟(q : H) * (s * s) := by ring
      _ = ⅟(q : H) * ⅟(q : H) * ((q : H) * s) := by rw [hss]
      _ = ⅟(q : H) * s := by
          rw [← mul_assoc, mul_assoc (⅟(q : H)), invOf_mul_self, mul_one]

  have hli := linearIndependent_pow_of_orderOf g
  rw [hord] at hli
  have hq1 : 1 < q := hq.one_lt
  rcases eq_zero_or_eq_one_of_isIdempotentElem he with h0 | h1
  ·
    have hs0 : s = 0 := by
      have := congrArg (fun y => (q : H) * y) h0
      simpa [e, ← mul_assoc, mul_invOf_self] using this
    have := (Fintype.linearIndependent_iff.mp hli) (fun _ => (1 : k)) (by
      simpa [one_smul] using hs0) ⟨0, hq.pos⟩
    exact one_ne_zero this
  ·
    have hs1 : s = (q : H) := by
      have := congrArg (fun y => (q : H) * y) h1
      simpa [e, ← mul_assoc, mul_invOf_self] using this
    let c : Fin q → k := fun i => if i = 0 then 1 - (q : k) else 1
    have hsum : ∑ i : Fin q, c i • x ^ (i : ℕ) = 0 := by
      have hsplit : ∀ i : Fin q, c i • x ^ (i : ℕ) =
          (1 : k) • x ^ (i : ℕ) - (if i = 0 then (q : k) • x ^ (i : ℕ) else 0) := by
        intro i
        by_cases hi : i = 0
        · simp only [c, if_pos hi, sub_smul]
        · simp only [c, if_neg hi, sub_zero]
      simp_rw [hsplit, Finset.sum_sub_distrib, one_smul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_eq' Finset.univ (0 : Fin q),
        if_pos (Finset.mem_univ _), Finset.sum_singleton]
      change s - (q : k) • x ^ ((0 : Fin q) : ℕ) = 0
      rw [hs1, Fin.val_zero, pow_zero, Algebra.smul_def, mul_one, map_natCast, sub_self]
    have := (Fintype.linearIndependent_iff.mp hli) c hsum ⟨1, hq1⟩
    have hne : (⟨1, hq1⟩ : Fin q) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp only [c, if_neg hne] at this
    exact one_ne_zero this

theorem groupLike_eq_one_of_pow_eq_one [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
    (g : GroupLike k H) {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) : g = 1 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hg⟩
  have hne : orderOf g ≠ 0 := hfin.orderOf_pos.ne'
  by_contra hg1
  have hord1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord1
  have hordq : orderOf (g ^ (orderOf g / q)) = q := orderOf_pow_orderOf_div hne hqd
  by_cases hqk : (q : k) = 0
  · exact orderOf_ne_of_cast_eq_zero _ hq hqk hordq
  · exact orderOf_ne_of_cast_ne_zero _ hq hqk hordq

theorem isMulTorsionFree [IsReduced H] [ConnectedSpace (PrimeSpectrum H)] :
    IsMulTorsionFree (GroupLike k H) := by
  refine ⟨fun n hn a b hab => ?_⟩
  change a ^ n = b ^ n at hab

  have h : (a * b⁻¹) ^ n = 1 := by rw [mul_pow, hab, ← mul_pow, mul_inv_cancel, one_pow]
  have := groupLike_eq_one_of_pow_eq_one (a * b⁻¹) (Nat.pos_of_ne_zero hn) h
  exact mul_inv_eq_one.mp this

end Hopf

section GroupAlgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

abbrev CharLat : Type u := Additive (GroupLike k H)

variable {k H} in

def gl (m : CharLat k H) : H := (Additive.toMul m : GroupLike k H).val

noncomputable def inclHom : Multiplicative (CharLat k H) →* H where
  toFun x := gl (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def φ : AddMonoidAlgebra k (CharLat k H) →ₐ[k] H :=
  AddMonoidAlgebra.lift k H (CharLat k H) (inclHom k H)

variable {k H}

theorem isGroupLikeElem_gl (m : CharLat k H) : IsGroupLikeElem k (gl m) :=
  (Additive.toMul m : GroupLike k H).2

theorem gl_add (m n : CharLat k H) : gl (m + n) = gl m * gl n := rfl

theorem gl_zero : gl (0 : CharLat k H) = 1 := rfl

theorem gl_neg (m : CharLat k H) : gl (-m) = HopfAlgebra.antipode k (gl m) := rfl

theorem φ_single (m : CharLat k H) (c : k) :
    φ k H (AddMonoidAlgebra.single m c) = c • gl m := by
  rw [φ, AddMonoidAlgebra.lift_single]
  rfl

theorem φ_apply (f : AddMonoidAlgebra k (CharLat k H)) :
    φ k H f = f.coeff.sum fun m c => c • gl m := by
  rw [φ, AddMonoidAlgebra.lift_apply]
  rfl

theorem φ_injective : Function.Injective (φ k H) := by
  have hli : LinearIndependent k (gl : CharLat k H → H) :=
    (linearIndep_groupLikeVal (R := k) (A := H)).comp _ Additive.toMul.injective
  intro f g hfg
  have : Finsupp.linearCombination k (gl : CharLat k H → H) f.coeff =
      Finsupp.linearCombination k (gl : CharLat k H → H) g.coeff := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← φ_apply, ← φ_apply]
    exact hfg
  exact AddMonoidAlgebra.coeff_injective (hli this)

variable (k H)

noncomputable def K : Subalgebra k H := (φ k H).range

variable {k H}

theorem mem_K_iff (x : H) : x ∈ K k H ↔ ∃ f : AddMonoidAlgebra k (CharLat k H), φ k H f = x :=
  AlgHom.mem_range _

theorem gl_mem (m : CharLat k H) : gl m ∈ K k H :=
  (mem_K_iff _).mpr ⟨AddMonoidAlgebra.single m 1, by rw [φ_single, one_smul]⟩

theorem comul_mem (x : H) (hx : x ∈ K k H) :
    comul (R := k) x ∈ Submodule.span k
      {t : H ⊗[k] H | ∃ a ∈ K k H, ∃ b ∈ K k H, t = a ⊗ₜ[k] b} := by
  obtain ⟨f, rfl⟩ := (mem_K_iff _).mp hx
  rw [φ_apply, map_finsuppSum]
  refine Submodule.sum_mem _ fun m _ => ?_
  dsimp only
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨gl m, gl_mem m, gl m, gl_mem m, (isGroupLikeElem_gl m).comul_eq_tmul_self⟩

theorem antipode_mem (x : H) (hx : x ∈ K k H) : HopfAlgebra.antipode k x ∈ K k H := by
  obtain ⟨f, rfl⟩ := (mem_K_iff _).mp hx
  rw [φ_apply, map_finsuppSum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  dsimp only
  rw [map_smul, ← gl_neg]
  exact Subalgebra.smul_mem _ (gl_mem (-m)) _

theorem faithfullyFlat_K [Algebra.FiniteType k H] : Module.FaithfullyFlat (K k H) H :=
  HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem (K k H)
    (comul_mem (k := k) (H := H)) (antipode_mem (k := k) (H := H))

def augI (S : Set (CharLat k H)) : Ideal H := Ideal.span ((fun m => gl m - 1) '' S)

theorem groupLikeAugmentationIdeal_mono {S T : Set (CharLat k H)} (h : S ⊆ T) : augI S ≤ augI T :=
  Ideal.span_mono (Set.image_mono h)

theorem sub_one_mem_groupLikeAugmentationIdeal {S : Set (CharLat k H)} {m : CharLat k H} (hm : m ∈ S) :
    gl m - 1 ∈ augI S :=
  Ideal.subset_span ⟨m, hm, rfl⟩

noncomputable def glK (m : CharLat k H) : K k H := ⟨gl m, gl_mem m⟩

noncomputable def groupLikeSubalgebraAugmentationIdeal (S : Set (CharLat k H)) : Ideal (K k H) := Ideal.span ((fun m => glK m - 1) '' S)

theorem map_groupLikeSubalgebraAugmentationIdeal (S : Set (CharLat k H)) :
    (groupLikeSubalgebraAugmentationIdeal S).map (algebraMap (K k H) H) = augI S := by
  rw [groupLikeSubalgebraAugmentationIdeal, Ideal.map_span, ← Set.image_comp]
  rfl

noncomputable def ψ (N : Submodule ℤ (CharLat k H)) :
    K k H →ₐ[k] AddMonoidAlgebra k (CharLat k H ⧸ N) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k N.mkQ.toAddMonoidHom).comp
    (AlgEquiv.ofInjective (φ k H) φ_injective).symm.toAlgHom

theorem apply_groupLike_eq_single_mkQ (N : Submodule ℤ (CharLat k H)) (m : CharLat k H) :
    ψ N (glK m) = AddMonoidAlgebra.single (N.mkQ m) 1 := by
  have h1 : (AlgEquiv.ofInjective (φ k H) φ_injective) (AddMonoidAlgebra.single m 1) = glK m := by
    apply Subtype.ext
    rw [AlgEquiv.ofInjective_apply, φ_single, one_smul]
    rfl
  have h2 : (AlgEquiv.ofInjective (φ k H) φ_injective).symm (glK m) = AddMonoidAlgebra.single m 1 := by
    rw [← h1, AlgEquiv.symm_apply_apply]
  change AddMonoidAlgebra.mapDomainAlgHom k k N.mkQ.toAddMonoidHom
    ((AlgEquiv.ofInjective (φ k H) φ_injective).symm (glK m)) = _
  rw [h2, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem groupLikeSubalgebraAugmentationIdeal_le_ker (N : Submodule ℤ (CharLat k H)) :
    groupLikeSubalgebraAugmentationIdeal (N : Set (CharLat k H)) ≤ RingHom.ker (ψ N) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one]
  change ψ N (glK m) - 1 = 0
  rw [apply_groupLike_eq_single_mkQ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hm, AddMonoidAlgebra.one_def,
    sub_self]

theorem mem_of_sub_one_mem_groupLikeAugmentationIdeal [Algebra.FiniteType k H] (N : Submodule ℤ (CharLat k H))
    (m : CharLat k H) (hm : gl m - 1 ∈ augI (N : Set (CharLat k H))) : m ∈ N := by
  haveI := faithfullyFlat_K (k := k) (H := H)

  have hJ : glK m - 1 ∈ groupLikeSubalgebraAugmentationIdeal (N : Set (CharLat k H)) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := H) (groupLikeSubalgebraAugmentationIdeal (N : Set (CharLat k H))),
      Ideal.mem_comap, map_groupLikeSubalgebraAugmentationIdeal, map_sub, map_one]
    exact hm

  have h0 : ψ N (glK m - 1) = 0 := groupLikeSubalgebraAugmentationIdeal_le_ker N hJ
  rw [map_sub, map_one, apply_groupLike_eq_single_mkQ, AddMonoidAlgebra.one_def, sub_eq_zero] at h0
  have : N.mkQ m = 0 :=
    (Finsupp.single_left_inj one_ne_zero).mp (by simpa using congrArg AddMonoidAlgebra.coeff h0)
  rw [Submodule.mkQ_apply] at this
  exact (Submodule.Quotient.mk_eq_zero N).mp this

theorem moduleFinite_charLat [Algebra.FiniteType k H] : Module.Finite ℤ (CharLat k H) := by
  haveI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let e : Submodule ℤ (CharLat k H) ↪o Ideal H :=
    OrderEmbedding.ofMapLEIff (fun N => augI (N : Set (CharLat k H))) fun N₁ N₂ =>
      ⟨fun h m hm => mem_of_sub_one_mem_groupLikeAugmentationIdeal N₂ m (h (sub_one_mem_groupLikeAugmentationIdeal hm)),
        fun h => groupLikeAugmentationIdeal_mono h⟩
  haveI : WellFoundedGT (Submodule ℤ (CharLat k H)) := e.strictMono.wellFoundedGT
  haveI : IsNoetherian ℤ (CharLat k H) := isNoetherian_mk inferInstance
  infer_instance

theorem ringKrullDim_le_of_faithfullyFlat (A : Type*) (B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] : ringKrullDim A ≤ ringKrullDim B := by
  haveI : Algebra.HasGoingDown A B := inferInstance
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, hP⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) l.last
  haveI : P.asIdeal.LiesOver l.last.asIdeal := ⟨by rw [Ideal.under_def, ← hP]; rfl⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P.asIdeal
  calc (l.length : WithBot ℕ∞) = L.length := by rw [hlen]
    _ ≤ ⨆ (p : LTSeries (PrimeSpectrum B)), (p.length : WithBot ℕ∞) := le_iSup_iff.mpr fun b hb => hb L

theorem ringKrullDim_K [Module.Free ℤ (CharLat k H)] [Module.Finite ℤ (CharLat k H)] :
    ringKrullDim (K k H) = Module.finrank ℤ (CharLat k H) := by
  set r := Module.finrank ℤ (CharLat k H)
  let b : Module.Basis (Fin r) ℤ (CharLat k H) := Module.finBasis ℤ (CharLat k H)
  let e : CharLat k H ≃+ (Fin r → ℤ) := b.equivFun.toAddEquiv
  have h1 : ringKrullDim (K k H) = ringKrullDim (AddMonoidAlgebra k (CharLat k H)) :=
    ringKrullDim_eq_of_ringEquiv (AlgEquiv.ofInjective (φ k H) φ_injective).symm.toRingEquiv
  have h2 : ringKrullDim (AddMonoidAlgebra k (CharLat k H)) =
      ringKrullDim (AddMonoidAlgebra k (Fin r → ℤ)) :=
    ringKrullDim_eq_of_ringEquiv (AddMonoidAlgebra.domCongr k k e).toRingEquiv
  rw [h1, h2, AddMonoidAlgebra.ringKrullDim_pi_fin_int_eq]

theorem finrank_le_ringKrullDim [Algebra.FiniteType k H] [Module.Free ℤ (CharLat k H)]
    [Module.Finite ℤ (CharLat k H)] :
    (Module.finrank ℤ (CharLat k H) : WithBot ℕ∞) ≤ ringKrullDim H := by
  haveI := faithfullyFlat_K (k := k) (H := H)
  rw [← ringKrullDim_K (k := k) (H := H)]
  exact ringKrullDim_le_of_faithfullyFlat (K k H) H

end GroupAlgebra

end CharacterGroupRank

open CharacterGroupRank

theorem solution
    (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (h : ℕ)
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H)) :
    Module.Free ℤ (Additive (GroupLike k H)) ∧ Module.Finite ℤ (Additive (GroupLike k H)) ∧
      Module.finrank ℤ (Additive (GroupLike k H)) ≤ h := by
  haveI : Algebra.FiniteType k H := finiteType k H h hsm
  haveI : IsReduced H := isReduced k H h hsm
  haveI hfin : Module.Finite ℤ (CharLat k H) := moduleFinite_charLat
  haveI : IsMulTorsionFree (GroupLike k H) := isMulTorsionFree
  haveI hfree : Module.Free ℤ (CharLat k H) := Module.free_of_finite_type_torsion_free'
  refine ⟨hfree, hfin, ?_⟩
  have h1 := finrank_le_ringKrullDim (k := k) (H := H)
  have h2 := ringKrullDim_le k H h hsm
  exact_mod_cast h1.trans h2
end S_HopfAlgebra_free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
end FermatProofs
end
section
attribute [-instance] HopfAlgebra.HopfKerHopf.instHopfAlgebra HopfAlgebra.HopfKerHopf.instCoalgebra HopfAlgebra.HopfKerHopf.instIsCocomm HopfAlgebra.HopfKerHopf.instBialgebra
attribute [-simp] HopfAlgebra.HopfKerHopf.ι₂_comulK HopfAlgebra.HopfKerHopf.ι₃_tmul HopfAlgebra.HopfKerHopf.counitK_apply HopfAlgebra.HopfKerHopf.coe_antipodeK HopfAlgebra.HopfKerHopf.ι₂_tmul HopfAlgebra.HopfKerHopf.coe_antipode HopfAlgebra.HopfKerHopf.hopfKerVal_apply HopfAlgebra.HopfKerHopf.valL_apply HopfAlgebra.HopfKerHopf.ι₂_comul HopfAlgebra.canAlgHom_tmul HopfAlgebra.canMap_tmul

set_option autoImplicit false

universe u

theorem HopfAlgebra.free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
    (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (h : ℕ)
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H)) :
    Module.Free ℤ (Additive (GroupLike k H)) ∧ Module.Finite ℤ (Additive (GroupLike k H)) ∧
      Module.finrank ℤ (Additive (GroupLike k H)) ≤ h := by p2m_exact_reverting @_root_.FermatProofs.S_HopfAlgebra_free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension.solution
end
