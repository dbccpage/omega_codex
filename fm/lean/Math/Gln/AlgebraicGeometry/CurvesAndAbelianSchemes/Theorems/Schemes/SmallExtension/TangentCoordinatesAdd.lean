import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.SpecPushout
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SquareZeroDeformation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SquareZeroRelativeTangent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionPairRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.TangentCoordinatesOfPair
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.SmallExtensionTangentCoordinates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.TangentCoordinatesInChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.TangentOfPairUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeTangentPoints.FactorThroughOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeTangentPoints.TranslationNaturality
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_IsTangentOfPair_exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension

universe u

noncomputable section

namespace PTSumAux

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] (I : Ideal T')
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
  [IsCentralScalar (ResidueField T') V] [Module T' V] [IsScalarTower T' (ResidueField T') V]
  (ι : V →ₗ[T'] T')
  (C : Type u) [CommRing C] [Algebra T' C]

theorem mem_pairRing_zero_iff (d : C) :
    ((0 : C), d) ∈ pairRing I C ↔ d ∈ I.map (algebraMap T' C) := by
  rw [mem_pairRing]
  simp only [map_zero]
  rw [eq_comm, Ideal.Quotient.eq_zero_iff_mem]

theorem ringHom_pairRing_ext (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    {S : Type u} [Semiring S] (f g : pairRing I C →+* S)
    (hdiag : ∀ (a : C) (ha : (a, a) ∈ pairRing I C), f ⟨(a, a), ha⟩ = g ⟨(a, a), ha⟩)
    (hgen : ∀ (v : V) (c : C) (h : ((0 : C), algebraMap T' C (ι v) * c) ∈ pairRing I C),
      f ⟨((0 : C), algebraMap T' C (ι v) * c), h⟩ = g ⟨((0 : C), algebraMap T' C (ι v) * c), h⟩) : f = g := by
  classical
  have hz : ∀ (d : C) (hd : d ∈ I.map (algebraMap T' C)),
      f ⟨((0 : C), d), (mem_pairRing_zero_iff I C d).mpr hd⟩ = g ⟨((0 : C), d), (mem_pairRing_zero_iff I C d).mpr hd⟩ := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' : i ∈ LinearMap.range ι := by rw [hιI]; exact hi
      obtain ⟨w, rfl⟩ := hi'
      have hmem : ((0 : C), algebraMap T' C (ι w) * 1) ∈ pairRing I C := by
        rw [mul_one]; exact (mem_pairRing_zero_iff I C _).mpr (Ideal.mem_map_of_mem _ hi)
      have e : (⟨((0 : C), algebraMap T' C (ι w)), (mem_pairRing_zero_iff I C _).mpr
          (Ideal.subset_span ⟨ι w, hi, rfl⟩)⟩ : pairRing I C) = ⟨((0 : C), algebraMap T' C (ι w) * 1), hmem⟩ := by
        apply Subtype.ext; simp
      rw [e, hgen w 1 hmem]
    | zero =>
      have e : (⟨((0 : C), (0 : C)), (mem_pairRing_zero_iff I C _).mpr (Submodule.zero_mem _)⟩ : pairRing I C) = 0 :=
        Subtype.ext rfl
      rw [e, f.map_zero, g.map_zero]
    | add x y hx hy ihx ihy =>
      have e : (⟨((0 : C), x + y), (mem_pairRing_zero_iff I C _).mpr (Submodule.add_mem _ hx hy)⟩ : pairRing I C) =
          ⟨((0 : C), x), (mem_pairRing_zero_iff I C _).mpr hx⟩ + ⟨((0 : C), y), (mem_pairRing_zero_iff I C _).mpr hy⟩ :=
        Subtype.ext (by simp)
      rw [e, f.map_add, g.map_add, ihx, ihy]
    | smul c x hx ihx =>
      have hc : (c, c) ∈ pairRing I C := by rw [mem_pairRing]
      have e : (⟨((0 : C), c • x), (mem_pairRing_zero_iff I C _).mpr (Submodule.smul_mem _ c hx)⟩ : pairRing I C) =
          ⟨(c, c), hc⟩ * ⟨((0 : C), x), (mem_pairRing_zero_iff I C _).mpr hx⟩ :=
        Subtype.ext (by simp [smul_eq_mul])
      rw [e, f.map_mul, g.map_mul, hdiag c hc, ihx]
  apply RingHom.ext
  rintro ⟨⟨a, b⟩, hab⟩
  have hba : b - a ∈ I.map (algebraMap T' C) := by
    rw [mem_pairRing] at hab
    exact (Ideal.Quotient.eq.mp hab.symm)
  have haa : (a, a) ∈ pairRing I C := by rw [mem_pairRing]
  have e : (⟨(a, b), hab⟩ : pairRing I C) =
      ⟨(a, a), haa⟩ + ⟨((0 : C), b - a), (mem_pairRing_zero_iff I C _).mpr hba⟩ :=
    Subtype.ext (by simp)
  rw [e, f.map_add, g.map_add, hdiag a haa, hz (b - a) hba]

theorem schlessinger_unique (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (ϑ ϑ' : pairRing I C →+* thickening T' V C)
    (h : IsSchlessingerMap I V ι C ϑ) (h' : IsSchlessingerMap I V ι C ϑ') : ϑ = ϑ' :=
  ringHom_pairRing_ext I V ι C hιI (S := thickening T' V C) ϑ ϑ' (fun a ha => (h.1 a ha).trans (h'.1 a ha).symm)
    (fun v c hh => (h.2 v c hh).trans (h'.2 v c hh).symm)

theorem toReduction_eq_of_mem_pairRing (hI : I ≤ maximalIdeal T') {a b : C} (hab : (a, b) ∈ pairRing I C) :
    toReduction T' C a = toReduction T' C b := by
  have hle : I.map (algebraMap T' C) ≤ RingHom.ker (toReduction T' C) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (1 : ResidueField T') ⊗ₜ[T'] (algebraMap T' C t) = 0
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      mul_one, IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff t).mpr (hI ht),
      TensorProduct.zero_tmul]
  rw [mem_pairRing] at hab
  have h2 : a - b ∈ I.map (algebraMap T' C) := Ideal.Quotient.eq.mp hab
  have := hle h2
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this

section Tensor

variable (W : Type u) [AddCommGroup W] [Module (ResidueField T') W] [Module (ResidueField T')ᵐᵒᵖ W]
  [IsCentralScalar (ResidueField T') W]
  (W' : Type u) [AddCommGroup W'] [Module (ResidueField T') W'] [Module (ResidueField T')ᵐᵒᵖ W']
  [IsCentralScalar (ResidueField T') W']

variable (T') in

def proj : thickening T' W C →ₐ[ResidueField T'] (ResidueField T' ⊗[T'] C) :=
  Algebra.TensorProduct.lift (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
    ((Algebra.ofId (ResidueField T') (ResidueField T' ⊗[T'] C)).comp
      (TrivSqZeroExt.fstHom (ResidueField T') (ResidueField T') W))
    (fun _ _ => Commute.all _ _)

theorem proj_tmul (c : ResidueField T' ⊗[T'] C) (t : TrivSqZeroExt (ResidueField T') W) :
    proj T' C W (c ⊗ₜ t) = c * algebraMap (ResidueField T') (ResidueField T' ⊗[T'] C) t.fst := by
  rw [proj, Algebra.TensorProduct.lift_tmul]
  rfl

variable (T') in

def sigma : (ResidueField T' ⊗[T'] C) ⊗[ResidueField T'] W →ₗ[ResidueField T'] thickening T' W C :=
  TensorProduct.map LinearMap.id (TrivSqZeroExt.inrHom (ResidueField T') W)

theorem sigma_tmul (c : ResidueField T' ⊗[T'] C) (w : W) :
    sigma T' C W (c ⊗ₜ w) = c ⊗ₜ (TrivSqZeroExt.inr w : TrivSqZeroExt (ResidueField T') W) := by
  rw [sigma, TensorProduct.map_tmul]
  rfl

theorem vPart_tmul (c : ResidueField T' ⊗[T'] C) (t : TrivSqZeroExt (ResidueField T') W) :
    vPart T' W C (c ⊗ₜ t) = c ⊗ₜ t.snd := by
  rw [vPart, TensorProduct.map_tmul]
  rfl

theorem smul_tmul_one_eq (c : ResidueField T' ⊗[T'] C) (r : ResidueField T') :
    (c * algebraMap (ResidueField T') (ResidueField T' ⊗[T'] C) r) ⊗ₜ[ResidueField T'] (1 : TrivSqZeroExt (ResidueField T') W) =
      c ⊗ₜ (TrivSqZeroExt.inl r : TrivSqZeroExt (ResidueField T') W) := by
  rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TrivSqZeroExt.algebraMap_eq_inl]

theorem decomp (e : thickening T' W C) :
    Algebra.TensorProduct.includeLeftRingHom (proj T' C W e) + sigma T' C W (vPart T' W C e) = e := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul c t =>
    rw [proj_tmul, vPart_tmul, sigma_tmul, Algebra.TensorProduct.includeLeftRingHom_apply, smul_tmul_one_eq,
      ← TensorProduct.tmul_add, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]

variable (T') in

abbrev jmap (f : W' →ₗ[ResidueField T'] W) : thickening T' W' C →ₐ[ResidueField T'] thickening T' W C :=
  Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C)) (TrivSqZeroExt.map f)

theorem thickeningMap_tmul (f : W' →ₗ[ResidueField T'] W) (c : ResidueField T' ⊗[T'] C) (t : TrivSqZeroExt (ResidueField T') W') :
    jmap T' C W W' f (c ⊗ₜ t) = c ⊗ₜ TrivSqZeroExt.map f t := by
  rw [jmap, Algebra.TensorProduct.map_tmul]
  rfl

theorem map_inr (f : W' →ₗ[ResidueField T'] W) (w : W') :
    TrivSqZeroExt.map f (TrivSqZeroExt.inr w : TrivSqZeroExt (ResidueField T') W') = TrivSqZeroExt.inr (f w) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inr]
  · rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr]

theorem vPart_thickeningMap (f : W' →ₗ[ResidueField T'] W) (e : thickening T' W' C) :
    vPart T' W C (jmap T' C W W' f e) = LinearMap.lTensor (ResidueField T' ⊗[T'] C) f (vPart T' W' C e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul c t => rw [thickeningMap_tmul, vPart_tmul, vPart_tmul, LinearMap.lTensor_tmul, TrivSqZeroExt.snd_map]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem proj_thickeningMap (f : W' →ₗ[ResidueField T'] W) (e : thickening T' W' C) :
    proj T' C W (jmap T' C W W' f e) = proj T' C W' e := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul c t => rw [thickeningMap_tmul, proj_tmul, proj_tmul, TrivSqZeroExt.fst_map]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem thickeningMap_includeLeft (f : W' →ₗ[ResidueField T'] W) (c : ResidueField T' ⊗[T'] C) :
    jmap T' C W W' f (Algebra.TensorProduct.includeLeftRingHom c) = Algebra.TensorProduct.includeLeftRingHom c := by
  rw [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeLeftRingHom_apply, thickeningMap_tmul, map_one]

theorem thickeningMap_sigma (f : W' →ₗ[ResidueField T'] W) (m : (ResidueField T' ⊗[T'] C) ⊗[ResidueField T'] W') :
    jmap T' C W W' f (sigma T' C W' m) = sigma T' C W (LinearMap.lTensor (ResidueField T' ⊗[T'] C) f m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul c w => rw [sigma_tmul, thickeningMap_tmul, map_inr, LinearMap.lTensor_tmul, sigma_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Double

theorem lTensor_fst_mix (m₁ m₂ : (ResidueField T' ⊗[T'] C) ⊗[ResidueField T'] V) :
    LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.fst (ResidueField T') V V)
      (LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inl (ResidueField T') V V) m₁ + LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inr (ResidueField T') V V) m₂) = m₁ := by
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.fst_comp_inl, LinearMap.lTensor_id,
    ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.fst_comp_inr, LinearMap.lTensor_zero]
  simp

theorem lTensor_snd_mix (m₁ m₂ : (ResidueField T' ⊗[T'] C) ⊗[ResidueField T'] V) :
    LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.snd (ResidueField T') V V)
      (LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inl (ResidueField T') V V) m₁ + LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inr (ResidueField T') V V) m₂) = m₂ := by
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.snd_comp_inl, LinearMap.lTensor_zero,
    ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.snd_comp_inr, LinearMap.lTensor_id]
  simp

theorem eq_zero_of_lTensor_fst_snd (m : (ResidueField T' ⊗[T'] C) ⊗[ResidueField T'] (V × V))
    (h₁ : LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.fst (ResidueField T') V V) m = 0)
    (h₂ : LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.snd (ResidueField T') V V) m = 0) : m = 0 := by
  have hid : (LinearMap.inl (ResidueField T') V V).comp (LinearMap.fst (ResidueField T') V V) +
      (LinearMap.inr (ResidueField T') V V).comp (LinearMap.snd (ResidueField T') V V) = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    simp
  have : m = LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inl (ResidueField T') V V) (LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.fst (ResidueField T') V V) m) +
      LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inr (ResidueField T') V V) (LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.snd (ResidueField T') V V) m) := by
    conv_lhs => rw [← LinearMap.id_apply (R := ResidueField T') m, ← LinearMap.lTensor_id, ← hid]
    rw [LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
  rw [this, h₁, h₂, map_zero, map_zero, add_zero]

variable (T') in

abbrev Psi : thickening T' (V × V) C →+* thickening T' V C × thickening T' V C :=
  RingHom.prod (jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V)).toRingHom
    (jmap T' C V (V × V) (LinearMap.snd (ResidueField T') V V)).toRingHom

theorem Psi_eq_zero (e : thickening T' (V × V) C) (he : Psi T' V C e = 0) : e = 0 := by
  have h₁ : jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V) e = 0 := congrArg Prod.fst he
  have h₂ : jmap T' C V (V × V) (LinearMap.snd (ResidueField T') V V) e = 0 := congrArg Prod.snd he
  have hp : proj T' C (V × V) e = 0 := by
    rw [← proj_thickeningMap C V (V × V) (LinearMap.fst (ResidueField T') V V) e, h₁, map_zero]
  have hv : vPart T' (V × V) C e = 0 := by
    apply eq_zero_of_lTensor_fst_snd
    · rw [← vPart_thickeningMap, h₁, map_zero]
    · rw [← vPart_thickeningMap, h₂, map_zero]
  rw [← decomp C (V × V) e, hp, hv, map_zero, map_zero, add_zero]

theorem Psi_injective : Function.Injective (Psi T' V C) := fun a b h =>
  sub_eq_zero.1 (Psi_eq_zero V C (a - b) (by rw [map_sub, h, sub_self]))

theorem thickeningMap_add_eq_fst_add_snd_sub (e : thickening T' (V × V) C) :
    jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V) e =
      jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V) e + jmap T' C V (V × V) (LinearMap.snd (ResidueField T') V V) e -
        Algebra.TensorProduct.includeLeftRingHom (proj T' C (V × V) e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul c t =>
    rw [thickeningMap_tmul, thickeningMap_tmul, thickeningMap_tmul, proj_tmul, Algebra.TensorProduct.includeLeftRingHom_apply, smul_tmul_one_eq,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
    congr 1
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_map]
    · simp [TrivSqZeroExt.snd_map]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

end Double

end PTSumAux

namespace PTSumAux

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] (I : Ideal T')
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
  [IsCentralScalar (ResidueField T') V] [Module T' V] [IsScalarTower T' (ResidueField T') V]
  (ι : V →ₗ[T'] T')
  (C : Type u) [CommRing C] [Algebra T' C]

def tripleRing : Subring (pairRing I C × pairRing I C) :=
  RingHom.eqLocus ((pairSnd I C).comp (RingHom.fst (pairRing I C) (pairRing I C)))
    ((pairFst I C).comp (RingHom.snd (pairRing I C) (pairRing I C)))

def tripleToPairFstSnd : tripleRing I C →+* pairRing I C := (RingHom.fst _ _).comp (tripleRing I C).subtype

def tripleToPairSndThd : tripleRing I C →+* pairRing I C := (RingHom.snd _ _).comp (tripleRing I C).subtype

theorem mid_eq (p : tripleRing I C) :
    ((tripleToPairFstSnd I C p : pairRing I C) : C × C).2 = ((tripleToPairSndThd I C p : pairRing I C) : C × C).1 := p.2

def tripleToPairFstThd : tripleRing I C →+* pairRing I C :=
  (((RingHom.fst C C).comp ((pairRing I C).subtype.comp (tripleToPairFstSnd I C))).prod
    ((RingHom.snd C C).comp ((pairRing I C).subtype.comp (tripleToPairSndThd I C)))).codRestrict (pairRing I C) (fun p => by
      rw [mem_pairRing]
      exact ((mem_pairRing I C).1 (tripleToPairFstSnd I C p).2).trans
        (by rw [mid_eq]; exact (mem_pairRing I C).1 (tripleToPairSndThd I C p).2))

theorem pairFst_comp_tripleToPairFstThd : (pairFst I C).comp (tripleToPairFstThd I C) = (pairFst I C).comp (tripleToPairFstSnd I C) := RingHom.ext fun _ => rfl
theorem pairSnd_comp_tripleToPairFstThd : (pairSnd I C).comp (tripleToPairFstThd I C) = (pairSnd I C).comp (tripleToPairSndThd I C) := RingHom.ext fun _ => rfl

def midDiag (p : tripleRing I C) : pairRing I C :=
  ⟨(((tripleToPairSndThd I C p : pairRing I C) : C × C).1, ((tripleToPairSndThd I C p : pairRing I C) : C × C).1), by rw [mem_pairRing]⟩

theorem tripleToPairFstThd_eq (p : tripleRing I C) : tripleToPairFstThd I C p = tripleToPairFstSnd I C p + tripleToPairSndThd I C p - midDiag I C p := by
  obtain ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨b', c⟩, hbc⟩⟩, hp⟩ := p
  change b = b' at hp
  subst hp
  apply Subtype.ext
  change ((a, c) : C × C) = (a, b) + (b, c) - (b, b)
  ext <;> simp

def rhoP : T' →+* pairRing I C :=
  ((algebraMap T' C).prod (algebraMap T' C)).codRestrict (pairRing I C) (fun t => by rw [mem_pairRing]; rfl)

def rho3 : T' →+* tripleRing I C :=
  ((rhoP I C).prod (rhoP I C)).codRestrict (tripleRing I C) (fun t => by change _ = _; rfl)

theorem pairFst_comp_pairAlgebraMap : (pairFst I C).comp (rhoP I C) = algebraMap T' C := RingHom.ext fun _ => rfl
theorem pairSnd_comp_pairAlgebraMap : (pairSnd I C).comp (rhoP I C) = algebraMap T' C := RingHom.ext fun _ => rfl
theorem tripleToPairFstSnd_comp_rho3 : (tripleToPairFstSnd I C).comp (rho3 I C) = rhoP I C := RingHom.ext fun _ => rfl
theorem tripleToPairSndThd_comp_rho3 : (tripleToPairSndThd I C).comp (rho3 I C) = rhoP I C := RingHom.ext fun _ => rfl

theorem rhoP_apply (t : T') :
    rhoP I C t = ⟨(algebraMap T' C t, algebraMap T' C t), by rw [mem_pairRing]⟩ := Subtype.ext rfl

theorem proj_schlessinger_apply (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (ϑ : pairRing I C →+* thickening T' V C) (hϑ : IsSchlessingerMap I V ι C ϑ) (q : pairRing I C) :
    proj T' C V (ϑ q) = toReduction T' C ((q : C × C).1) := by
  have key : (proj T' C V).toRingHom.comp ϑ = (toReduction T' C).comp (pairFst I C) := by
    apply ringHom_pairRing_ext I V ι C hιI
    · intro a ha
      change proj T' C V (ϑ ⟨(a, a), ha⟩) = toReduction T' C a
      rw [hϑ.1 a ha, proj_tmul, TrivSqZeroExt.fst_one, map_one, mul_one]
    · intro v c h
      change proj T' C V (ϑ ⟨_, h⟩) = toReduction T' C 0
      rw [hϑ.2 v c h, proj_tmul, TrivSqZeroExt.fst_inr, map_zero, mul_zero, map_zero]
  exact congrArg (fun f : pairRing I C →+* ResidueField T' ⊗[T'] C => f q) key

def ThetaFun (ϑ : pairRing I C →+* thickening T' V C) (p : tripleRing I C) : thickening T' (V × V) C :=
  Algebra.TensorProduct.includeLeftRingHom (proj T' C V (ϑ (tripleToPairFstSnd I C p))) +
    sigma T' C (V × V)
      (LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inl (ResidueField T') V V) (vPart T' V C (ϑ (tripleToPairFstSnd I C p))) +
        LinearMap.lTensor (ResidueField T' ⊗[T'] C) (LinearMap.inr (ResidueField T') V V) (vPart T' V C (ϑ (tripleToPairSndThd I C p))))

theorem Psi_ThetaFun (hI : I ≤ maximalIdeal T') (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (ϑ : pairRing I C →+* thickening T' V C) (hϑ : IsSchlessingerMap I V ι C ϑ) (p : tripleRing I C) :
    Psi T' V C (ThetaFun I V C ϑ p) = (ϑ (tripleToPairFstSnd I C p), ϑ (tripleToPairSndThd I C p)) := by
  have hpr : proj T' C V (ϑ (tripleToPairFstSnd I C p)) = proj T' C V (ϑ (tripleToPairSndThd I C p)) := by
    rw [proj_schlessinger_apply I V ι C hιI ϑ hϑ (tripleToPairFstSnd I C p), proj_schlessinger_apply I V ι C hιI ϑ hϑ (tripleToPairSndThd I C p),
      ← mid_eq]
    exact toReduction_eq_of_mem_pairRing I C hI (tripleToPairFstSnd I C p).2
  apply Prod.ext
  · change jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V) (ThetaFun I V C ϑ p) = ϑ (tripleToPairFstSnd I C p)
    rw [ThetaFun, map_add, thickeningMap_includeLeft, thickeningMap_sigma, lTensor_fst_mix, decomp]
  · change jmap T' C V (V × V) (LinearMap.snd (ResidueField T') V V) (ThetaFun I V C ϑ p) = ϑ (tripleToPairSndThd I C p)
    rw [ThetaFun, map_add, thickeningMap_includeLeft, thickeningMap_sigma, lTensor_snd_mix, hpr, decomp]

def Theta (hI : I ≤ maximalIdeal T') (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (ϑ : pairRing I C →+* thickening T' V C) (hϑ : IsSchlessingerMap I V ι C ϑ) :
    tripleRing I C →+* thickening T' (V × V) C where
  toFun := ThetaFun I V C ϑ
  map_one' := Psi_injective V C (by
    rw [Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (tripleToPairFstSnd I C).map_one, (tripleToPairSndThd I C).map_one, ϑ.map_one, (Psi T' V C).map_one]; rfl)
  map_mul' p q := Psi_injective V C (by
    rw [Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (Psi T' V C).map_mul, Psi_ThetaFun I V ι C hI hιI ϑ hϑ,
      Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (tripleToPairFstSnd I C).map_mul, (tripleToPairSndThd I C).map_mul, ϑ.map_mul, ϑ.map_mul]; rfl)
  map_zero' := Psi_injective V C (by
    rw [Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (tripleToPairFstSnd I C).map_zero, (tripleToPairSndThd I C).map_zero, ϑ.map_zero, (Psi T' V C).map_zero]; rfl)
  map_add' p q := Psi_injective V C (by
    rw [Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (Psi T' V C).map_add, Psi_ThetaFun I V ι C hI hιI ϑ hϑ,
      Psi_ThetaFun I V ι C hI hιI ϑ hϑ, (tripleToPairFstSnd I C).map_add, (tripleToPairSndThd I C).map_add, ϑ.map_add, ϑ.map_add]; rfl)

section ThetaProps

variable (hI : I ≤ maximalIdeal T') (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
  (ϑ : pairRing I C →+* thickening T' V C) (hϑ : IsSchlessingerMap I V ι C ϑ)

theorem Theta_fst (p : tripleRing I C) :
    jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V) (Theta I V ι C hI hιI ϑ hϑ p) = ϑ (tripleToPairFstSnd I C p) :=
  congrArg Prod.fst (Psi_ThetaFun I V ι C hI hιI ϑ hϑ p)

theorem Theta_snd (p : tripleRing I C) :
    jmap T' C V (V × V) (LinearMap.snd (ResidueField T') V V) (Theta I V ι C hI hιI ϑ hϑ p) = ϑ (tripleToPairSndThd I C p) :=
  congrArg Prod.snd (Psi_ThetaFun I V ι C hI hιI ϑ hϑ p)

theorem Theta_add (p : tripleRing I C) :
    jmap T' C V (V × V) (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V)
      (Theta I V ι C hI hιI ϑ hϑ p) = ϑ (tripleToPairFstThd I C p) := by
  rw [thickeningMap_add_eq_fst_add_snd_sub, Theta_fst, Theta_snd,
    ← proj_thickeningMap C V (V × V) (LinearMap.snd (ResidueField T') V V) (Theta I V ι C hI hιI ϑ hϑ p), Theta_snd,
    proj_schlessinger_apply I V ι C hιI ϑ hϑ (tripleToPairSndThd I C p), tripleToPairFstThd_eq, map_sub, map_add]
  congr 1
  rw [Algebra.TensorProduct.includeLeftRingHom_apply]
  exact (hϑ.1 _ _).symm

theorem theta_tripleAlgebraMap (t : T') :
    Theta I V ι C hI hιI ϑ hϑ (rho3 I C t) =
      (1 : ResidueField T' ⊗[T'] C) ⊗ₜ (TrivSqZeroExt.inl (residue T' t) : TrivSqZeroExt (ResidueField T') (V × V)) := by
  have h12 : tripleToPairFstSnd I C (rho3 I C t) = ⟨(algebraMap T' C t, algebraMap T' C t), by rw [mem_pairRing]⟩ := Subtype.ext rfl
  have h23 : tripleToPairSndThd I C (rho3 I C t) = ⟨(algebraMap T' C t, algebraMap T' C t), by rw [mem_pairRing]⟩ := Subtype.ext rfl
  have hred : toReduction T' C (algebraMap T' C t) =
      algebraMap (ResidueField T') (ResidueField T' ⊗[T'] C) (residue T' t) := by
    change (1 : ResidueField T') ⊗ₜ[T'] algebraMap T' C t = algebraMap (ResidueField T') (ResidueField T' ⊗[T'] C) (residue T' t)
    rw [Algebra.algebraMap_eq_smul_one (A := C) t, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      IsLocalRing.ResidueField.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  change ThetaFun I V C ϑ (rho3 I C t) = _
  rw [ThetaFun, h12, h23, hϑ.1, proj_tmul, vPart_tmul, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, map_one, mul_one,
    TensorProduct.tmul_zero, map_zero, map_zero, add_zero, map_zero, add_zero, Algebra.TensorProduct.includeLeftRingHom_apply,
    hred, ← one_mul (algebraMap (ResidueField T') (ResidueField T' ⊗[T'] C) (residue T' t)), smul_tmul_one_eq]

end ThetaProps

end PTSumAux

open PTSumAux in
theorem solution
    {T' : Type u} [CommRing T'] [IsLocalRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u v x : Spec (CommRingCat.of C) ⟶ Y)
    (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hx : x ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (w₁ w₂ : Spec (CommRingCat.of (thickening T' V C)) ⟶ Y)
    (h₁ : IsTangentOfPair I V ι C u v w₁) (h₂ : IsTangentOfPair I V ι C v x w₂) :
    ∃ W : Spec (CommRingCat.of (thickening T' (V × V) C)) ⟶ Y,
      W ≫ qY = RelTangentPoints.base (V × V) (thickeningSnd T' (V × V) C) ≫ Spec.map (CommRingCat.ofHom (residue T')) ∧
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V))).toRingHom) ≫ W = w₁ ∧
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.snd (ResidueField T') V V))).toRingHom) ≫ W = w₂ ∧
      IsTangentOfPair I V ι C u x
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V))).toRingHom) ≫ W) := by
  classical
  obtain ⟨ϑ, hϑ, φ₁, hφ₁u, hφ₁v, rfl⟩ := h₁
  obtain ⟨ϑ₂, hϑ₂, φ₂, hφ₂v, hφ₂x, rfl⟩ := h₂
  obtain rfl : ϑ = ϑ₂ := schlessinger_unique I V ι C hιI ϑ ϑ₂ hϑ hϑ₂
  have hI2 : I ^ 2 = ⊥ := by
    rw [pow_two]
    exact le_bot_iff.mp ((Ideal.mul_mono_right hI).trans hsmall.le)
  have hsq : ∀ b ∈ I.map (algebraMap T' C), b ^ 2 = 0 := by
    intro b hb
    have := Ideal.pow_mem_pow hb 2
    rwa [← Ideal.map_pow, hI2, Ideal.map_bot, Ideal.mem_bot] at this

  let q : CommRingCat.of C ⟶ CommRingCat.of (C ⧸ I.map (algebraMap T' C)) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))
  have H : IsPullback (CommRingCat.ofHom (pairFst I C)) (CommRingCat.ofHom (pairSnd I C)) q q :=
    IsPullback.of_isLimit (CommRingCat.pullbackConeIsLimit q q)
  have hnilq : ∀ y ∈ RingHom.ker q.hom, IsNilpotent y := by
    intro y hy
    have hy' : y ∈ I.map (algebraMap T' C) := by
      simpa [q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using hy
    exact ⟨2, hsq y hy'⟩
  have HP := AlgebraicGeometry.isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent H
    Ideal.Quotient.mk_surjective hnilq
  have hρ : Spec.map (CommRingCat.ofHom (algebraMap T' C)) =
      Spec.map (CommRingCat.ofHom (pairFst I C)) ≫ Spec.map (CommRingCat.ofHom (rhoP I C)) := by
    rw [← Spec.map_comp]; rfl
  have hρ' : Spec.map (CommRingCat.ofHom (algebraMap T' C)) =
      Spec.map (CommRingCat.ofHom (pairSnd I C)) ≫ Spec.map (CommRingCat.ofHom (rhoP I C)) := by
    rw [← Spec.map_comp]; rfl
  have hφ₁q : φ₁ ≫ qY = Spec.map (CommRingCat.ofHom (rhoP I C)) := by
    apply HP.hom_ext
    · rw [← Category.assoc, hφ₁u, hu, hρ]
    · rw [← Category.assoc, hφ₁v, hv, hρ']
  have hφ₂q : φ₂ ≫ qY = Spec.map (CommRingCat.ofHom (rhoP I C)) := by
    apply HP.hom_ext
    · rw [← Category.assoc, hφ₂v, hv, hρ]
    · rw [← Category.assoc, hφ₂x, hx, hρ']

  have H3 : IsPullback (CommRingCat.ofHom (tripleToPairFstSnd I C)) (CommRingCat.ofHom (tripleToPairSndThd I C))
      (CommRingCat.ofHom (pairSnd I C)) (CommRingCat.ofHom (pairFst I C)) :=
    IsPullback.of_isLimit (CommRingCat.pullbackConeIsLimit (CommRingCat.ofHom (pairSnd I C)) (CommRingCat.ofHom (pairFst I C)))
  have hsurj : Function.Surjective (CommRingCat.ofHom (pairFst I C)).hom := by
    intro c
    exact ⟨⟨(c, c), by rw [mem_pairRing]⟩, rfl⟩
  have hnil : ∀ y ∈ RingHom.ker (CommRingCat.ofHom (pairFst I C)).hom, IsNilpotent y := by
    rintro ⟨⟨a, b⟩, hab⟩ hy
    have ha : a = 0 := hy
    subst ha
    have hb : b ∈ I.map (algebraMap T' C) := (mem_pairRing_zero_iff I C b).1 hab
    refine ⟨2, Subtype.ext ?_⟩
    change ((0 : C), b) ^ 2 = 0
    rw [Prod.ext_iff]
    simp [hsq b hb]
  have HP3 := AlgebraicGeometry.isPushout_specMap_of_isPullback_of_surjective_of_isNilpotent H3 hsurj hnil
  let Φ : Spec (CommRingCat.of (tripleRing I C)) ⟶ Y := HP3.desc φ₁ φ₂ (hφ₁v.trans hφ₂v.symm)
  have hΦ1 : Spec.map (CommRingCat.ofHom (tripleToPairFstSnd I C)) ≫ Φ = φ₁ := HP3.inl_desc _ _ _
  have hΦ2 : Spec.map (CommRingCat.ofHom (tripleToPairSndThd I C)) ≫ Φ = φ₂ := HP3.inr_desc _ _ _
  have hΦq : Φ ≫ qY = Spec.map (CommRingCat.ofHom (rho3 I C)) := by
    apply HP3.hom_ext
    · rw [← Category.assoc, hΦ1, hφ₁q, ← Spec.map_comp]; rfl
    · rw [← Category.assoc, hΦ2, hφ₂q, ← Spec.map_comp]; rfl

  let Θ : tripleRing I C →+* thickening T' (V × V) C := Theta I V ι C hI hιI ϑ hϑ
  have eF : CommRingCat.ofHom Θ ≫ CommRingCat.ofHom (R := thickening T' (V × V) C) (S := thickening T' V C) (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V))).toRingHom =
      CommRingCat.ofHom (tripleToPairFstSnd I C) ≫ CommRingCat.ofHom ϑ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    exact Theta_fst I V ι C hI hιI ϑ hϑ p
  have eS : CommRingCat.ofHom Θ ≫ CommRingCat.ofHom (R := thickening T' (V × V) C) (S := thickening T' V C) (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.snd (ResidueField T') V V))).toRingHom =
      CommRingCat.ofHom (tripleToPairSndThd I C) ≫ CommRingCat.ofHom ϑ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    exact Theta_snd I V ι C hI hιI ϑ hϑ p
  have eA : CommRingCat.ofHom Θ ≫ CommRingCat.ofHom (R := thickening T' (V × V) C) (S := thickening T' V C) (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V))).toRingHom =
      CommRingCat.ofHom (tripleToPairFstThd I C) ≫ CommRingCat.ofHom ϑ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    exact Theta_add I V ι C hI hιI ϑ hϑ p
  have eQ : CommRingCat.ofHom (rho3 I C) ≫ CommRingCat.ofHom Θ =
      (CommRingCat.ofHom (residue T') ≫ CommRingCat.ofHom (algebraMap (ResidueField T') (TrivSqZeroExt (ResidueField T') (V × V)))) ≫
        CommRingCat.ofHom (R := TrivSqZeroExt (ResidueField T') (V × V)) (S := thickening T' (V × V) C)
          (Algebra.TensorProduct.includeRight (R := ResidueField T') (A := ResidueField T' ⊗[T'] C)
          (B := TrivSqZeroExt (ResidueField T') (V × V))).toRingHom := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro t
    change Θ (rho3 I C t) = Algebra.TensorProduct.includeRight (algebraMap (ResidueField T') (TrivSqZeroExt (ResidueField T') (V × V)) (residue T' t))
    rw [Algebra.TensorProduct.includeRight_apply, TrivSqZeroExt.algebraMap_eq_inl]
    exact theta_tripleAlgebraMap I V ι C hI hιI ϑ hϑ t
  refine ⟨Spec.map (CommRingCat.ofHom Θ) ≫ Φ, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hΦq, ← Spec.map_comp, eQ, RelTangentPoints.base, thickeningSnd, SquareZero.toBase, Spec.map_comp,
      Spec.map_comp, Category.assoc]
  · rw [← Category.assoc, ← Spec.map_comp, eF, Spec.map_comp, Category.assoc, hΦ1]
  · rw [← Category.assoc, ← Spec.map_comp, eS, Spec.map_comp, Category.assoc, hΦ2]
  · refine ⟨ϑ, hϑ, Spec.map (CommRingCat.ofHom (tripleToPairFstThd I C)) ≫ Φ, ?_, ?_, ?_⟩
    · have e : CommRingCat.ofHom (tripleToPairFstThd I C) ≫ CommRingCat.ofHom (pairFst I C) =
          CommRingCat.ofHom (tripleToPairFstSnd I C) ≫ CommRingCat.ofHom (pairFst I C) := by
        apply CommRingCat.hom_ext
        exact pairFst_comp_tripleToPairFstThd I C
      rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc, hΦ1, hφ₁u]
    · have e : CommRingCat.ofHom (tripleToPairFstThd I C) ≫ CommRingCat.ofHom (pairSnd I C) =
          CommRingCat.ofHom (tripleToPairSndThd I C) ≫ CommRingCat.ofHom (pairSnd I C) := by
        apply CommRingCat.hom_ext
        exact pairSnd_comp_tripleToPairFstThd I C
      rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc, hΦ2, hφ₂x]
    · rw [← Category.assoc, ← Spec.map_comp, eA, Spec.map_comp, Category.assoc]

end
end S_AlgebraicGeometry_SmallExtension_IsTangentOfPair_exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.SmallExtension.tensorToDualHom_tmul

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension

universe u
theorem AlgebraicGeometry.SmallExtension.IsTangentOfPair.exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add
    {T' : Type u} [CommRing T'] [IsLocalRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u v x : Spec (CommRingCat.of C) ⟶ Y)
    (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hx : x ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (w₁ w₂ : Spec (CommRingCat.of (thickening T' V C)) ⟶ Y)
    (h₁ : IsTangentOfPair I V ι C u v w₁) (h₂ : IsTangentOfPair I V ι C v x w₂) :
    ∃ W : Spec (CommRingCat.of (thickening T' (V × V) C)) ⟶ Y,
      W ≫ qY = RelTangentPoints.base (V × V) (thickeningSnd T' (V × V) C) ≫ Spec.map (CommRingCat.ofHom (residue T')) ∧
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V))).toRingHom) ≫ W = w₁ ∧
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.snd (ResidueField T') V V))).toRingHom) ≫ W = w₂ ∧
      IsTangentOfPair I V ι C u x
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
          (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V))).toRingHom) ≫ W) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_IsTangentOfPair_exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_tangentCoords_comp_map_add_eq_add

set_option autoImplicit false

open TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension

universe u

namespace TrivSqZeroExtTangentPartMap
open AlgebraicGeometry.SmallExtension

variable {T' : Type u} [CommRing T'] [IsLocalRing T']
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V] [IsCentralScalar (ResidueField T') V]
  (C : Type u) [CommRing C] [Algebra T' C]

theorem vPart_map (h : (V × V) →ₗ[ResidueField T'] V) (e : thickening T' (V × V) C) :
    vPart T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C)) (TrivSqZeroExt.map h)) e) =
      TensorProduct.map LinearMap.id (h ∘ₗ TrivSqZeroExt.sndHom (ResidueField T') (V × V)) e := by
  induction e using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul]
    show (TensorProduct.map LinearMap.id (TrivSqZeroExt.sndHom (ResidueField T') V)) (_ ⊗ₜ _) = _
    rw [TensorProduct.map_tmul]
    congr 1
    show (TrivSqZeroExt.map h x).snd = h x.snd
    exact TrivSqZeroExt.snd_map h x
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem vPart_map' (h : (V × V) →ₗ[ResidueField T'] V) (e : thickening T' (V × V) C) :
    vPart T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C)) (TrivSqZeroExt.map h)).toRingHom e) =
      TensorProduct.map LinearMap.id (h ∘ₗ TrivSqZeroExt.sndHom (ResidueField T') (V × V)) e :=
  vPart_map V C h e

end TrivSqZeroExtTangentPartMap

open AlgebraicGeometry.SmallExtension

theorem solution
    {T' : Type u} [CommRing T'] [IsLocalRing T']
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V]
    (C : Type u) [CommRing C] [Algebra T' C]
    {A : Type u} [CommRing A] (ψ : A →+* thickening T' (V × V) C) :
    tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V))).toRingHom.comp ψ) =
      tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V))).toRingHom.comp ψ) +
      tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.snd (ResidueField T') V V))).toRingHom.comp ψ) := by
  funext a
  show tensorToDualHom _ _ _ (vPart T' V C _) = tensorToDualHom _ _ _ (vPart T' V C _) + tensorToDualHom _ _ _ (vPart T' V C _)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
  rw [TrivSqZeroExtTangentPartMap.vPart_map', TrivSqZeroExtTangentPartMap.vPart_map', TrivSqZeroExtTangentPartMap.vPart_map', LinearMap.add_comp, TensorProduct.map_add_right, LinearMap.add_apply, map_add]
end S_AlgebraicGeometry_SmallExtension_tangentCoords_comp_map_add_eq_add
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension

universe u
theorem AlgebraicGeometry.SmallExtension.tangentCoords_comp_map_add_eq_add
    {T' : Type u} [CommRing T'] [IsLocalRing T']
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V]
    (C : Type u) [CommRing C] [Algebra T' C]
    {A : Type u} [CommRing A] (ψ : A →+* thickening T' (V × V) C) :
    tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V + LinearMap.snd (ResidueField T') V V))).toRingHom.comp ψ) =
      tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.fst (ResidueField T') V V))).toRingHom.comp ψ) +
      tangentCoords T' V C ((Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C))
        (TrivSqZeroExt.map (LinearMap.snd (ResidueField T') V V))).toRingHom.comp ψ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_tangentCoords_comp_map_add_eq_add.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_isTangentCoordsOfPairAt_add

set_option autoImplicit false
set_option linter.unusedSectionVars false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_SmallExtension_isTangentCoordsOfPairAt_add.AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension FermatProofs.S_AlgebraicGeometry_SmallExtension_isTangentCoordsOfPairAt_add.AlgebraicGeometry.SmallExtension NeronModelInfra GoodReductionJacobian"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom Spec Spec.map Scheme Scheme.Hom.comp_appTop Flat IsAffineOpen Scheme.ΓSpecIso_naturality SquareZero.specMap SquareZero.specMap_toBase SquareZero.basePoint_specMap SquareZero.zeroSection SquareZero.zeroSection_fst SquareZero.zeroSection_snd RelTangentPoints SquareZero.zeroSection_snd_assoc RelTangentPoints.base RelTangentPoints.translate RelTangentPoints.existsUnique_comp_openInclusion_eq RelTangentPoints.comp_translate_eq_translate_comp"
namespace SmallExtension
p2m_export "AlgebraicGeometry.SmallExtension" "thickening IsTangentOfPair reductionBase thickeningFst thickeningSnd thickening_isPullback chartRingHom IsTangentCoordsOfPairAt existsUnique_isTangentOfPair_of_flat IsTangentOfPair.exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add tangentCoords_comp_map_add_eq_add"
namespace CoordsAddAux
p2m_open "AlgebraicGeometry.SmallExtension AlgebraicGeometry"

variable {T' : Type u} [CommRing T'] [IsLocalRing T']
  (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
  [IsCentralScalar (ResidueField T') V] [Module T' V] [IsScalarTower T' (ResidueField T') V]
  (C : Type u) [CommRing C] [Algebra T' C]

variable (T') in

abbrev jmap (f : (V × V) →ₗ[ResidueField T'] V) :
    thickening T' (V × V) C →ₐ[ResidueField T'] thickening T' V C :=
  Algebra.TensorProduct.map (AlgHom.id (ResidueField T') (ResidueField T' ⊗[T'] C)) (TrivSqZeroExt.map f)

variable (T') in

abbrev jSpec (f : (V × V) →ₗ[ResidueField T'] V) :
    Spec (CommRingCat.of (thickening T' V C)) ⟶ Spec (CommRingCat.of (thickening T' (V × V) C)) :=
  Spec.map (CommRingCat.ofHom (jmap T' V C f).toRingHom)

theorem jSpec_thickeningFst (f : (V × V) →ₗ[ResidueField T'] V) :
    jSpec T' V C f ≫ thickeningFst T' (V × V) C = thickeningFst T' V C := by
  rw [jSpec, thickeningFst, thickeningFst, ← Spec.map_comp]
  congr 1
  all_goals
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change jmap T' V C f (Algebra.TensorProduct.includeLeftRingHom c) = Algebra.TensorProduct.includeLeftRingHom c
    simp [Algebra.TensorProduct.includeLeftRingHom_apply, jmap, Algebra.TensorProduct.map_tmul]

theorem jSpec_thickeningSnd (f : (V × V) →ₗ[ResidueField T'] V) :
    jSpec T' V C f ≫ thickeningSnd T' (V × V) C = thickeningSnd T' V C ≫ SquareZero.specMap (ResidueField T') f := by
  rw [jSpec, thickeningSnd, thickeningSnd, SquareZero.specMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem jSpec_base (f : (V × V) →ₗ[ResidueField T'] V) :
    jSpec T' V C f ≫ RelTangentPoints.base (V × V) (thickeningSnd T' (V × V) C) =
      RelTangentPoints.base V (thickeningSnd T' V C) := by
  rw [RelTangentPoints.base, RelTangentPoints.base, ← Category.assoc, jSpec_thickeningSnd, Category.assoc,
    SquareZero.specMap_toBase]

theorem zeroSection_jSpec (f : (V × V) →ₗ[ResidueField T'] V) :
    SquareZero.zeroSection V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C) ≫
        jSpec T' V C f =
      SquareZero.zeroSection (V × V) (reductionBase T' C) (thickeningFst T' (V × V) C) (thickeningSnd T' (V × V) C)
        (thickening_isPullback (V × V) C) := by
  apply (thickening_isPullback (V × V) C).hom_ext
  · rw [Category.assoc, jSpec_thickeningFst, SquareZero.zeroSection_fst, SquareZero.zeroSection_fst]
  · rw [Category.assoc, jSpec_thickeningSnd, SquareZero.zeroSection_snd_assoc, SquareZero.zeroSection_snd,
      SquareZero.basePoint_specMap]

theorem chartRingHom_jSpec_comp {Ak : Scheme.{u}} (Ue : Ak.Opens) (f : (V × V) →ₗ[ResidueField T'] V)
    (w : Spec (CommRingCat.of (thickening T' (V × V) C)) ⟶ (Ue : Scheme.{u})) :
    chartRingHom V C Ue (jSpec T' V C f ≫ w) = (jmap T' V C f).toRingHom.comp (chartRingHom (V × V) C Ue w) := by
  simp only [chartRingHom, jSpec, Scheme.Hom.comp_appTop, Category.assoc]
  rw [Scheme.ΓSpecIso_naturality]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rfl

end AlgebraicGeometry.SmallExtension.CoordsAddAux

end

open AlgebraicGeometry.SmallExtension.CoordsAddAux in
theorem solution
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C] [Module.Flat T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u v x : Spec (CommRingCat.of C) ⟶ Y)
    (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hx : x ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (huv : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ u
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v)
    (hvx : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ x)
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') xk)
    (ak : Ak ⟶ Y) (hak : IsPullback ak xk qY (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
    (c₁ c₂ c₃ : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C)))
    (h₁ : IsTangentCoordsOfPairAt I V ι C u v xk Lk ak Ue c₁)
    (h₂ : IsTangentCoordsOfPairAt I V ι C v x xk Lk ak Ue c₂)
    (h₃ : IsTangentCoordsOfPairAt I V ι C u x xk Lk ak Ue c₃) :
    c₃ = c₁ + c₂ := by
  obtain ⟨a0, ha0, a1, hat, hatr, hac⟩ := h₁
  obtain ⟨b0, hb0, b1, hbt, hbtr, hbc⟩ := h₂
  obtain ⟨c0, hc0, c1, hct, hctr, hcc⟩ := h₃

  let k := ResidueField T'
  let fst : (V × V) →ₗ[k] V := LinearMap.fst k V V
  let snd : (V × V) →ₗ[k] V := LinearMap.snd k V V
  let add : (V × V) →ₗ[k] V := LinearMap.fst k V V + LinearMap.snd k V V

  obtain ⟨W, hWq, hW1, hW2, hW3⟩ :=
    IsTangentOfPair.exists_comp_map_fst_eq_and_isTangentOfPair_comp_map_add I hI hsmall V ι hιI C qY u v x hu hv hx
      (a0 ≫ ak) (b0 ≫ ak) hat hbt
  change jSpec T' V C fst ≫ W = a0 ≫ ak at hW1
  change jSpec T' V C snd ≫ W = b0 ≫ ak at hW2
  change IsTangentOfPair I V ι C u x (jSpec T' V C add ≫ W) at hW3

  have hux : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ u
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ x := huv.trans hvx
  have hW3' : jSpec T' V C add ≫ W = c0 ≫ ak :=
    (existsUnique_isTangentOfPair_of_flat I hI hsmall V ι hι hιI C qY u hu x hx hux).unique hW3 hct

  let W₀ : Spec (CommRingCat.of (thickening T' (V × V) C)) ⟶ Ak :=
    hak.lift W (RelTangentPoints.base (V × V) (thickeningSnd T' (V × V) C)) hWq
  have hW₀a : W₀ ≫ ak = W := hak.lift_fst _ _ _
  have hW₀x : W₀ ≫ xk = RelTangentPoints.base (V × V) (thickeningSnd T' (V × V) C) := hak.lift_snd _ _ _
  have r1 : jSpec T' V C fst ≫ W₀ = a0 :=
    hak.hom_ext (by rw [Category.assoc, hW₀a, hW1]) (by rw [Category.assoc, hW₀x, jSpec_base, ha0])
  have r2 : jSpec T' V C snd ≫ W₀ = b0 :=
    hak.hom_ext (by rw [Category.assoc, hW₀a, hW2]) (by rw [Category.assoc, hW₀x, jSpec_base, hb0])
  have r3 : jSpec T' V C add ≫ W₀ = c0 :=
    hak.hom_ext (by rw [Category.assoc, hW₀a, hW3']) (by rw [Category.assoc, hW₀x, jSpec_base, hc0])

  let T := RelTangentPoints.translate xk Lk (V × V) (reductionBase T' C) (thickeningFst T' (V × V) C)
    (thickeningSnd T' (V × V) C) (thickening_isPullback (V × V) C) W₀ hW₀x
  obtain ⟨T₁, hT₁⟩ := (RelTangentPoints.existsUnique_comp_openInclusion_eq xk (Lk.one (𝟙 _)).1 (V × V) (reductionBase T' C)
    (thickeningFst T' (V × V) C) (thickeningSnd T' (V × V) C) (thickening_isPullback (V × V) C) T Ue e₁ he₁).exists

  have key : ∀ (f : (V × V) →ₗ[k] V) (w0 : Spec (CommRingCat.of (thickening T' V C)) ⟶ Ak)
      (hw0 : w0 ≫ xk = RelTangentPoints.base V (thickeningSnd T' V C))
      (w1 : Spec (CommRingCat.of (thickening T' V C)) ⟶ (Ue : Scheme.{u})),
      jSpec T' V C f ≫ W₀ = w0 →
      w1 ≫ Ue.ι = (RelTangentPoints.translate xk Lk V (reductionBase T' C) (thickeningFst T' V C) (thickeningSnd T' V C)
                  (thickening_isPullback V C) w0 hw0).1 →
      jSpec T' V C f ≫ T₁ = w1 := by
    intro f w0 hw0 w1 hr hw1
    have htr : jSpec T' V C f ≫ T.1 = (RelTangentPoints.translate xk Lk V (reductionBase T' C) (thickeningFst T' V C)
        (thickeningSnd T' V C) (thickening_isPullback V C) w0 hw0).1 :=
      RelTangentPoints.comp_translate_eq_translate_comp xk Lk V (V × V) (reductionBase T' C) (reductionBase T' C)
        (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C)
        (thickeningFst T' (V × V) C) (thickeningSnd T' (V × V) C) (thickening_isPullback (V × V) C)
        (𝟙 _) (Category.id_comp _) (jSpec T' V C f) (by rw [jSpec_thickeningFst, Category.comp_id])
        (by rw [zeroSection_jSpec, Category.id_comp]) W₀ hW₀x w0 hw0 hr
    exact (RelTangentPoints.existsUnique_comp_openInclusion_eq xk (Lk.one (𝟙 _)).1 V (reductionBase T' C)
      (thickeningFst T' V C) (thickeningSnd T' V C) (thickening_isPullback V C) _ Ue e₁ he₁).unique
      (by rw [Category.assoc, hT₁, htr]) hw1
  have e1 : jSpec T' V C fst ≫ T₁ = a1 := key fst a0 ha0 a1 r1 hatr
  have e2 : jSpec T' V C snd ≫ T₁ = b1 := key snd b0 hb0 b1 r2 hbtr
  have e3 : jSpec T' V C add ≫ T₁ = c1 := key add c0 hc0 c1 r3 hctr

  rw [hac, hbc, hcc, ← e1, ← e2, ← e3, chartRingHom_jSpec_comp, chartRingHom_jSpec_comp, chartRingHom_jSpec_comp]
  exact tangentCoords_comp_map_add_eq_add V C (chartRingHom (V × V) C Ue T₁)
end S_AlgebraicGeometry_SmallExtension_isTangentCoordsOfPairAt_add
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing AlgebraicGeometry.SmallExtension
  NeronModelInfra GoodReductionJacobian

universe u
theorem AlgebraicGeometry.SmallExtension.isTangentCoordsOfPairAt_add
    {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    (I : Ideal T') (hI : I ≤ maximalIdeal T') (hsmall : I * maximalIdeal T' = ⊥)
    (V : Type u) [AddCommGroup V] [Module (ResidueField T') V] [Module (ResidueField T')ᵐᵒᵖ V]
    [IsCentralScalar (ResidueField T') V] [Module.Finite (ResidueField T') V]
    [Module T' V] [IsScalarTower T' (ResidueField T') V]
    (ι : V →ₗ[T'] T') (hι : Function.Injective ι) (hιI : LinearMap.range ι = Submodule.restrictScalars T' I)
    (C : Type u) [CommRing C] [Algebra T' C] [Module.Flat T' C]
    {Y : Scheme.{u}} (qY : Y ⟶ Spec (CommRingCat.of T'))
    (u v x : Spec (CommRingCat.of C) ⟶ Y)
    (hu : u ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hv : v ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (hx : x ≫ qY = Spec.map (CommRingCat.ofHom (algebraMap T' C)))
    (huv : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ u
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v)
    (hvx : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ v
      = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T' C)))) ≫ x)
    {Ak : Scheme.{u}} (xk : Ak ⟶ Spec (CommRingCat.of (ResidueField T'))) (Lk : RelativeGroupLaw (ResidueField T') xk)
    (ak : Ak ⟶ Y) (hak : IsPullback ak xk qY (Spec.map (CommRingCat.ofHom (residue T'))))
    (Ue : Ak.Opens) (hUe : IsAffineOpen Ue)
    (e₁ : Spec (CommRingCat.of (ResidueField T')) ⟶ (Ue : Scheme.{u})) (he₁ : e₁ ≫ Ue.ι = (Lk.one (𝟙 _)).1)
    (c₁ c₂ c₃ : Γ(Ak, Ue) → (Module.Dual (ResidueField T') V →ₗ[ResidueField T'] (ResidueField T' ⊗[T'] C)))
    (h₁ : IsTangentCoordsOfPairAt I V ι C u v xk Lk ak Ue c₁)
    (h₂ : IsTangentCoordsOfPairAt I V ι C v x xk Lk ak Ue c₂)
    (h₃ : IsTangentCoordsOfPairAt I V ι C u x xk Lk ak Ue c₃) :
    c₃ = c₁ + c₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_isTangentCoordsOfPairAt_add.solution
end
