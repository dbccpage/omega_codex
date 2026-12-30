import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.EtaleChart
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Computability.ClosureRules

section

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : AlgNumberField}

def IsGeometricHom {A : Variety K} {B : Variety F} (φ : GeometricPoint A →+ GeometricPoint B) :
    Prop :=
  ∃ f : pullback A.X.hom (specMorphism (algebraMap K AlgNumbers)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMorphism (algebraMap F AlgNumbers) ∧
    ∀ (P : GeometricPoint A) (s : Spec (.of AlgNumbers) ⟶ pullback A.X.hom
      (specMorphism (algebraMap K AlgNumbers))),
      s ≫ pullback.fst _ _ = P.toSchemeHom → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).toSchemeHom = s ≫ f

structure IsRationalHom {A B : Variety K} (φ : GeometricPoint A →+ GeometricPoint B) : Prop where
  alg : IsGeometricHom φ
  smul : ∀ (g : AbsGalois K) P, φ (g • P) = g • φ P

attribute [instance] PlaceAbove.prime

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : AlgNumberField}

def ExponentialConjugate : Prop :=
  ∀ (K : AlgNumberField) (X : Variety K) (U : X.X.left.Opens) (t : Fin (varietyDimension X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (varietyDimension X) → ℂ) →+ ValuedPoint X σ), IsExponential t u →
    ∃ v : (Fin (varietyDimension X) → ℂ) →+ ValuedPoint X τ, IsExponential t v

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : AlgNumberField}

theorem isAlgebraicMap_iff_exists_overHom {A : Variety K} {B : Variety F}
    {φ : GeometricPoint A →+ GeometricPoint B} : IsGeometricHom φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMorphism (algebraMap K AlgNumbers)) ≫ specMorphism
      (algebraMap F AlgNumbers))
      ⟶ B.X, ∀ (P : GeometricPoint A) (s : specOverBase (algebraMap F AlgNumbers) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.toSchemeHom → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).toOverHom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgNumberField}

theorem isAlgebraicMap_id (A : Variety K) : IsGeometricHom (AddMonoidHom.id (GeometricPoint A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem IsGeometricHom.comp {A : Variety K} {B : Variety F} {C : Variety M}
    {ψ : GeometricPoint B →+ GeometricPoint C}
    {φ : GeometricPoint A →+ GeometricPoint B} (hψ : IsGeometricHom ψ) (hφ : IsGeometricHom φ) :
      IsGeometricHom (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem IsGeometricHom.add {A : Variety K} {B : Variety F}
    {φ ψ : GeometricPoint A →+ GeometricPoint B} (hφ : IsGeometricHom φ)
    (hψ : IsGeometricHom ψ) : IsGeometricHom (φ + ψ) := by
  rw [isAlgebraicMap_iff_exists_overHom] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem IsGeometricHom.neg {A : Variety K} {B : Variety F}
    {φ : GeometricPoint A →+ GeometricPoint B} (hφ : IsGeometricHom φ) :
    IsGeometricHom (-φ) := by
  rw [isAlgebraicMap_iff_exists_overHom] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end Abc.AbelianVariety

end

end

namespace Abc.AbelianVariety

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem differential_combination_tensor [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, DifferentialCombination o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    DifferentialCombination (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := DifferentialCombination.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (DifferentialCombination.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end Abc.AbelianVariety
