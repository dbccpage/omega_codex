import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
import Mathlib.LinearAlgebra.ExteriorPower.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)
def adL (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D where
  toFun := ad D k
  map_add' X Y := by funext ι; simp [ad, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by funext ι; simp [ad]
def InCompactTorus (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : Prop :=
  InUnitaryCompactSubgroup D k ∧ ∀ ι (a b : Fin D.N), a ≠ b → (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) a b = 0
def CompactTorusCharacter (j : DworkFamily.St.Qb →+* ℂ) (e : (D.K →+* ℂ) → Fin D.N → ℤ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : ℂ :=
  ∏ ι ∈ Finset.univ.filter (fun ι => Phi D j ι), ∏ a, ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ) a a) ^ (e ι a)
def SumPositiveRoots : (D.K →+* ℂ) → Fin D.N → ℤ := fun _ a => (D.N : ℤ) - 1 - 2 * (a : ℤ)
def HasDualTorusWeight (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (e : (D.K →+* ℂ) → Fin D.N → ℤ) (ℓ : Module.Dual ℂ V) : Prop :=
  ∀ k, InCompactTorus D k → ℓ ∘ₗ ρi k⁻¹ = CompactTorusCharacter D j e k • ℓ
def IsDualTorusWeight (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (e : (D.K →+* ℂ) → Fin D.N → ℤ) : Prop :=
  ∃ ℓ : Module.Dual ℂ V, ℓ ≠ 0 ∧ HasDualTorusWeight D j ρi e ℓ
def WeightDominates (j : DworkFamily.St.Qb →+* ℂ) (e e' : (D.K →+* ℂ) → Fin D.N → ℤ) : Prop :=
  ∀ ι, Phi D j ι → (∑ a, (e ι a - e' ι a) = 0) ∧ ∀ c : Fin D.N, 0 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), (e ι a - e' ι a)
def IsTopDualWeight (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (ν : (D.K →+* ℂ) → Fin D.N → ℤ) : Prop :=
  IsDualTorusWeight D j ρi ν ∧ ∀ ν', IsDualTorusWeight D j ρi ν' → WeightDominates D j ν ν'
abbrev WeightBasisIndex₂ (j : DworkFamily.St.Qb →+* ℂ) : Type := {ι : D.K →+* ℂ // Phi D j ι} × Fin D.N × Fin D.N
def pv (j : DworkFamily.St.Qb →+* ℂ) (p : WeightBasisIndex₂ D j) : ComplexLieAlgebraCoordinates D := fun ι =>
  if ι = p.1.1 then Matrix.single p.2.1 p.2.2 (1 : ℂ)
  else if ι = cj D p.1.1 then - Matrix.single p.2.1 p.2.2 (1 : ℂ) else 0
def rootWeightOfIndex (j : DworkFamily.St.Qb →+* ℂ) (p : WeightBasisIndex₂ D j) : (D.K →+* ℂ) → Fin D.N → ℤ := fun ι c =>
  if ι = p.1.1 then (if c = p.2.1 then 1 else 0) - (if c = p.2.2 then 1 else 0) else 0
def IsKFiniteLevelSubspace (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (M : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ)) : Prop :=
  M ≤ SatakeSpan φ ∧ FiniteDimensional ℂ M ∧ (∀ F ∈ M, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → F (x * h) = F x) ∧
  ∀ F ∈ M, ∀ k h, InUnitaryCompactSubgroup D k → IsInfK D j k h → (fun x => F (x * h)) ∈ M
def Kid (m : ℕ) : Submodule ℂ (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D)) :=
  Submodule.span ℂ {y | ∃ X : Fin m → ComplexLieAlgebraCoordinates D, (∃ i, ∀ ι, X i (cj D ι) = X i ι) ∧ y = exteriorPower.ιMulti ℂ m X}
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def PiFrob : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → ∀ ν, IsTopDualWeight D j ρi ν →
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (E : (RamanujanSelberg.G D.K D.N → ℂ) →ₗ[ℂ] Y),
    (∀ M, IsKFiniteLevelSubspace D j U (hn ▸ f.φ) M → ∀ F ∈ M, ∀ k h, InCompactTorus D k → IsInfK D j k h →
      E (fun x => F (x * h)) = CompactTorusCharacter D j (SumPositiveRoots D + ν) k • E F) ∧
    ∀ M, IsKFiniteLevelSubspace D j U (hn ▸ f.φ) M → (∀ F ∈ M, E F = 0) → M = ⊥
def DualSpannedByWeights : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  FiniteDimensional ℂ V ∧ Submodule.span ℂ {ℓ : Module.Dual ℂ V | ∃ e, HasDualTorusWeight D j ρi e ℓ} = ⊤
def DualHasTopWeight : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  Nontrivial V → ∃ ν, IsTopDualWeight D j ρi ν
def TopWedgeWeightUnique : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (ν ν' : (D.K →+* ℂ) → Fin D.N → ℤ) (i : ℕ)
  (X : Fin i → WeightBasisIndex₂ D j), Function.Injective X → WeightDominates D j ν ν' →
  (∀ ι, Phi D j ι → (∑ m, rootWeightOfIndex D j (X m)) ι + ν' ι = SumPositiveRoots D ι + ν ι) →
  (∀ p : WeightBasisIndex₂ D j, p.2.1 < p.2.2 → p ∈ Set.range X) ∧ (∀ m, ¬ (X m).2.2 < (X m).2.1) ∧ ∀ ι, Phi D j ι → ν' ι = ν ι
def CochainVanishingTopWeight : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → ∀ ν, IsTopDualWeight D j ρi ν →
  ∀ i, ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) i,
    (∀ (X : Fin i → WeightBasisIndex₂ D j) (ν' : (D.K →+* ℂ) → Fin D.N → ℤ) (ℓ : Module.Dual ℂ V), HasDualTorusWeight D j ρi ν' ℓ →
      Function.Injective X → (∀ ι, Phi D j ι → (∑ m, rootWeightOfIndex D j (X m)) ι + ν' ι = SumPositiveRoots D ι + ν ι) →
      ∀ x, ℓ (ω (fun m => pv D j (X m)) x) = 0) → ω = 0
def WedgeRaisingMap : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D),
  ∃ L : ⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D) →ₗ[ℂ] ⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D),
    L (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j)) =
      exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)) ∧
    (∀ k, InUnitaryCompactSubgroup D k → L ∘ₗ exteriorPower.map D.β (adL D k) = exteriorPower.map (D.β + 1) (adL D k) ∘ₗ L) ∧
    ∀ y ∈ Kid D D.β, L y ∈ Kid D (D.β + 1)
def CochainVanishingOfFrobeniusReciprocity : Prop := PiFrob → DualSpannedByWeights → CochainVanishingTopWeight
def KTypeInjectiveOfVanishing : Prop := CochainVanishingTopWeight → TopWedgeWeightUnique → DualHasTopWeight → CochainMapInjective
def CochLowOf : Prop := CochainVanishingTopWeight → TopWedgeWeightUnique → DualHasTopWeight → CochLow
def KTypeSurjectiveOfWedge : Prop := WedgeRaisingMap → CochainMapSurjective
end ArtinGalois.HarmonicFormComparison
