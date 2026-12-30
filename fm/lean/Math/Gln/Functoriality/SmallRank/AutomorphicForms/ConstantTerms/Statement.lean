import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Defs
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory Filter Topology

noncomputable def ex (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1) / 2

def ee (n : ℕ) (A : Type) [CommRing A] : Fin (n + 1) → A := Pi.single (Fin.last n) 1

def glAlgebraMap {n : ℕ} {F : Type} [Field F] (A : Type) [CommRing A] [Algebra F A] :
    GL (Fin n) F →* GL (Fin n) A := GeneralLinearGroup.map (algebraMap F A)

noncomputable def unipotentGenericCharacter {n : ℕ} {A : Type} [CommRing A] (ψ₀ : A → ℂ) (u : GL (Fin (n + 1)) A) : ℂ :=
  ψ₀ (∑ i : Fin n, u i.castSucc i.succ)

def Cos (n : ℕ) (F : Type) [Field F] (r : Fin (n + 1) → F) : Type :=
  {y : Quotient (QuotientGroup.rightRel (NN (n + 1) F)) // ee n F ᵥ* (y.out : Matrix _ _ F) = r}

def RationalUnitriangularSubgroup (n : ℕ) (F 𝔸 : Type) [Field F] [CommRing 𝔸] [Algebra F 𝔸] : Subgroup (NN n 𝔸) :=
  ((NN n F).map (glAlgebraMap 𝔸)).subgroupOf (NN n 𝔸)

def IsPsi (F : Type) {𝔸 : Type} [Field F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    (ψ₀ : AddChar 𝔸 ℂ) : Prop :=
  ψ₀ ≠ 1 ∧ Continuous ψ₀ ∧ (∀ x, ‖ψ₀ x‖ = 1) ∧ ∀ x : F, ψ₀ (algebraMap F 𝔸 x) = 1

def IsQuot (n : ℕ) (F 𝔸 : Type) [Field F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    [MeasurableSpace (NN n 𝔸)] (ν : Measure (NN n 𝔸)) (D : Set (NN n 𝔸)) : Prop :=
  ν.IsMulLeftInvariant ∧ ν.IsMulRightInvariant ∧ IsFundamentalDomain (RationalUnitriangularSubgroup n F 𝔸) D ν ∧ ν D = 1 ∧
    ∃ K, IsCompact K ∧ D ⊆ K

def MirabolicSeriesWhittakerCoefficient : Prop :=
  ∀ (F 𝔸 : Type) [Field F] [Countable F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [SecondCountableTopology 𝔸] (ψ₀ : AddChar 𝔸 ℂ), IsPsi F ψ₀ →
  ∀ (n : ℕ) [MeasurableSpace (NN (n + 1) 𝔸)] [BorelSpace (NN (n + 1) 𝔸)]
    (ν : Measure (NN (n + 1) 𝔸)) (D : Set (NN (n + 1) 𝔸)), IsQuot (n + 1) F 𝔸 ν D →
  ∀ V : GL (Fin (n + 1)) 𝔸 → ℂ, (∀ υ ∈ NN (n + 1) 𝔸, ∀ a, V (υ * a) = unipotentGenericCharacter ψ₀ υ * V a) →
    (∀ a : GL (Fin (n + 1)) F, Continuous fun υ : NN (n + 1) 𝔸 => V (glAlgebraMap 𝔸 a * υ)) →
    (∀ υ : NN (n + 1) 𝔸, Summable fun y : Cos n F (ee n F) => ‖V (glAlgebraMap 𝔸 y.1.out * υ)‖) →
    (∃ B : ℝ, ∀ υ ∈ D, ∑' y : Cos n F (ee n F), ‖V (glAlgebraMap 𝔸 y.1.out * υ)‖ ≤ B) →
    ∫ υ in D, (∑' y : Cos n F (ee n F), V (glAlgebraMap 𝔸 y.1.out * υ)) * (unipotentGenericCharacter ψ₀ υ.1)⁻¹ ∂ν = V 1

structure Obj (n : ℕ) (R Af G X : Type) [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
    [Module ℂ X] where
  ψ₀ : AddChar (R × Af) ℂ
  m : GL (Fin (n + 1)) R →* G
  Pi : GL (Fin (n + 1)) Af →* Module.End ℂ X
  Lam : X →ₗ[ℂ] ℂ
  w : G → ℂ
  k : ℝ → ℂ
  aR : Rˣ →* ℝ
  af : Afˣ →* ℝ
  C : (Fin (n + 1) → R) → G → X → ℝ → ℂ

section
variable {n : ℕ} {R Af G X : Type} [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
  [Module ℂ X] (F : Type) [Field F] [Algebra F R] [Algebra F Af] (o : Obj n R Af G X)

def Obj.detAbsPlaces (a : GL (Fin (n + 1)) R) : ℝ := o.aR (GeneralLinearGroup.det a)
def Obj.detAbsAwayFromPlaces (a : GL (Fin (n + 1)) Af) : ℝ := o.af (GeneralLinearGroup.det a)

noncomputable def Obj.term (a : GL (Fin (n + 1)) F) (g : G) (ξ : X) (u : ℝ) : ℂ :=
  o.w (o.m (glAlgebraMap R a) * g) * ((o.detAbsAwayFromPlaces (glAlgebraMap Af a) ^ ex n : ℝ) : ℂ) * o.k (u * o.detAbsAwayFromPlaces (glAlgebraMap Af a)) *
    o.Lam (o.Pi (glAlgebraMap Af a) ξ)

noncomputable def Obj.c (r : Fin (n + 1) → F) (g : G) (ξ : X) (u : ℝ) : ℂ :=
  ∑' y : Cos n F r, o.term F y.1.out g ξ u

def cR : GL (Fin (n + 1)) (R × Af) →* GL (Fin (n + 1)) R := GeneralLinearGroup.map (RingHom.fst R Af)
def cf : GL (Fin (n + 1)) (R × Af) →* GL (Fin (n + 1)) Af := GeneralLinearGroup.map (RingHom.snd R Af)

noncomputable def Obj.Psi (g₀ : G) (u₀ : ℝ) (ξ : X) (a : GL (Fin (n + 1)) (R × Af)) : ℂ :=
  ((o.detAbsPlaces (cR a) ^ (-ex n) : ℝ) : ℂ) *
    o.C (ee n R ᵥ* ((cR a)⁻¹ : GL _ R).1) (o.m (cR a) * g₀) (o.Pi (cf a) ξ) (u₀ * (o.detAbsPlaces (cR a))⁻¹)
end

def EverywhereNonzeroVectors {ι : Type} (K : ι → Type) [∀ v, Field (K v)] (n : ℕ) : Set (Fin n → ∀ v, K v) :=
  {x | ∀ v, ∃ i, x i v ≠ 0}

def MirabolicSeriesExpansion : Prop :=
  ∀ (F : Type) [Field F] [Countable F] (ι : Type) [Fintype ι] (K : ι → Type) [∀ v, Field (K v)]
    [∀ v, Algebra F (K v)] [∀ v, TopologicalSpace (K v)] [∀ v, IsTopologicalRing (K v)]
    [∀ v, T1Space (K v)] [∀ v, SecondCountableTopology (K v)] [Nonempty ι]
    (Af : Type) [CommRing Af] [Algebra F Af] [TopologicalSpace Af] [IsTopologicalRing Af]
    [SecondCountableTopology Af] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type) [AddCommGroup X] [Module ℂ X] (n : ℕ) (o : Obj n (∀ v, K v) Af G X),
    DenseRange (algebraMap F (∀ v, K v)) → IsPsi F o.ψ₀ → Continuous o.m → Continuous o.w →
    Continuous o.aR → (∀ x, 0 < o.aR x) → (∀ x, 0 < o.af x) →
    (∀ x : Fˣ, o.af (Units.map (algebraMap F Af : F →* Af) x) =
      (o.aR (Units.map (algebraMap F (∀ v, K v) : F →* ∀ v, K v) x))⁻¹) →
    (∀ ξ, IsOpen {h | o.Pi h ξ = ξ}) →
    (∀ υ ∈ NN (n + 1) Af, ∀ ξ, o.Lam (o.Pi υ ξ) = unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) υ * o.Lam ξ) →
    (∀ υ ∈ NN (n + 1) _, ∀ g, o.w (o.m υ * g) = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) υ * o.w g) →
    (∀ ξ, ContinuousOn (fun t : (Fin (n + 1) → ∀ v, K v) × G × ℝ => o.C t.1 t.2.1 ξ t.2.2)
      (EverywhereNonzeroVectors K (n + 1) ×ˢ Set.univ ×ˢ Set.Ioi 0)) →
    (∀ r ≠ 0, ∀ g ξ, ∀ u > 0, o.C (fun i => algebraMap F _ (r i)) g ξ u = o.c F r g ξ u) →
    (∀ ξ, ∀ u > 0, ∃ S : G → ℝ, TendstoLocallyUniformly
      (fun (s : Finset (Cos n F (ee n F))) g => ∑ y ∈ s, ‖o.term F y.1.out g ξ u‖) S atTop) →
    ∀ [MeasurableSpace (NN (n + 1) ((∀ v, K v) × Af))] [BorelSpace (NN (n + 1) ((∀ v, K v) × Af))]
      (ν : Measure (NN (n + 1) ((∀ v, K v) × Af))) (D : Set _), IsQuot (n + 1) F _ ν D →
    ∀ g₀ u₀, 0 < u₀ → o.w g₀ * o.k u₀ ≠ 0 →
    (∀ x ∈ EverywhereNonzeroVectors K (n + 1), ∀ g ξ, ∀ u > 0, ∀ γ : GL (Fin (n + 1)) F, o.C x g ξ u =
      ((o.detAbsAwayFromPlaces (glAlgebraMap Af γ) ^ ex n : ℝ) : ℂ) * o.C (x ᵥ* ((glAlgebraMap (∀ v, K v) γ)⁻¹ : GL _ (∀ v, K v)).1)
        (o.m (glAlgebraMap (∀ v, K v) γ) * g) (o.Pi (glAlgebraMap Af γ) ξ) (u * o.detAbsAwayFromPlaces (glAlgebraMap Af γ))) ∧
    (∀ ξ, Continuous (o.Psi g₀ u₀ ξ)) ∧
    (∀ ξ a, ∀ γ : GL (Fin (n + 1)) F, o.Psi g₀ u₀ ξ (glAlgebraMap ((∀ v, K v) × Af) γ * a) = o.Psi g₀ u₀ ξ a) ∧
    (∀ ξ a h, cR h = 1 → o.Psi g₀ u₀ (o.Pi (cf h) ξ) a = o.Psi g₀ u₀ ξ (a * h)) ∧
    (∀ ξ, ∫ υ in D, o.Psi g₀ u₀ ξ υ.1 * (unipotentGenericCharacter o.ψ₀ υ.1)⁻¹ ∂ν = o.w g₀ * o.k u₀ * o.Lam ξ) ∧
    (∀ ξ, o.Lam ξ ≠ 0 → o.Psi g₀ u₀ ξ ≠ 0)

end CellEstimates.MirabolicSeriesAndConstantTerms
