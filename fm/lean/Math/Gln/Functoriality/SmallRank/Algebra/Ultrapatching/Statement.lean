import Mathlib

universe u

namespace Ultrapatching
open IsLocalRing

abbrev Tr (O : Type u) [CommRing O] (b : ℕ) := MvPowerSeries (Fin b) O
abbrev PatchingPowerSeriesRing (O : Type u) [CommRing O] (b q : ℕ) := MvPowerSeries (Fin b ⊕ Fin q) O
abbrev PatchedDeformationRing (Rloc : Type u) [CommRing Rloc] (g : ℕ) := MvPowerSeries (Fin g) Rloc
noncomputable def aIdeal (O : Type u) [CommRing O] (b q : ℕ) : Ideal (PatchingPowerSeriesRing O b q) :=
  Ideal.span (Set.range MvPowerSeries.X)
abbrev Delta (l : ℕ) {q : ℕ} (e : Fin q → ℕ) := ∀ i, ZMod (l ^ e i)
abbrev GroupAlgebraOverPowerSeries (O : Type u) [CommRing O] (b l : ℕ) {q : ℕ} (e : Fin q → ℕ) :=
  AddMonoidAlgebra (Tr O b) (Delta l e)

variable (O Rloc RS M : Type u) [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M]

structure Level (l b q g s j : ℕ) where
  e : Fin q → ℕ
  le_e : ∀ i, j ≤ e i
  δ : Fin q → Delta l e
  δ_gen : AddSubgroup.closure (Set.range δ) = ⊤
  θ : PatchingPowerSeriesRing O b q →+* GroupAlgebraOverPowerSeries O b l e
  θ_T : ∀ t : Tr O b, θ (MvPowerSeries.rename Sum.inl t) = AddMonoidAlgebra.single 0 t
  θ_y : ∀ i, θ (1 + MvPowerSeries.X (Sum.inr i)) = AddMonoidAlgebra.single (δ i) 1
  RT : Type u
  [ring : CommRing RT]
  [alg : Algebra Rloc RT]
  α : GroupAlgebraOverPowerSeries O b l e →+* RT
  α_O : ∀ o : O, α (algebraMap O _ o) = algebraMap Rloc RT (algebraMap O Rloc o)
  φ : PatchedDeformationRing Rloc g →ₐ[Rloc] RT
  φ_surj : Function.Surjective φ
  π : RT →ₐ[Rloc] RS
  π_surj : Function.Surjective π
  π_a : ∀ i, π (α (θ (MvPowerSeries.X i))) = 0
  MT : Type u
  [grp : AddCommGroup MT]
  [mod : Module RT MT]
  basis : Fin s → MT
  free : Function.Bijective fun c : Fin s → GroupAlgebraOverPowerSeries O b l e => ∑ i, α (c i) • basis i
  η : MT →+ M
  η_surj : Function.Surjective η
  η_smul : ∀ (r : RT) (m : MT), η (r • m) = π r • η m

structure Patched (b q g s : ℕ) where
  ψ : PatchingPowerSeriesRing O b q →ₐ[O] PatchedDeformationRing Rloc g
  φ : PatchedDeformationRing Rloc g →ₐ[Rloc] RS
  φ_surj : Function.Surjective φ
  φψ_a : ∀ a ∈ aIdeal O b q, φ (ψ a) = 0
  Minf : Type u
  [grp : AddCommGroup Minf]
  [mod : Module (PatchedDeformationRing Rloc g) Minf]
  basis : Fin s → Minf
  free : Function.Bijective fun c : Fin s → PatchingPowerSeriesRing O b q => ∑ i, ψ (c i) • basis i
  η : Minf →+ M
  η_surj : Function.Surjective η
  η_smul : ∀ (r : PatchedDeformationRing Rloc g) (m : Minf), η (r • m) = φ r • η m
  η_ker : ∀ m, η m = 0 ↔
    m ∈ ((aIdeal O b q).map ψ • ⊤ : Submodule (PatchedDeformationRing Rloc g) Minf)

attribute [instance] Level.ring Level.alg Level.grp Level.mod Patched.grp Patched.mod

structure IsCNL (A : Type u) [CommRing A] [IsLocalRing A] : Prop where
  noeth : IsNoetherianRing A
  complete : IsAdicComplete (maximalIdeal A) A
  finite : Finite (ResidueField A)

def Patching : Prop :=
  ∀ (O Rloc RS M : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing Rloc] [IsLocalRing Rloc] [CommRing RS] [IsLocalRing RS] [AddCommGroup M]
    [Algebra O Rloc] [Algebra Rloc RS] [Algebra O RS] [IsScalarTower O Rloc RS]
    [Module RS M] [Module O M] [IsScalarTower O RS M] [Module.Free O M] [Module.Finite O M]
    (l b q g : ℕ), l.Prime → (l : O) ∈ maximalIdeal O → IsCNL O → IsCNL Rloc →
    IsNoetherianRing RS → IsAdicComplete (maximalIdeal RS) RS →
    (∀ j, 1 ≤ j → Nonempty (Level O Rloc RS M l b q g (Module.finrank O M) j)) →
    Nonempty (Patched O Rloc RS M b q g (Module.finrank O M))

def SupportUnion : Prop :=
  ∀ (O Rloc RS M : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing Rloc] [IsLocalRing Rloc] [IsNoetherianRing Rloc] [CommRing RS] [AddCommGroup M]
    [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] [Nontrivial M]
    (b q g s N t d : ℕ), ringKrullDim Rloc = ((1 + N ^ 2 * t + d : ℕ) : WithBot ℕ∞) →
    g + 1 + d = q + t → b + 1 = (N ^ 2 + 1) * t →
    ∀ P : Patched O Rloc RS M b q g s,
      ringKrullDim (PatchedDeformationRing Rloc g) = ringKrullDim (PatchingPowerSeriesRing O b q) ∧
      (∀ Q ∈ associatedPrimes (PatchedDeformationRing Rloc g) P.Minf, Q ∈ minimalPrimes (PatchedDeformationRing Rloc g)) ∧
      ∀ p ∈ Module.support (PatchedDeformationRing Rloc g) P.Minf, ∃ Q ∈ Module.support (PatchedDeformationRing Rloc g) P.Minf,
        Q.asIdeal ∈ minimalPrimes (PatchedDeformationRing Rloc g) ∧ Q ≤ p

structure EndData (T : Type) (Rv : T → Type u) [∀ v, CommRing (Rv v)]
    (𝕋 : Type u) [CommRing 𝕋] [Module 𝕋 M] where
  i : ∀ v, Rv v →+* Rloc
  minimal : ∀ P ∈ minimalPrimes Rloc, ∃ p : ∀ v, Ideal (Rv v),
    (∀ v, p v ∈ minimalPrimes (Rv v)) ∧ P = ⨆ v, (p v).map (i v)
  τ : RS →+* 𝕋
  τ_surj : Function.Surjective τ
  τ_smul : ∀ (a : RS) (m : M), τ a • m = a • m
  faithful : FaithfulSMul 𝕋 M
  f' : 𝕋 →+* O
  r : RS →+* O
  unique : ∀ v, ∃! C, C ∈ minimalPrimes (Rv v) ∧
    C ≤ RingHom.ker ((f'.comp τ).comp ((algebraMap Rloc RS).comp (i v)))
  common : ∀ v, ∃ C ∈ minimalPrimes (Rv v),
    C ≤ RingHom.ker ((f'.comp τ).comp ((algebraMap Rloc RS).comp (i v))) ∧
    C ≤ RingHom.ker (r.comp ((algebraMap Rloc RS).comp (i v)))

def EndOfProof : Prop :=
  ∀ (O Rloc RS M : Type u) [CommRing O] [IsDomain O] [CommRing Rloc] [IsNoetherianRing Rloc]
    [CommRing RS] [AddCommGroup M] [Algebra O Rloc] [Algebra Rloc RS] [Module RS M]
    (T : Type) (Rv : T → Type u) [∀ v, CommRing (Rv v)] (𝕋 : Type u) [CommRing 𝕋] [Module 𝕋 M]
    (b q g s : ℕ) (P : Patched O Rloc RS M b q g s) (D : EndData O Rloc RS M T Rv 𝕋),
    (∀ p ∈ Module.support (PatchedDeformationRing Rloc g) P.Minf, ∃ Q ∈ Module.support (PatchedDeformationRing Rloc g) P.Minf,
      Q.asIdeal ∈ minimalPrimes (PatchedDeformationRing Rloc g) ∧ Q ≤ p) →
    ∃ f : 𝕋 →+* O, f.comp D.τ = D.r

def FactorsThroughHeckeOfFiniteLevel : Prop :=
  ∀ (O Rloc RS M : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing Rloc] [IsLocalRing Rloc] [CommRing RS] [IsLocalRing RS] [AddCommGroup M]
    [Algebra O Rloc] [Algebra Rloc RS] [Algebra O RS] [IsScalarTower O Rloc RS]
    [Module RS M] [Module O M] [IsScalarTower O RS M] [Module.Free O M] [Module.Finite O M]
    (T : Type) [Fintype T] (Rv : T → Type u) [∀ v, CommRing (Rv v)]
    (𝕋 : Type u) [CommRing 𝕋] [Module 𝕋 M] (D : EndData O Rloc RS M T Rv 𝕋)
    (l b q g N d : ℕ), l.Prime → (l : O) ∈ maximalIdeal O → IsCNL O → IsCNL Rloc →
    IsNoetherianRing RS → IsAdicComplete (maximalIdeal RS) RS →
    ringKrullDim Rloc = ((1 + N ^ 2 * Fintype.card T + d : ℕ) : WithBot ℕ∞) →
    g + 1 + d = q + Fintype.card T → b + 1 = (N ^ 2 + 1) * Fintype.card T →
    (∀ j, 1 ≤ j → Nonempty (Level O Rloc RS M l b q g (Module.finrank O M) j)) →
    ∃ f : 𝕋 →+* O, f.comp D.τ = D.r

end Ultrapatching
