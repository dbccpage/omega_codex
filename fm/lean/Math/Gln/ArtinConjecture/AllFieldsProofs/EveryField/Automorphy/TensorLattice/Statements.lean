import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.RowModules
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.CompactOpenProduct
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open CategoryTheory MonoidalCategory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc

def SmoothCompactInductionTensor : Prop := ∀ {K : Type} [Field K] [NumberField K] {N : ℕ} {R : Type} [CommRing R] {T₁ T₂ : Set (Pl K)},
  Disjoint T₁ T₂ → ∀ {J₁ J₂ : Subgroup (GA K N)}, Sh.IsCompactOpenSubgroupAt T₁ J₁ → Sh.IsCompactOpenSubgroupAt T₂ J₂ → ∀ (W₁ : Rep.{0} R J₁) (W₂ : Rep.{0} R J₂),
  Sh.IsSmoothRep W₁ → Sh.IsSmoothRep W₂ →
  Nonempty ((Sh.compactInductionFunctor R T₁ J₁).obj W₁ ⊗ (Sh.compactInductionFunctor R T₂ J₂).obj W₂ ≅ (Sh.compactInductionFunctor R (T₁ ∪ T₂) (grp T₁ T₂ J₁ J₂)).obj (tens W₁ W₂))

def AlgAtP : Prop := ∀ {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (V₁ V₂ : Places p 𝔫.K)
  (𝒲 : ∀ u, Emb p (V₁.𝒦 u) → Weight D.N) (k₁ : V₁.ι → ℤ) (𝒱 : Weight D.N) (k₂ : V₂.ι → ℤ) (ι : PadicAlgCl p ≃+* ℂ)
  (j₁ : ∀ u, NormalClosureIntegers (V₁.𝒦 u) →+* ℂ) (j₂ : ∀ u, NormalClosureIntegers (V₂.𝒦 u) →+* ℂ), (∀ u a, j₁ u a = ι a) → (∀ u a, j₂ u a = ι a) →
  ArtinAllFieldsProofs.EfAuto.AlgAt 𝔫 ι (grp V₁.set V₂.set (V₁.J D.N) (V₂.J D.N))
    (tens (V₁.rep fun u => LocalMonoidModule.rows' (𝒲 u) (k₁ u) (j₁ u)) (V₂.rep (V₂.alg 𝒱 k₂ j₂)))

def SemiTensP : Prop := ∀ {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K] (V₁ V₂ : Places p K)
  {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (M₁ : ∀ u, LocalMonoidModule N R (V₁.𝒦 u)) (M₁' : ∀ u, LocalMonoidModule N R' (V₁.𝒦 u))
  (M₂ : ∀ u, LocalMonoidModule N R (V₂.𝒦 u)) (M₂' : ∀ u, LocalMonoidModule N R' (V₂.𝒦 u)),
  (∀ u, IsAct (mon _ N) fun g => (M₁ u).A g) → (∀ u, IsAct (mon _ N) fun g => (M₁' u).A g) →
  (∀ u, IsAct (mon _ N) fun g => (M₂ u).A g) → (∀ u, IsAct (mon _ N) fun g => (M₂' u).A g) →
  (∀ u, LocalMonoidModule.LocalModuleBaseChange f (M₁ u) (M₁' u)) → (∀ u, LocalMonoidModule.LocalModuleBaseChange f (M₂ u) (M₂' u)) →
  (∀ u, Module.Finite R (M₁ u).M) → (∀ u, Module.Finite R (M₂ u).M) →
  (∃ w : Sh.Semi f (tens (T₁ := V₁.set) (T₂ := V₂.set) (V₁.rep M₁) (V₂.rep M₂))
      (tens (T₁ := V₁.set) (T₂ := V₂.set) (V₁.rep M₁') (V₂.rep M₂')), Sh.IsBC w.f) ∧
    Module.Finite R (tens (T₁ := V₁.set) (T₂ := V₂.set) (V₁.rep M₁) (V₂.rep M₂))

def OffLatticeOfThreePieces : Prop := SmoothCompactInductionTensor → AlgAtP → SemiTensP → ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffLat

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
