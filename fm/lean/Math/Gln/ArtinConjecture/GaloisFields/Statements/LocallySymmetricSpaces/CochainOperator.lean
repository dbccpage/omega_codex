import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.TwoGroups
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
set_option autoImplicit false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.TwoLevelCochainOperator
variable {G R A : Type} [Group G] [CommRing R] [AddCommGroup A] [Module R A]
def toHom (ρ : Representation R G A) {n : ℕ} (f : (Fin n → G) → A) : (Fin (n + 1) → G) → A :=
  fun g => ρ (g 0) (f fun i => (g i.castSucc)⁻¹ * g i.succ)
def ofHom {n : ℕ} (F : (Fin (n + 1) → G) → A) : (Fin n → G) → A :=
  fun γ => F fun i => (List.ofFn fun j : Fin i.val => γ ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩).prod
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def OnCc : Prop := ∃ e : ℕ → ℕ → ℤˣ, ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (R M M' : Type) [CommRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] (U U' : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M)
  (ρ' : Representation R U' M') (V V' : Type) [MulAction (GL (Fin N) K) V] [MulAction (GL (Fin N) K) V']
  (D : ArtinGalois.RelativeCocycleSlantOperator.Dat (GL (Fin N) K) (GL (Fin N) K) V V' R (ArtinGalois.Z.EquivariantFunctions₃ U ρ) (ArtinGalois.Z.EquivariantFunctions₃ U' ρ')),
  D.ρ = ArtinGalois.Z.EquivariantFunctionsRep₂ U ρ → D.ρ' = ArtinGalois.Z.EquivariantFunctionsRep₂ U' ρ' → ∃ Φ : ArtinGalois.Z.LevelCochainComplex₄ U' ρ' ⟶ ArtinGalois.Z.LevelCochainComplex₄ U ρ,
    ∀ i (f : (Fin i → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ U' ρ'),
      (Φ.f i).hom f = (e D.d i : ℤ) • ofHom (D.Z i (toHom (ArtinGalois.Z.EquivariantFunctionsRep₂ U' ρ') f))
def CochainOperatorOfChainProperty : Prop := ArtinGalois.RelativeCocycleSlantOperator.OpChain → OnCc
end ArtinGalois.TwoLevelCochainOperator
