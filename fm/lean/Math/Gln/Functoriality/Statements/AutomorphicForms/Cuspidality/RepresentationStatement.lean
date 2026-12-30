import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.SatakeStatement
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R
variable {F : Type} [Field F] [NumberField F] {n n' l : ℕ}
def IsUnitaryCuspidal (π : AutomorphicRepresentation.Rep F n) : Prop := π.Cuspidal ∧ π.Unitary
def Par (π : AutomorphicRepresentation.Rep F n) (a : TransferCuspidality.Fam F) : Prop := ∀ᶠ v in cofinite, π.HasSatakeParameters v (a v)
def IsOne (π : AutomorphicRepresentation.Rep F n) : Prop := n = 1 ∧ (1 : AdelicFunction F n) ∈ π.V
def Same (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') : Prop := ∃ h : n = n', (h ▸ π).V = π'.V
def Twist (π : AutomorphicRepresentation.Rep F n) (χ : AutomorphicRepresentation.Rep F 1) (π' : AutomorphicRepresentation.Rep F n) : Prop := IsUnitaryCuspidal χ ∧ ∀ c ∈ χ.V, c ≠ 0 →
  ∀ φ, φ ∈ π.V ↔ (fun g => c (blockScalarDiagonal 1 (GeneralLinearGroup.det g)) * φ g) ∈ π'.V
def SelfTwist (π : AutomorphicRepresentation.Rep F n) : Prop := ∃ χ, ¬ IsOne χ ∧ Twist π χ π
variable (rec : LocalCorrespondence.Rec)
def IsCuspidalWithParameters (P : AutomorphicRepresentation.Rep F n) (ψ : AutomorphicRepresentation.Fam F n) : Prop := IsUnitaryCuspidal P ∧ P.Rec rec ψ
def Member (σ : AutomorphicRepresentation.Rep F l) (ψ : AutomorphicRepresentation.Fam F n) : Prop := ∃ (r : ℕ) (m : Fin r → ℕ) (τ : ∀ i, AutomorphicRepresentation.Rep F (m i)),
  ψ.IsIsobaricSum rec τ (fun _ => 0) ∧ ∃ i, Same (τ i) σ
section
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def SymOf (k : ℕ) (π : AutomorphicRepresentation.Rep F 2) (ψ : AutomorphicRepresentation.Fam F (k + 1)) : Prop := ∃ φ, π.Rec rec φ ∧ φ.Sym k ψ
def TenOf (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') (ψ : AutomorphicRepresentation.Fam F (n * n')) : Prop := ∃ φ φ', π.Rec rec φ ∧ π'.Rec rec φ' ∧ φ.IsTensorFamily φ' ψ
def ResOf (π : AutomorphicRepresentation.Rep F n) (ψ : AutomorphicRepresentation.Fam K n) : Prop := ∃ φ, π.Rec rec φ ∧ φ.Res ψ
def IndOf (π : AutomorphicRepresentation.Rep K n) (ψ : AutomorphicRepresentation.Fam F l) : Prop := ∃ φ, π.Rec rec φ ∧ φ.Ind ψ
def IsSym (k : ℕ) (π : AutomorphicRepresentation.Rep F 2) (P : AutomorphicRepresentation.Rep F (k + 1)) : Prop := ∃ ψ, SymOf rec k π ψ ∧ IsCuspidalWithParameters rec P ψ
def IsCuspidalTensorProduct (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') (P : AutomorphicRepresentation.Rep F (n * n')) : Prop := ∃ ψ, TenOf rec π π' ψ ∧ IsCuspidalWithParameters rec P ψ
def IsCuspidalBaseChange₂ (π : AutomorphicRepresentation.Rep F n) (P : AutomorphicRepresentation.Rep K n) : Prop := ∃ ψ, ResOf rec π ψ ∧ IsCuspidalWithParameters rec P ψ
def IsCuspidalAutomorphicInduction (π : AutomorphicRepresentation.Rep K n) (P : AutomorphicRepresentation.Rep F l) : Prop := ∃ ψ, IndOf rec π ψ ∧ IsCuspidalWithParameters rec P ψ
end
def Fixes (D : AutomorphicRepresentation.Rep F l) (π : AutomorphicRepresentation.Rep F n) : Prop := ∃ ψ, TenOf rec π D ψ ∧ Member rec π ψ
def IsTetrahedralType (π : AutomorphicRepresentation.Rep F 2) : Prop := ¬ SelfTwist π ∧ ∃ P, IsSym rec 2 π P ∧ SelfTwist P
def IsOctahedralType (π : AutomorphicRepresentation.Rep F 2) : Prop := ¬ SelfTwist π ∧ ¬ IsTetrahedralType rec π ∧ ∃ P, IsSym rec 3 π P ∧ SelfTwist P
def IsQuasiIcosahedralType (π : AutomorphicRepresentation.Rep F 2) : Prop := ¬ SelfTwist π ∧ ¬ IsTetrahedralType rec π ∧ ¬ IsOctahedralType rec π ∧
  ∃ (π' : AutomorphicRepresentation.Rep F 2) (A : AutomorphicRepresentation.Rep F 3) (T P : AutomorphicRepresentation.Rep F 6) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π' ∧ IsSym rec 2 π' A ∧ IsCuspidalTensorProduct rec A π T ∧
    IsSym rec 5 π P ∧ Twist T χ P
def HasChar (π : AutomorphicRepresentation.Rep F 2) (j : ℕ) : Prop := ∃ (χ : AutomorphicRepresentation.Rep F 1) (ψ : _), SymOf rec j π ψ ∧ Member rec χ ψ
def FixedBy (σ : F ≃+* F) (π : AutomorphicRepresentation.Rep F n) : Prop := @IsCuspidalBaseChange₂ F _ _ n rec F _ _ (σ : F →+* F).toAlgebra π π
variable (F)
def PoleCrit : Prop :=
  (∀ (r r' : ℕ) (m : Fin r → ℕ) (m' : Fin r' → ℕ) (σ : ∀ i, AutomorphicRepresentation.Rep F (m i)) (τ : ∀ j, AutomorphicRepresentation.Rep F (m' j)) (S : Finset (Pl F))
    (a : Fin r → TransferCuspidality.Fam F) (b : Fin r' → TransferCuspidality.Fam F), (∀ i, IsUnitaryCuspidal (σ i) ∧ ∀ v ∉ S, (σ i).HasSatakeParameters v (a i v)) →
    (∀ j, IsUnitaryCuspidal (τ j) ∧ ∀ v ∉ S, (τ j).HasSatakeParameters v (b j v)) → ∃ L, Meromorphic L ∧
      CyclicBaseChange.Euler (fun v => CyclicBaseChange.inverseEulerFactor (hom (∑ i, a i) (∑ j, b j) v)) S 1 L ∧
      meromorphicOrderAt L 1 = (-(({p : Fin r × Fin r' | Same (σ p.1) (τ p.2)}.ncard : ℕ) : ℤ) : ℤ)) ∧
  ∀ (n r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, AutomorphicRepresentation.Rep F (m i)) (ψ : AutomorphicRepresentation.Fam F n) (a : Fin r → TransferCuspidality.Fam F), ψ.IsIsobaricSum rec σ (fun _ => 0) →
    (∀ i, Par (σ i) (a i)) → ((∃ P, IsCuspidalWithParameters rec P ψ) ↔ r = 1) ∧ (r = 1 ↔ Pole (hom (∑ i, a i) (∑ i, a i)) 1)
def SymCrit : Prop := ∀ π : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π →
  (∀ k, (∃ P, IsSym rec k π P) ↔ (SelfTwist π → k < 2) ∧ (IsTetrahedralType rec π → k < 3) ∧ (IsOctahedralType rec π → k < 4) ∧
    (IsQuasiIcosahedralType rec π → k < 6)) ∧
  ((∀ k, ∃ P, IsSym rec k π P) ↔ ¬ SelfTwist π ∧ ¬ IsTetrahedralType rec π ∧ ¬ IsOctahedralType rec π ∧ ¬ IsQuasiIcosahedralType rec π) ∧
  ((∀ k, ∃ P, IsSym rec k π P) ↔ ∃ P, IsSym rec 6 π P) ∧
  ((∀ k, ∃ P, IsSym rec k π P) ↔ ∀ j, 0 < j → j ≤ 12 → ¬ HasChar rec π j) ∧
  (SelfTwist π → IsLeast {j | 0 < j ∧ HasChar rec π j} 2) ∧ (IsTetrahedralType rec π → IsLeast {j | 0 < j ∧ HasChar rec π j} 4) ∧
  (IsOctahedralType rec π → IsLeast {j | 0 < j ∧ HasChar rec π j} 6) ∧ (IsQuasiIcosahedralType rec π → IsLeast {j | 0 < j ∧ HasChar rec π j} 12)
def TensorRepresentationCriterion : Prop := (∀ n n' (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') a a', IsUnitaryCuspidal π → IsUnitaryCuspidal π' → Par π a → Par π' a' →
    n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere →
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) ∧
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π')) ∧
  ∀ π : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π → ¬ SelfTwist π →
    (∀ π' : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π' → ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ¬ ∃ χ, Twist π χ π')) ∧
    ∀ π' : AutomorphicRepresentation.Rep F 3, IsUnitaryCuspidal π' → ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ¬ ∃ A χ, IsSym rec 2 π A ∧ Twist A χ π')
def SelfCrit : Prop := ∀ n (π : AutomorphicRepresentation.Rep F n), IsUnitaryCuspidal π → (SelfTwist π ↔ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
  (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsGalois F K ∧ (Module.finrank F K).Prime ∧ IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π)
def SymmetricPowerPoleCriterion : Prop := ∀ π : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π →
  (∀ α β k, Par π (two α β) →
    ((∃ P, IsSym rec k π P) ↔ ∀ j, 0 < j → j ≤ k → Pole (tw ((α * β)⁻¹ ^ j) (sym α β (2 * j))) 0)) ∧
  (¬ SelfTwist π → (∃ φ τ b l s, π.Rec rec φ ∧ ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := 2) (φ.inf τ) b l s ∧ s 0 + l 0 / 2 ≠ s 1 + l 1 / 2) →
    ∀ k, ∃ P, IsSym rec k π P) ∧
  ∀ π' : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π' →
    ((∀ l (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D → (Fixes rec D π ↔ Fixes rec D π')) ↔ ∃ χ, Twist π χ π')
def GalCheck : Prop := ∀ (π : AutomorphicRepresentation.Rep F 2) φ (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ), IsUnitaryCuspidal π → Continuous ρ →
  π.Rec rec φ → φ.Gal ρ → (SelfTwist π ↔ ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
  (¬ SelfTwist π → (IsTetrahedralType rec π ↔ projCard ρ = 12) ∧ (IsOctahedralType rec π ↔ projCard ρ = 24) ∧
    (IsQuasiIcosahedralType rec π ↔ projCard ρ = 60)) ∧ (SelfTwist π ∨ IsTetrahedralType rec π ∨ IsOctahedralType rec π ∨ IsQuasiIcosahedralType rec π)
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
def BaseChangeCuspidalityCriterion : Prop := ∀ n (π : AutomorphicRepresentation.Rep F n) a, IsUnitaryCuspidal π → Par π a →
  ((∃ P : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π P) ↔ Pole (tensorSatake (hom a a) (zeta F K)) 1) ∧
  ((∃ P : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π P) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l) (ψ : AutomorphicRepresentation.Fam K l) (o : AutomorphicRepresentation.Rep K 1), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧
    ResOf rec D ψ ∧ IsOne o ∧ Member rec o ψ) ∧
  (IsAbelianGalois F K → ((∃ P : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π P) ↔
    ¬ ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o))
def BaseChangeCuspidalOfSymSixCuspidal : Prop := ∀ π : AutomorphicRepresentation.Rep F 2, IsUnitaryCuspidal π → (∃ P, IsSym rec 6 π P) → ∃ P : AutomorphicRepresentation.Rep K 2, IsCuspidalBaseChange₂ rec π P
def AutomorphicInductionCriterion : Prop := ∀ n (π : AutomorphicRepresentation.Rep K n) b, IsUnitaryCuspidal π → Par π b →
  ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔ Pole (hom (automorphicInductionSatake F b) (automorphicInductionSatake F b)) 1) ∧
  (IsGalois F K → ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔ ∀ σ : Gal(K/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b))
def CycCrit : Prop := IsGalois F K → (Module.finrank F K).Prime → ∀ n (π : AutomorphicRepresentation.Rep F n), IsUnitaryCuspidal π →
  ((∃ (m : ℕ) (σ : AutomorphicRepresentation.Rep K m), IsUnitaryCuspidal σ ∧ IsCuspidalAutomorphicInduction rec σ π) ↔
    ∃ (χ : AutomorphicRepresentation.Rep F 1) (o : AutomorphicRepresentation.Rep K 1), ¬ IsOne χ ∧ Twist π χ π ∧ IsCuspidalBaseChange₂ rec χ o ∧ IsOne o) ∧
  (Module.finrank F K = 2 → ∀ σ : Gal(K/F), σ ≠ 1 → ∀ (μ : AutomorphicRepresentation.Rep K 1) (π' : AutomorphicRepresentation.Rep F 2), IsUnitaryCuspidal μ → IsCuspidalAutomorphicInduction rec μ π' →
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ∃ B T : AutomorphicRepresentation.Rep K n, IsCuspidalBaseChange₂ rec π B ∧ IsUnitaryCuspidal T ∧ Twist B μ T ∧ ¬ FixedBy rec σ.toRingEquiv T))
def MackeyCrit : Prop := ∀ n (π : AutomorphicRepresentation.Rep K n), IsUnitaryCuspidal π →
  (IsGalois F K → ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔
    ∀ σ : Gal(K/F), σ ≠ 1 → ¬ FixedBy rec σ.toRingEquiv π)) ∧
  ((∃ P : AutomorphicRepresentation.Rep F (n * Module.finrank F K), IsCuspidalAutomorphicInduction rec π P) ↔
    ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M), i ≠ j → i.fieldRange ⊔ j.fieldRange = ⊤ →
      ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep M l) (ψ ψ' : AutomorphicRepresentation.Fam M n), @ResOf K _ _ n rec M _ _ i.toRingHom.toAlgebra π ψ ∧
        @ResOf K _ _ n rec M _ _ j.toRingHom.toAlgebra π ψ' ∧ Member rec D ψ ∧ Member rec D ψ')
def Main : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PoleCrit F rec ∧
  (SolubleTowers.Admissible F → SymCrit F rec ∧ SymmetricPowerPoleCriterion F rec ∧ GalCheck F rec ∧ TensorRepresentationCriterion F rec ∧ SelfCrit F rec ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
      BaseChangeCuspidalityCriterion F rec K ∧ BaseChangeCuspidalOfSymSixCuspidal F rec K ∧ AutomorphicInductionCriterion F rec K ∧ CycCrit F rec K ∧ MackeyCrit F rec K)
end TransferCuspidality.R
