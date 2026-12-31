import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.SatakeStatement
open NumberField IsDedekindDomain Filter
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg hiding HasInfinitesimalCharacter
open TransferCuspidality (two sym tensorSatake hom ad bc automorphicInductionSatake zeta tw IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral Pole IsCuspidalConstituent NoCommonConstituent IsUnitaryHeckeCharacter₂ IsNontrivialHeckeCharacter SelfTw IsGaloisConjugate)
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ} (rec : LocalCorrespondence.Rec)
def Rep.HasSatakeFamily (π : Rep F n) (a : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, π.HasSatakeParameters v (a v)
def Rep.IsUnitaryCuspidalWithSatake (π : Rep F n) (a : Pl F → Multiset ℂ) : Prop := π.Cuspidal ∧ π.Unitary ∧ π.HasSatakeFamily a
def Fam.Cuspidal (ψ : Fam F n) : Prop := ∃ P : Rep F n, P.Cuspidal ∧ P.Unitary ∧ P.Rec rec ψ
def SymCusp (π : Rep F 2) (k : ℕ) : Prop := ∃ φ ψ, π.Rec rec φ ∧ φ.Sym k ψ ∧ ψ.Cuspidal rec
def TensorTransferCuspidal (π : Rep F n) (π' : Rep F n') : Prop := ∃ φ φ' ψ, π.Rec rec φ ∧ π'.Rec rec φ' ∧ φ.IsTensorFamily φ' ψ ∧ ψ.Cuspidal rec
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
def BaseChangeTransferCuspidal (π : Rep F n) : Prop := ∃ (φ : Fam F n) (ψ : Fam K n), π.Rec rec φ ∧ φ.Res ψ ∧ ψ.Cuspidal rec
variable (F) {K}
def InductionTransferCuspidal (π : Rep K n) : Prop := ∃ (φ : Fam K n) (ψ : Fam F (n * Module.finrank F K)), π.Rec rec φ ∧ φ.Ind ψ ∧ ψ.Cuspidal rec
def SymCriterion : Prop := ∀ (π : Rep F 2) α β, π.IsUnitaryCuspidalWithSatake (two α β) →
  (∀ k, SymCusp rec π k ↔ (IsDihedral₂ α β → k < 2) ∧ (IsTetrahedral α β → k < 3) ∧ (IsOctahedral α β → k < 4) ∧ (IsQuasiIcosahedral α β → k < 6)) ∧
  ((∀ k, SymCusp rec π k) ↔ SymCusp rec π 6) ∧ ((∀ k, SymCusp rec π k) ↔ ∀ j, 0 < j → j ≤ 12 → ¬ TransferCuspidality.HasChr α β j)
def JacquetShalikaRamakrishnanWangCriterion : Prop := ∀ n n' (π : Rep F n) (π' : Rep F n') a a', π.IsUnitaryCuspidalWithSatake a → π'.IsUnitaryCuspidalWithSatake a' → n' ≤ 6 ∨ π'.RepTemperedAlmostEverywhere →
  (TensorTransferCuspidal rec π π' ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) ∧
  (TensorTransferCuspidal rec π π' ↔ ∀ d, IsCuspidalConstituent d (ad a') → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
  (n ≤ 6 ∨ π.RepTemperedAlmostEverywhere → (TensorTransferCuspidal rec π π' ↔ NoCommonConstituent (ad a) (ad a'))) ∧
  (n = 2 → ¬ SelfTw a → (n' = 2 → (TensorTransferCuspidal rec π π' ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ TransferCuspidality.Iso a' (tw c a))) ∧
    (n' = 3 → (TensorTransferCuspidal rec π π' ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ TransferCuspidality.Iso a' (tw c (ad a)))))
variable (K)
def ArthurClozelCuspidalityCriterion : Prop := ∀ n (π : Rep F n) a, π.IsUnitaryCuspidalWithSatake a → (BaseChangeTransferCuspidal rec K π ↔ Pole (tensorSatake (hom a a) (zeta F K)) 1) ∧
  (n ≤ 6 ∨ π.RepTemperedAlmostEverywhere → (BaseChangeTransferCuspidal rec K π ↔ NoCommonConstituent (ad a) (zeta F K))) ∧
  (IsAbelianGalois F K → (BaseChangeTransferCuspidal rec K π ↔
    ¬ ∃ c, IsNontrivialHeckeCharacter c ∧ TransferCuspidality.Iso (bc K fun v => {c v}) (fun _ => {1}) ∧ TransferCuspidality.Iso (tw c a) a))
def MackeyCuspidalityCriterion : Prop := ∀ n (π : Rep K n) b, π.IsUnitaryCuspidalWithSatake b → (InductionTransferCuspidal F rec π ↔ Pole (hom (automorphicInductionSatake F b) (automorphicInductionSatake F b)) 1) ∧
  (IsGalois F K → (InductionTransferCuspidal F rec π ↔ ∀ σ : Gal(K/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b))
def PoleCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i))
  (a : Fin r → Pl F → Multiset ℂ), (∀ i, (σ i).IsUnitaryCuspidalWithSatake (a i)) → (r = 1 ↔ Pole (hom (∑ i, a i) (∑ i, a i)) 1)
def CuspidalityCriterion : Prop := PoleCriterion ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  SymCriterion F rec ∧ JacquetShalikaRamakrishnanWangCriterion F rec ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
    ArthurClozelCuspidalityCriterion F rec K ∧ MackeyCuspidalityCriterion F rec K
def FamLink : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Pl F → Multiset ℂ), TransferCuspidality.IsCuspidalFamily b ↔ ∃ (n : ℕ) (π : Rep F n), π.IsUnitaryCuspidalWithSatake b
def Fam.Iso {F : Type} [Field F] [NumberField F] {n : ℕ} (φ φ' : Fam F n) : Prop :=
  (∀ v, (φ.fin v).Iso (φ'.fin v)) ∧ ∀ τ, Nonempty ((φ.inf τ).Equiv (φ'.inf τ))
def RelUnique : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ n n' (φ₁ φ₂ : Fam F n) (φ₁' φ₂' : Fam F n') ψ₁ ψ₂, φ₁.Iso φ₂ → φ₁'.Iso φ₂' → φ₁.IsTensorFamily φ₁' ψ₁ → φ₂.IsTensorFamily φ₂' ψ₂ → ψ₁.Iso ψ₂) ∧
  (∀ k (φ₁ φ₂ : Fam F 2) ψ₁ ψ₂, φ₁.Iso φ₂ → φ₁.Sym k ψ₁ → φ₂.Sym k ψ₂ → ψ₁.Iso ψ₂) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    (∀ n (φ₁ φ₂ : Fam F n) (ψ₁ ψ₂ : Fam K n), φ₁.Iso φ₂ → φ₁.Res ψ₁ → φ₂.Res ψ₂ → ψ₁.Iso ψ₂) ∧
    ∀ n l (φ₁ φ₂ : Fam K n) (ψ₁ ψ₂ : Fam F l), φ₁.Iso φ₂ → φ₁.Ind ψ₁ → φ₂.Ind ψ₂ → ψ₁.Iso ψ₂
end AutomorphicRepresentation
