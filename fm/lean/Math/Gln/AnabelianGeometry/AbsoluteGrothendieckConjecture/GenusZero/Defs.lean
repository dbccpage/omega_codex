import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
abbrev RatFuncAlgClosure : Type := AlgebraicClosure (RatFunc (Qb p))
abbrev RatFuncAbsGaloisGroup : Type := RatFuncAlgClosure p ≃ₐ[RatFunc (Qb p)] RatFuncAlgClosure p
def tt : RatFuncAlgClosure p := algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) RatFunc.X
def cst (c : Qb p) : RatFuncAlgClosure p := algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (RatFunc.C c)
def un : Option (Qb p) → RatFuncAlgClosure p
  | some a => tt p - cst p a
  | none => (tt p)⁻¹
def IsPlaceOverPoint₃ (O : ValuationSubring (RatFuncAlgClosure p)) (d : Option (Qb p)) : Prop :=
  (∀ c, cst p c ∈ O) ∧ O.valuation (un p d) < 1
def Ine (O : ValuationSubring (RatFuncAlgClosure p)) (γ : RatFuncAbsGaloisGroup p) : Prop := ∀ z, z ∈ O ↔ γ z ∈ O
def FixesMaxProPUnramifiedOutside₂ (D : Set (Option (Qb p))) (γ : RatFuncAbsGaloisGroup p) : Prop := ∀ N : Subgroup (RatFuncAbsGaloisGroup p), N.Normal → IsOpen (N : Set (RatFuncAbsGaloisGroup p)) →
  (∃ k, N.index = p ^ k) → (∀ d ∉ D, ∀ O, IsPlaceOverPoint₃ p O d → ∀ δ, Ine p O δ → δ ∈ N) → γ ∈ N
def IsLine {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) {n : ℕ}
    (x : Fin n → F) : Prop := ∃ (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p),
  Function.Injective d ∧ Continuous π ∧ Function.Surjective π ∧ (∀ γ, π γ = 1 ↔ FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ) ∧
  (∀ σ : H0, (∀ c a, d c = some a → ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) a = a) ∧ ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, T (tt p) = tt p ∧
    (∀ c, T (cst p c) = cst p (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) c)) ∧
    ∀ γ γ' : RatFuncAbsGaloisGroup p, (∀ z, γ' (T z) = T (γ z)) → π γ' = ρ σ (π γ)) ∧
  (∀ k, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k) ∧
  ∀ c, ∃ O γ, IsPlaceOverPoint₃ p O (d c) ∧ Ine p O γ ∧ IsConj (π γ) (x c) ∧
    ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = un p (d c) → γ r = cst p (ε k) * r
def BaseCaseTheorem : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → 3 ≤ n → NoStableNoncuspidalClass p ρ x → IsLine p ρ x
def KummerGeneratorsStatement : Prop := ∀ (n : ℕ) (d : Fin (n + 1) → Option (Qb p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (b : Fin n → (⊤ : Subgroup F))
    (π : RatFuncAbsGaloisGroup p →* F), Function.Injective d → ProP p F → FreeSys p ⊤ n b → Continuous π → Function.Surjective π →
    (∀ γ, FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ → π γ = 1) → ∀ γ, π γ = 1 → FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ
end
end AbsoluteGrothendieck.L0
