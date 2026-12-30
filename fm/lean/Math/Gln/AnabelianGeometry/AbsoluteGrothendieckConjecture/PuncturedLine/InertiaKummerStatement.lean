import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Unr {P : Type} [Group P] (D : Set (Option (Qb p))) (φ : RatFuncAbsGaloisGroup p →* P) : Prop :=
  ∀ d : Option (Qb p), d ∉ D → ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d → ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → φ δ = 1

def Nu_Cut : Prop := (∃ ε : ℕ → Qb p, Eps p ε) ∧ ∀ d : Option (Qb p), (∃ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d) ∧
    (∀ O O' : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d → IsPlaceOverPoint₃ p O' d → ∃ g : RatFuncAbsGaloisGroup p, ∀ z : RatFuncAlgClosure p, z ∈ O ↔ g z ∈ O') ∧
    ∀ (ε : ℕ → Qb p) (O : ValuationSubring (RatFuncAlgClosure p)), Eps p ε → IsPlaceOverPoint₃ p O d → ∃ γ : RatFuncAbsGaloisGroup p, ScalesUniformiserRootsAtPlace p ε O d γ
def Pow_Cut : Prop := ∀ (ε : ℕ → Qb p) (O : ValuationSubring (RatFuncAlgClosure p)) (d : Option (Qb p)) (γ δ : RatFuncAbsGaloisGroup p) (k m : ℕ)
    (r : RatFuncAlgClosure p) (P : Type) [Group P] [Finite P] (φ : RatFuncAbsGaloisGroup p →* P), Eps p ε → ScalesUniformiserRootsAtPlace p ε O d γ → Ine p O δ →
    Nat.card P ∣ p ^ k → IsLocallyConstant φ → r ^ p ^ k = un p d → δ r = cst p (ε k) ^ m * r → φ δ = φ γ ^ m
def Kch_Cut : Prop := ∀ (ε : ℕ → Qb p) (k : ℕ) (a : Option (Qb p) →₀ ℤ), Eps p ε →
    (a.sum fun (_ : Option (Qb p)) (n : ℤ) => n) = 0 →
    ∃ χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant χ ∧
      ∀ (d : Option (Qb p)) (O : ValuationSubring (RatFuncAlgClosure p)) (δ : RatFuncAbsGaloisGroup p) (m : ℕ) (r : RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d → Ine p O δ →
        r ^ p ^ k = un p d → δ r = cst p (ε k) ^ m * r →
        χ δ = Multiplicative.ofAdd (((a d * m : ℤ) : ZMod (p ^ k)))
def Fin_Cut : Prop := ∀ N : Subgroup (RatFuncAbsGaloisGroup p), N.Normal → IsOpen (N : Set (RatFuncAbsGaloisGroup p)) →
    {d : Option (Qb p) | ∃ (O : ValuationSubring (RatFuncAlgClosure p)) (δ : RatFuncAbsGaloisGroup p), IsPlaceOverPoint₃ p O d ∧ Ine p O δ ∧ δ ∉ N}.Finite
def UnramifiedEmbeddingSolutions : Prop := ∀ (D : Set (Option (Qb p))) (P Q : Type) [Group P] [Group Q] (q : P →* Q) (t : RatFuncAbsGaloisGroup p →* Q),
    D.Nonempty → Cen p q → IsLocallyConstant t → Unr p D t →
    ∃ s : RatFuncAbsGaloisGroup p →* P, IsLocallyConstant s ∧ Unr p D s ∧ ∀ γ : RatFuncAbsGaloisGroup p, q (s γ) = t γ
def Mk_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p) (O : ValuationSubring (RatFuncAlgClosure p))
    (d : Option (Qb p)) (γ γ' : RatFuncAbsGaloisGroup p) (σ : padicAbsGaloisGroup p) (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (e : Multiplicative ℤ_[p] →* F),
    ProP p F → Continuous π → Eps p ε → ScalesUniformiserRootsAtPlace p ε O d γ → (∀ a : Qb p, d = some a → σ a = a) → T (tt p) = tt p →
    (∀ c : Qb p, T (cst p c) = cst p (σ c)) → (∀ z : RatFuncAlgClosure p, γ' (T z) = T (γ z)) → Continuous e →
    e (Multiplicative.ofAdd 1) = π γ →
    ∃ t : F, π γ' = t * e (Multiplicative.ofAdd ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹
def ProPPadicPowers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (y : F), ProP p F →
    ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = y
def StableProcyclicClassMem : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (n : ℕ) (x : Fin n → F),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F → isJointlyContinuousAction p H0 F ρ → GaloisEigenclassElements p ρ ⊆ Cusp x → NoStableNoncuspidalClass p ρ x

end
end AbsoluteGrothendieck.PuncturedLineInertia
