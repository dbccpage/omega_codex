import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
def Ext (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) {n : ℕ} (x : Fin n → F) : Prop :=
  IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ Continuous (fun q : G1 × F => ρ1 q.1 q.2) ∧
  (∀ τ : padicInertiaSubgroup p, τ ∈ H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1) ∧
  (∀ (τ : H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = ρ τ) ∧
  ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
    ∀ σ : G1, ∃ t : F, ρ1 σ (x c) =
      t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹
def NoStableNoncuspidalProcyclic (ρ1 : G1 →* MulAut F) [IsTopologicalGroup F] {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ c : F, MaxCyc c → c ∉ Cusp x → ¬ ∃ H : Subgroup (padicAbsGaloisGroup p), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ConjCyc c (ρ1 σ c)
def IsLine1 (ρ1 : G1 →* MulAut F) {n : ℕ} (x : Fin n → F) : Prop :=
  ∃ (d : Fin n → Option (Qb p)) (π : RatFuncAbsGaloisGroup p →* F) (ε : ℕ → Qb p),
  Function.Injective d ∧ Continuous π ∧ Function.Surjective π ∧ (∀ γ, π γ = 1 ↔ FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ) ∧
  (∀ σ : G1, (∀ c a, d c = some a → (σ : padicAbsGaloisGroup p) a = a) ∧ ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, T (tt p) = tt p ∧
    (∀ c, T (cst p c) = cst p ((σ : padicAbsGaloisGroup p) c)) ∧
    ∀ γ γ' : RatFuncAbsGaloisGroup p, (∀ z, γ' (T z) = T (γ z)) → π γ' = ρ1 σ (π γ)) ∧
  (∀ k, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k) ∧
  ∀ c, ∃ O γ, IsPlaceOverPoint₃ p O (d c) ∧ Ine p O γ ∧ IsConj (π γ) (x c) ∧
    ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = un p (d c) → γ r = cst p (ε k) * r
end

def GenusZeroLocalTheoremSplit : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → 3 ≤ n → NoStableNoncuspidalProcyclic p ρ1 x → IsLine1 p ρ1 x

def GenusZeroLocalTheoremGoodSection : Prop := ∀ (X : Ctx p) (A : Arith X), X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → IsLine1 p A.ρ1 X.x

end
end AbsoluteGrothendieck.L0
