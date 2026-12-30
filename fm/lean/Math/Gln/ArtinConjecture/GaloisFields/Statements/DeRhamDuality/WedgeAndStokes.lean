import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.ConeHomotopy
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArtinGalois.StokesWedgeAlexanderWhitney

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

def associatedPoint {n : ℕ} (y : Fin (n + 1) → E) (t : Fin n → ℝ) : E := y 0 + ∑ i, t i • (y i.succ - y 0)

def gI {n : ℕ} (om : E → E [⋀^Fin n]→L[ℝ] V) (y : Fin (n + 1) → E) : V :=
  ∫ t in ArtinGalois.Z.Setup.simp n, om (associatedPoint y t) (fun i => y i.succ - y 0)

def gw (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ : E [⋀^Fin r]→L[ℝ] W)
    (w : Fin (p + r) → E) : F :=
  ((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ • ∑ τ : Equiv.Perm (Fin p ⊕ Fin r),
    ((Equiv.Perm.sign τ : ℤ) : ℝ) • B (α fun i => w (finSumFinEquiv (τ (.inl i))))
      (γ fun i => w (finSumFinEquiv (τ (.inr i))))

def wedgeSimplexIntegral (B : V →L[ℝ] W →L[ℝ] F) {q' q : ℕ} (β : E → E [⋀^Fin q']→L[ℝ] V) (η : E → E [⋀^Fin q]→L[ℝ] W)
    (y : Fin (q' + q + 1) → E) : F :=
  ∫ t in ArtinGalois.Z.Setup.simp (q' + q), gw B (β (associatedPoint y t)) (η (associatedPoint y t)) (fun i => y i.succ - y 0)

def genericCapTerm (B : V →L[ℝ] W →L[ℝ] F) {q' q : ℕ} (β : E → E [⋀^Fin q']→L[ℝ] V) (η : E → E [⋀^Fin q]→L[ℝ] W)
    (y : Fin (q' + q + 1) → E) : F :=
  B (gI β fun b : Fin (q' + 1) => y ⟨q + b.val, by have := b.isLt; omega⟩)
    (gI η fun i : Fin (q + 1) => y ⟨i.val, by have := i.isLt; omega⟩)

def Good {n : ℕ} (s : Set E) (om : E → E [⋀^Fin n]→L[ℝ] V) : Prop :=
  ContDiffOn ℝ ∞ om s ∧ ∀ x ∈ s, extDeriv om x = 0

def StokesStraightSimplex : Prop := ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (s : Set E) (n : ℕ) (om : E → E [⋀^Fin n]→L[ℝ] V),
  IsOpen s → ContDiffOn ℝ 1 om s → ∀ y : Fin (n + 2) → E, convexHull ℝ (Set.range y) ⊆ s →
    ∑ k : Fin (n + 2), ((-1 : ℝ) ^ k.val) • gI om (y ∘ k.succAbove) = gI (extDeriv om) y

def WedgeLeibnizRule : Prop := ∀ (E V W F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (B : V →L[ℝ] W →L[ℝ] F) (p r : ℕ) (s : Set E), IsOpen s →
  ∀ (α : E → E [⋀^Fin p]→L[ℝ] V) (γ : E → E [⋀^Fin r]→L[ℝ] W), ContDiffOn ℝ ∞ α s → ContDiffOn ℝ ∞ γ s →
  ∃ om : E → E [⋀^Fin (p + r)]→L[ℝ] F, ContDiffOn ℝ ∞ om s ∧ (∀ x w, om x w = gw B (α x) (γ x) w) ∧
    ∀ x ∈ s, ∀ w : Fin (p + r + 1) → E, extDeriv om x w =
      gw B (extDeriv α x) (γ x) (w ∘ Fin.cast (Nat.add_right_comm p 1 r)) +
      ((-1 : ℝ) ^ p) • gw B (α x) (extDeriv γ x) (w ∘ Fin.cast (Nat.add_assoc p r 1).symm)

def RadialHomotopyFormula : Prop := ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (s : Set E), IsOpen s → Convex ℝ s →
  ∀ (n : ℕ) (om : E → E [⋀^Fin (n + 1)]→L[ℝ] V), Good s om → ∀ p ∈ s,
  ∃ α : E → E [⋀^Fin n]→L[ℝ] V, ContDiffOn ℝ ∞ α s ∧
    (∀ x ∈ s, ∀ v, α x v = ∫ t in (0 : ℝ)..1, t ^ n • om (p + t • (x - p)) (Fin.cons (x - p) v)) ∧
    ∀ x ∈ s, extDeriv α x = om x

def AlexanderWhitneyConvex : Prop := ∀ (q q' : ℕ), ∃ ε : ℤˣ, ∀ (E V W F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (B : V →L[ℝ] W →L[ℝ] F) (s : Set E), IsOpen s → Convex ℝ s →
  ∃ T : (E → E [⋀^Fin q']→L[ℝ] V) → (E → E [⋀^Fin q]→L[ℝ] W) → (Fin (q' + q) → E) → F,
    (∀ β η z, Good s β → Good s η → (∀ i, z i ∈ s) → (∀ x ∈ convexHull ℝ (Set.range z), η x = 0) →
      T β η z = 0) ∧
    (∀ β β' η η' (A : E →L[ℝ] E) (Mv : V →L[ℝ] V) (Mw : W →L[ℝ] W), Good s β → Good s β' → Good s η →
      Good s η' → (∀ x ∈ s, A x ∈ s) → (∀ x ∈ s, ∀ v, β' (A x) (fun i => A (v i)) = Mv (β x v)) →
      (∀ x ∈ s, ∀ v, η' (A x) (fun i => A (v i)) = Mw (η x v)) → (∀ a b, B (Mv a) (Mw b) = B a b) →
      ∀ z, (∀ i, z i ∈ s) → T β' η' (fun i => A (z i)) = T β η z) ∧
    (q' + q = 0 → ∀ β η z, T β η z = 0) ∧
    ∀ β η, Good s β → Good s η → ∀ y : Fin (q' + q + 1) → E, (∀ i, y i ∈ s) →
      wedgeSimplexIntegral B β η y = ((ε : ℤ) : ℝ) • genericCapTerm B β η y +
        ∑ k : Fin (q' + q + 1), ((-1 : ℝ) ^ k.val) • T β η (y ∘ k.succAbove)

def AlexanderWhitneyConvexOfStokes : Prop := StokesStraightSimplex → WedgeLeibnizRule → RadialHomotopyFormula → AlexanderWhitneyConvex
def PointwiseHomotopyOfConvex : Prop := AlexanderWhitneyConvex → ArtinGalois.PointwiseConeHomotopy.PointwiseHomotopyOperator

end ArtinGalois.StokesWedgeAlexanderWhitney
