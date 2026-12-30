import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.Statement

namespace AbsoluteGrothendieck.CrossedHomProP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def polynomialEndAction {G : Type} [Group G] (α : G →* G) (m : Polynomial ℤ_[p]) (l : G → ℤ_[p]) (x : G) :
    ℤ_[p] :=
  m.sum fun i c => c * l ((⇑α)^[i] x)

def Crossed {G : Type} [Group G] (N : Subgroup G) [N.Normal] (D : G → (G ⧸ N) → ℤ_[p]) : Prop :=
  ∀ x y q, D (x * y) q = D x q + D y ((x : G ⧸ N)⁻¹ * q)

open Classical in
def ExistsFoxData : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (h : ℕ)
    (a : Fin h → (⊤ : Subgroup G)), ProP p G → IsOpen (N : Set G) → FreeSys p ⊤ h a →
    ∃ D : Fin h → G → (G ⧸ N) → ℤ_[p], (∀ i q, Continuous fun x => D i x q) ∧
      (∀ i, Crossed p N (D i)) ∧
      ∀ x q, ∑ i, (D i x (q * (((a i : G) : G ⧸ N))⁻¹) - D i x q) =
        (if q = (x : G ⧸ N) then 1 else 0) - (if q = 1 then 1 else 0)

def FreeCaseContinuousEndomorphism : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (α : G →* G)
    (m : Polynomial ℤ_[p]) (ε : ℕ),
    ProP p G → IsOpen (N : Set G) → (∀ x, x⁻¹ * α x ∈ N) →
    (∀ x : G, x ^ ε ∈ N ⊔ commutator G) → IsFreeProP p (⊤ : Subgroup G) →
    ((∀ l, IsHom p N l → ∀ x ∈ N, polynomialEndAction p α m l x = 0) → (N.index : ℤ_[p]) ∣ m.eval 1) ∧
    ((∀ l, IsHom p N l → ∀ x ∈ N, ∀ g : G, polynomialEndAction p α m l (g * x * g⁻¹) = polynomialEndAction p α m l x) →
      (N.index : ℤ_[p]) ∣ ε * m.eval 1)

def LiftExists : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ψ : MulAut F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (u : ℤ_[p]), ProP p F → Continuous ψ → SurfSys p ⊤ g a b → FormMul p a b ψ u →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (pr : G →* F) (α : G →* G) (r : G), ProP p G ∧ IsFreeProP p (⊤ : Subgroup G) ∧ Continuous pr ∧
      Function.Surjective pr ∧ Continuous α ∧ (∀ v, pr (α v) = ψ (pr v)) ∧
      pr.ker = (Subgroup.normalClosure ({r} : Set G)).topologicalClosure ∧
      ∀ l, IsHom p pr.ker l → l (α r) = u * l r

def ReductionProperty : Prop := FreeCaseContinuousEndomorphism p → LiftExists p → CoverHomologyAutomorphismBound p

end
end AbsoluteGrothendieck.CrossedHomProP
