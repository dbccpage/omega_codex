import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.CrossedHomProP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def act {F : Type} [Group F] (ψ : MulAut F) (m : Polynomial ℤ_[p]) (l : F → ℤ_[p]) (x : F) :
    ℤ_[p] :=
  m.sum fun i c => c * l ((ψ ^ i) x)

def PolyAnnihilatesAbelianization {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (ψ : MulAut F)
    (m : Polynomial ℤ_[p]) : Prop :=
  ∀ l, IsHom p N l → ∀ x ∈ N, act p ψ m l x = 0

def PolyAnnihilatesModInvariants {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (ψ : MulAut F)
    (m : Polynomial ℤ_[p]) : Prop :=
  ∀ l, IsHom p N l → ∀ x ∈ N, ∀ g : F, act p ψ m l (g * x * g⁻¹) = act p ψ m l x

def FormMul {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} (a b : Fin g → (⊤ : Subgroup F))
    (ψ : MulAut F) (u : ℤ_[p]) : Prop :=
  ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' →
    om p a b (fun z => l (ψ z)) (fun z => l' (ψ z)) = u * om p a b l l'

def CoverHomologyAutomorphismBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F) [N.Normal] (ψ : MulAut F)
    (m : Polynomial ℤ_[p]) (ε : ℕ),
    ProP p F → IsOpen (N : Set F) → Continuous ψ → (∀ x, x⁻¹ * ψ x ∈ N) →
    (∀ x : F, x ^ ε ∈ N ⊔ commutator F) →
    (IsFreeProP p (⊤ : Subgroup F) → (PolyAnnihilatesAbelianization p N ψ m → (N.index : ℤ_[p]) ∣ m.eval 1) ∧
      (PolyAnnihilatesModInvariants p N ψ m → (N.index : ℤ_[p]) ∣ ε * m.eval 1)) ∧
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (u : ℤ_[p]), SurfSys p ⊤ g a b →
      FormMul p a b ψ u →
      (PolyAnnihilatesAbelianization p N ψ m → (N.index : ℤ_[p]) ∣ (1 - u) * m.eval 1) ∧
      (PolyAnnihilatesModInvariants p N ψ m → (N.index : ℤ_[p]) ∣ ε * ((1 - u) * m.eval 1))

def ExistsCompleteCurveInstance : Prop :=
  ∀ n : ℕ, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (N : Subgroup F)
    (_ : N.Normal) (ψ : MulAut F) (m : Polynomial ℤ_[p]),
    ProP p F ∧ IsOpen (N : Set F) ∧ Continuous ψ ∧ (∀ x, x⁻¹ * ψ x ∈ N) ∧
    (∀ x : F, x ^ (p ^ n) ∈ N ⊔ commutator F) ∧ IsFreeProP p (⊤ : Subgroup F) ∧ N.index = p ^ n ∧
    PolyAnnihilatesAbelianization p N ψ m ∧ m.Monic ∧ m.eval 1 = -(p : ℤ_[p]) ^ n ∧ PolyAnnihilatesModInvariants p N ψ 1

end
end AbsoluteGrothendieck.CrossedHomProP
