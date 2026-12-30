import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo Reg)
noncomputable section

def Nf_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (n : ℕ) (y : Fin n → K) (M : ℕ+)
    (r : Fin n → Ω) (a : Fin n → ℕ) (g : Ω), Function.Injective y →
    (∀ c : Fin n, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) →
    (∀ c : Fin n, a c < (M : ℕ)) → g ≠ 0 → Reg K g →
    (∀ γ ∈ Geo K Ω, γ (g / ∏ c : Fin n, r c ^ a c) = g / ∏ c : Fin n, r c ^ a c) →
    ∑ c : Fin n, a c + (M : ℕ) < (M : ℕ) * (Finset.univ.filter fun c : Fin n => a c ≠ 0).card

variable (p : ℕ) [Fact p.Prime]
def Eig_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (x : Fin (m + 3) → F) (M : ℕ+) (ζ : ℂ_[p])
    (l : F → ZMod M), ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x → IsPrimitiveRoot ζ (M : ℕ) → IsLocallyConstant l →
    (∀ u v : F, l (u * v) = l u + l v) → (∀ c : Fin (m + 3), l (x c) = 0 ↔ 3 ≤ c.val) →
    ∃ w : F → ℂ_[p], Continuous w ∧ (∀ u v : F, w (u * v) = w u + ζ ^ (l u).val * w v) ∧
      (∀ c : Fin (m + 3), w (x c ^ (M : ℕ)) = 0) ∧ w (x 0 * x 2 * (x 0)⁻¹ * (x 2)⁻¹) ≠ 0

def IsCuspidalEigenHom {F : Type} [Group F] [TopologicalSpace F] {n : ℕ} (x : Fin n → F) (U : Subgroup F) (lam : F →* (Qb p)ˣ)
    (w : F → ℂ_[p]) : Prop := (∃ u ∈ U, w u ≠ 0) ∧ ContinuousOn w (U : Set F) ∧
  (∀ u ∈ U, ∀ v ∈ U, w (u * v) = w u + w v) ∧
  (∀ (c : Fin n) (f : F) (a : ℕ), f * x c ^ a * f⁻¹ ∈ U → w (f * x c ^ a * f⁻¹) = 0) ∧
  ∀ (f : F), ∀ u ∈ U, w (f * u * f⁻¹) = algebraMap (Qb p) ℂ_[p] (lam f : Qb p) * w u
def Wt1 {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ) (U : Subgroup π.ker)
    (w : π.ker → ℂ_[p]) : Prop := ∃ W : Subgroup E, IsOpen (W : Set E) ∧ ∀ e ∈ W, ∀ u ∈ U,
  w (MulAut.conjNormal e u) = chi p (π e : padicAbsGaloisGroup p) * (π e : padicAbsGaloisGroup p) • w u
def Dual_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (n : ℕ)
    (x : Fin n → π.ker) (U : Subgroup π.ker) (lam : π.ker →* (Qb p)ˣ) (w : π.ker → ℂ_[p]),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U → ProfiniteSurfaceGroupLocal.QuotientIsMarkedExtension p π x U →
    IsCuspidalEigenHom p x U lam w → ∃ w' : π.ker → ℂ_[p], Wt1 p π U w' ∧ (IsCuspidalEigenHom p x U lam w' ∨ IsCuspidalEigenHom p x U lam⁻¹ w')

end
end AbsoluteGrothendieck.PuncturedLineGroup
