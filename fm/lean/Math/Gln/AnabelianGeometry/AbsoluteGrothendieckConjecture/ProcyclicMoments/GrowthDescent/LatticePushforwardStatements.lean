import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.GroupFromLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.PushforwardGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InvarianceStep : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (χ : ℤ_[p])
    (Q : Dist p F) (W : Subgroup F) (hW : IsOpen (W : Set F)) (h' : ℕ) (J : F → Lat p (Fin h'))
    (hJ : ContinuousOn J W) (i : ℕ) (ΦY : Module.End ℤ_[p] (Lat p (Fin h'))) (b : ℤ_[p]),
    (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) → Keeps (φ ^ p ^ i : MulAut F) W →
    (∀ x ∈ W, J ((φ ^ p ^ i : MulAut F) x) = ΦY (J x)) → IsCharacterEquivariant p φ χ Q W →
    b * χ ^ p ^ i = 1 → Inv p (latticePushforward p Q W hW J hJ) (b • ΦY)

def LinearFormEstimates : Prop :=
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (z : Lat p (Fin h)),
    Prim p z → ¬ Eig p (One p 2 L) z →
    ∃ n₀ C₁ : ℕ, ∀ k ≥ n₀, ∀ v ∈ cell p n₀ z, ∀ (h' : ℕ)
      (P : Lat p (Fin h') →ₗ[ℤ_[p]] Lat p (Fin h)) (ΦY : Module.End ℤ_[p] (Lat p (Fin h')))
      (b : ℤ_[p]),
      (∀ y, P (ΦY y) = (One p 2 L ^ p ^ k) (P y)) →
      (∀ y, ∃ (u : ℤ_[p]) (w : Lat p (Fin h)), P y = u • v + (p : ℤ_[p]) ^ k • w) →
      (∀ (u : ℤ_[p]) (w : Lat p (Fin h)), ∃ y, P y = u • v + (p : ℤ_[p]) ^ k • w) →
      ‖b - 1‖ ≤ (p : ℝ) ^ (-((k : ℤ) + 2)) →
      ∃ (s s'' : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p]) (C₀ : ℕ), C₀ ≤ C₁ ∧ 2 ≤ C₀ ∧ C₀ < k ∧
        (∃ e₁ e₂, s e₁ = 1 ∧ s'' e₁ = 0 ∧ s e₂ = 0 ∧ s'' e₂ = 1) ∧
        (∀ x ∈ FormCongruentOneSet p s k, ∀ t : ℕ,
          ‖s (((b • ΦY) ^ t) x) - s x‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ∧
          ‖s'' (((b • ΦY) ^ t) x) - s'' x‖ = ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(C₀ : ℤ))) ∧
        (∀ x, x ∈ FormCongruentOneSet p s k ↔ P x ∈ cell p k v) ∧
        ∀ x ∈ FormCongruentOneSet p s k, Prim p (P x) ∧ ¬ ∃ j : ℕ, Eig p (One p 2 L ^ p ^ j) (P x)

def OrderProperty : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (φ : MulAut F) (Q : Dist p F) (i : ℕ), PP p φ Q i → ∀ (W : Subgroup F)
    (hW : IsOpen (W : Set F)), HasAbelianisationCoordinates p W → ∀ (h' : ℕ) (J : F → Lat p (Fin h'))
    (hJ : ContinuousOn J W), (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) →
    ∀ (S : Set (Lat p (Fin h'))) (k : ℕ), IsClosed S → (∀ a ∈ S, cell p k a ⊆ S) →
    (∀ y ∈ W, J y ∈ S → y ∉ NN p 1 W ∧ IsNotEigenvector p φ W y) →
    OrdOn p (latticePushforward p Q W hW J hJ) S i

theorem growthOrderPushforward_holds : OrderProperty p := by
  intro F _ _ _ _ φ Q i hPP W hW hAb h' J hJ hhom S k hS hSk hgood
  exact ordOn_latticePushforward_of_isNotEigenvector p hPP W hW hAb J hJ hhom S hS k hSk hgood

def SubgroupLatticeConstruction : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    TopHyp p φ χ Q j → ∀ (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p])
    (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (c : ℕ), IsOpen (V : Set F) → Chart p V h π →
    (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) →
    (∀ c c' : Fin h → ℤ_[p], c ⬝ᵥ Ω.mulVec c' = 0 → ∀ k : ℕ, ∃ T : F → ZMod (p ^ k),
      IsLocallyConstant (fun x : V => T x) ∧ ∀ x ∈ V, ∀ y ∈ V, T (x * y) = T x + T y +
        PadicInt.toZModPow k ((∑ i, c i * π i x) * ∑ i, c' i * π i y)) →
    (∀ k : ℕ, Keeps (φ ^ p ^ (k + c) : MulAut F) V ∧
      (∀ y ∈ V, y⁻¹ * (φ ^ p ^ (k + c) : MulAut F) y ∈ NN p k V) ∧
      ∀ V' : Subgroup F, LevelKernelClosure p k V ≤ V' → V' ≤ V → ∀ lam, IsHom p V' lam → ∀ x ∈ V',
        ‖lam ((φ ^ p ^ (k + c) : MulAut F) x) - lam x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) →
    ∃ R : ℕ, ∀ (k : ℕ) (z' : F), 1 ≤ k → z' ∈ V → z' ∉ NN p 1 V →
      ∃ (W : Subgroup F) (hW : IsOpen (W : Set F)) (h' : ℕ) (J : F → Lat p (Fin h'))
        (hJ : ContinuousOn J W) (P : Lat p (Fin h') →ₗ[ℤ_[p]] Lat p (Fin h))
        (ΦY : Module.End ℤ_[p] (Lat p (Fin h'))),
        W ≤ V ∧ h' ≤ R * p ^ k ∧
        (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) ∧
        (∀ x ∈ W, P (J x) = fun i => π i x) ∧
        (∀ y, ∃ (u : ℤ_[p]) (w : Lat p (Fin h)),
          P y = u • (fun i => π i z') + (p : ℤ_[p]) ^ k • w) ∧
        (∀ (u : ℤ_[p]) (w : Lat p (Fin h)), ∃ y,
          P y = u • (fun i => π i z') + (p : ℤ_[p]) ^ k • w) ∧
        Keeps (φ ^ p ^ (k + c) : MulAut F) W ∧
        (∀ x ∈ W, J ((φ ^ p ^ (k + c) : MulAut F) x) = ΦY (J x)) ∧
        (∀ y i, ‖ΦY y i - y i‖ ≤ (p : ℝ) ^ (-2 : ℤ)) ∧
        ∀ B : ℝ, (∀ x g, IsInd p g ({y | P y ∈ cell p k (fun i => π i z')} ∩ cell p 1 x) →
            ‖latticePushforward p Q W hW J hJ g‖ ≤ B) →
          ∀ f, IsInd p f {x | z'⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ B

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
