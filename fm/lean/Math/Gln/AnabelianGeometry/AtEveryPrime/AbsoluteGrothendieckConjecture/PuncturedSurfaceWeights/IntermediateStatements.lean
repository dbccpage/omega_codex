import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspPropertiesAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    (∀ c, MaxCyc (x c)) ∧ (∀ c c', c ≠ c' → ¬ ConjCyc (x c) (x c')) ∧
    ∀ c c' (s z : F), z ≠ 1 → z ∈ Cyc (x c) → s * z * s⁻¹ ∈ Cyc (x c') → c = c' ∧ s ∈ Cyc (x c)

def LocalPropertyAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ e : Fin n → Multiplicative ℤ_[p] →* F, (∀ c, Continuous (e c)) →
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      (∀ z, z⁻¹ * ρ σ z ∈ N) ∧ ∀ c, ∃ s ∈ N, ∀ a : ℤ_[p], ρ σ (e c (Multiplicative.ofAdd a)) =
        s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) * s⁻¹

def ActionExtendsToDoubleAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys p W g' a' b' → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧
        (∀ z, z⁻¹ * φ z ∈ W) ∧ ∀ l l', IsHom p W l → IsHom p W l' →
          om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l'

def SC_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 → ∀ c, d ∈ Cyc c → ∃ w, WtC p ρ c w) ∧
      ∀ (τ : H0) c w, WtC p ρ c w → WtC p ρ (ρ τ c) w

def WeightsOrthogonalInDoubleOfSumNeOneAtEveryPrime : Prop := MaximalityPassesToDouble p → ActionExtendsToDoubleAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ c c' w w', WtC p ρ c w → WtC p ρ c' w' → w + w' ≠ 1 → OrthAll p (i c) (i c')

def AuxiliaryFinalStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ c : F, MaxCyc c → ∀ B : ℕ,
      (∀ (k : ℕ) (τ : Fin k → H0), (∀ i j, i ≠ j → ¬ ConjCyc (ρ (τ i) c) (ρ (τ j) c)) → k ≤ B) →
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)

def CuspDistributionOnClassFunctionsAtEveryPrime : Prop := CuspPropertiesAtEveryPrime p → 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ e : Fin n → Multiplicative ℤ_[p] →* F, (∀ c, Continuous (e c)) →
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) → ∀ Q : Dist p F,
    (∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ Cusp x, f d = 0) → Q f = 0) →
    ∃ κ : Fin n → Dist p ℤ_[p], (∀ c, κ c 1 = 0) ∧ ∀ (f : LocallyConstant F ℂ_[p])
      (h : Fin n → LocallyConstant ℤ_[p] ℂ_[p]), (∀ s z, f (s * z * s⁻¹) = f z) →
      (∀ c a, h c a = f (e c (Multiplicative.ofAdd a))) → Q f = f 1 * Q 1 + ∑ c, κ c (h c)

open scoped Classical in
def MomentEqIndexMulDistributionAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
    ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th →
      ∀ f : LocallyConstant F ℂ_[p],
        (∀ z, f z = if hz : z ∈ V then (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0) →
        (V.index : ℂ_[p]) * Q f = pj p M V ψ Th j

def EigenhomKillsCuspsAtEveryPrime : Prop := LocalPropertyAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (M : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : M → ℂ_[p]), M.Normal → IsOpen (M : Set F) →
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → isCyclotomicEigenHom p ρ M H k φ → k ≠ 1 →
      ∀ d : M, (d : F) ∈ Cusp x → φ d = 0

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights
