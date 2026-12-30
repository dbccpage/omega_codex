import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def hasWeightIn (ρ : H0 →* MulAut F) (W : Subgroup F) (y : F) (w : ℤ) : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : W → ℂ_[p]) (hy : y ∈ W), IsOpen (H : Set (padicInertiaSubgroup p)) →
    H ≤ H0 → actionPreservesSubgroup p ρ H W → isCyclotomicEigenHom p ρ W H k φ → φ ⟨y, hy⟩ ≠ 0 → k = w

def u0_Wt (ρ : H0 →* MulAut F) (d : F) (w : ℤ) : Prop :=
  ∀ c : F, MaxCyc c → d ∈ Cyc c → ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) →
    ∀ y : F, IsLift W c y → hasWeightIn p ρ W y w

def u0_Prim (d : F) : Prop :=
  ∃ V0 : Subgroup F, IsOpen (V0 : Set F) ∧ d ∈ V0 ∧ ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V →
    V ≤ V0 → ∃ l : F → ℤ_[p], IsHom p V l ∧ l d ≠ 0

def formScaledByCyclotomic (ρ : H0 →* MulAut F) (W : Subgroup F) {g : ℕ} (a b : Fin g → W) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H W ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ l l' : F → ℤ_[p], IsHom p W l → IsHom p W l' →
      om p a b (fun x => l (ρ σ x)) (fun x => l' (ρ σ x)) =
        ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * om p a b l l'
end

def existsPadicPowerHom : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ c : F, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
      (∀ x, x ∈ Cyc c ↔ ∃ u, e u = x) ∧ (c ≠ 1 → Function.Injective e)

def memMaximalProcyclicOfNeOne : Prop :=
  existsPadicPowerHom p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ d : F, d ≠ 1 → ∃ c : F, MaxCyc c ∧ d ∈ Cyc c

def primitiveInOpenSubgroups : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ d : F, d ≠ 1 → u0_Prim p d

def existsUniqueWeightOnOpen : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ d ∈ GaloisEigenclassElements p ρ, ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → ∃ w : ℤ, hasWeightIn p ρ V d w

def weightIndependentOfSubgroup : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ d : F, (∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → ∃ w : ℤ, hasWeightIn p ρ V d w) →
      u0_Prim p d → ∃ w : ℤ, ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → hasWeightIn p ρ V d w

def procyclicLiftsKeepWeight : Prop :=
  existsPadicPowerHom p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (d : F) (w : ℤ), d ≠ 1 → (∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → hasWeightIn p ρ V d w) →
      u0_Wt p ρ d w

def actionKeepsMaximalProcyclic : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (τ : H0) (c d : F), (MaxCyc c → MaxCyc (ρ τ c)) ∧ (d ∈ Cyc c → ρ τ d ∈ Cyc (ρ τ c))

def actionKeepsWeight : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ (τ : H0) (d : F) (w : ℤ), u0_Wt p ρ d w → u0_Wt p ρ (ρ τ d) w

def openSubgroupFormScaledByCyclotomic : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ W : Subgroup F, IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W), SurfSys p W g' a' b' →
      formScaledByCyclotomic p ρ W a' b'

def WeightsOrthogonalOfSumNeOne : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ W : Subgroup F, IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W), SurfSys p W g' a' b' →
      formScaledByCyclotomic p ρ W a' b' → ∀ (y y' : F) (w w' : ℤ), y ∈ W → y' ∈ W → hasWeightIn p ρ W y w →
        hasWeightIn p ρ W y' w' → w + w' ≠ 1 → Orth p a' b' y y'

def boundedOrbitOpenStabiliser : Prop :=
  existsPadicPowerHom p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ c : F, MaxCyc c → ∀ B : ℕ,
      (∀ (k : ℕ) (τ : Fin k → H0), (∀ i j, i ≠ j → ¬ ConjCyc (ρ (τ i) c) (ρ (τ j) c)) → k ≤ B) →
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)

def weightMultiplicityIndexMul : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → (∀ d ∈ GaloisEigenclassElements p ρ, d ∈ N) →
      ∀ (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (Th' : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))),
        ThSpec p ρ N Th → ThSpec p ρ ⊤ Th' → ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
          mult p N Th k = N.index * mult p (⊤ : Subgroup F) Th' k

def senOperatorDiagonalisable : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th →
      ∃ K : Finset ℤ, (∀ k ∉ K, mult p N Th k = 0) ∧
        ∑ k ∈ K, mult p N Th k = Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N)

def riemannHurwitzSurfaceGroup : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
      Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) + 2 * N.index =
        2 + N.index * Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))

def weightMultiplicityDuality : Prop :=
  openSubgroupFormScaledByCyclotomic p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th →
      ∀ k : ℤ, mult p N Th k = mult p N Th (1 - k)

def existsProperOpenNormal : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ 2 ≤ N.index

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
