import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {n G : ℕ}
def Dbl (x : Fin n → F) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n) : Prop :=
  ProP p D ∧ SurfSys p ⊤ G A B ∧ Continuous i ∧ Continuous i' ∧ Continuous r ∧
  (∀ z, r (i z) = z) ∧ (∀ z, r (i' z) = z) ∧ t c0 = 1 ∧ (∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹) ∧
  (∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P], ProP p P → ∀ (u u' : F →* P) (τ : Fin n → P), Continuous u →
    Continuous u' → τ c0 = 1 → (∀ c, u (x c) = τ c * u' (x c) * (τ c)⁻¹) →
    ∃! h : D →* P, Continuous h ∧ (∀ z, h (i z) = u z) ∧ (∀ z, h (i' z) = u' z) ∧ ∀ c, h (t c) = τ c) ∧
  (∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l' (i z) = 0) → (∀ z, l' (i' z) = 0) →
    om p A B l l' = - ∑ c, l (i (x c)) * l' (t c))
variable {H0 : Subgroup (padicInertiaSubgroup p)}
def Sc (ρ : H0 →* MulAut F) (W : Subgroup F) (y : F) (w : ℤ) : Prop :=
  ∃ (H : Subgroup (padicInertiaSubgroup p)) (a : ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H W ∧
    a ≠ 0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ u : ℤ_[p],
      (rankOneBaseCp p).ι u * a = (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ w : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • a) ∧ ∀ l, IsHom p W l → l (ρ σ y) = u * l y
def WtC (ρ : H0 →* MulAut F) (c : F) (w : ℤ) : Prop :=
  ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∀ y, IsLift W c y → Sc p ρ W y w
def OrthAll (c c' : D) : Prop :=
  ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys p W g' a' b' → ∀ y y', IsLift W c y → IsLift W c' y' → Orth p a' b' y y'
end

def ExistsSurfaceDouble : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : IsTopologicalGroup D) (_ : CompactSpace D)
      (_ : T2Space D) (_ : TotallyDisconnectedSpace D) (A B : Fin (2 * g + n - 1) → (⊤ : Subgroup D))
      (i i' : F →* D) (r : D →* F) (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 ∧
      (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j))))

def MaximalityPassesToDouble : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (∀ c : F, MaxCyc c → MaxCyc (i c)) ∧ (∀ c c' : F, ConjCyc (i c) (i c') → ConjCyc c c') ∧
    ∀ (W : Subgroup D) (c : F) (y : D), W.Normal → IsOpen (W : Set D) → IsLift W (i c) y →
      ∃ (s : D) (y0 : F), y = s * i y0 * s⁻¹ ∧ IsLift (W.comap i) c y0
def CuspProperties : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    (∀ c, MaxCyc (x c)) ∧ (∀ c c', c ≠ c' → ¬ ConjCyc (x c) (x c')) ∧
    ∀ c c' (s z : F), z ≠ 1 → z ∈ Cyc (x c) → s * z * s⁻¹ ∈ Cyc (x c') → c = c' ∧ s ∈ Cyc (x c)
def LocalProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ e : Fin n → Multiplicative ℤ_[p] →* F, (∀ c, Continuous (e c)) →
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) → ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      (∀ z, z⁻¹ * ρ σ z ∈ N) ∧ ∀ c, ∃ s ∈ N, ∀ a : ℤ_[p], ρ σ (e c (Multiplicative.ofAdd a)) =
        s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) * s⁻¹
def ActionExtendsToDouble : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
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
def SC_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 → ∀ c, d ∈ Cyc c → ∃ w, WtC p ρ c w) ∧
      ∀ (τ : H0) c w, WtC p ρ c w → WtC p ρ (ρ τ c) w
def WeightsOrthogonalInDoubleOfSumNeOne : Prop := MaximalityPassesToDouble p → ActionExtendsToDouble p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ c c' w w', WtC p ρ c w → WtC p ρ c' w' → w + w' ≠ 1 → OrthAll p (i c) (i c')
def CuspLiftsOrthogonal : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    2 ≤ n → ∀ c (y : F), OrthAll p (i y) (i (x c)) ∧ OrthAll p (i (x c)) (i y)

def AuxiliaryFinalStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ c : F, MaxCyc c → ∀ B : ℕ,
      (∀ (k : ℕ) (τ : Fin k → H0), (∀ i j, i ≠ j → ¬ ConjCyc (ρ (τ i) c) (ρ (τ j) c)) → k ≤ B) →
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)
def KappaProperty : Prop := CuspProperties p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ e : Fin n → Multiplicative ℤ_[p] →* F, (∀ c, Continuous (e c)) →
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) → ∀ Q : Dist p F,
    (∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ Cusp x, f d = 0) → Q f = 0) →
    ∃ κ : Fin n → Dist p ℤ_[p], (∀ c, κ c 1 = 0) ∧ ∀ (f : LocallyConstant F ℂ_[p])
      (h : Fin n → LocallyConstant ℤ_[p] ℂ_[p]), (∀ s z, f (s * z * s⁻¹) = f z) →
      (∀ c a, h c a = f (e c (Multiplicative.ofAdd a))) → Q f = f 1 * Q 1 + ∑ c, κ c (h c)
open scoped Classical in
def MomentEqIndexMulDistribution : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ → ∀ (j : ℕ) (Q : Dist p F), IsMomentDistribution p ρ j Q →
    ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th →
      ∀ f : LocallyConstant F ℂ_[p],
        (∀ z, f z = if hz : z ∈ V then (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0) →
        (V.index : ℂ_[p]) * Q f = pj p M V ψ Th j
def EigenhomKillsCusps : Prop := LocalProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (M : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : M → ℂ_[p]), M.Normal → IsOpen (M : Set F) →
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → isCyclotomicEigenHom p ρ M H k φ → k ≠ 1 →
      ∀ d : M, (d : F) ∈ Cusp x → φ d = 0
def TwofoldProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    g = 0 → ∀ (m : ℕ) (ψ : F →* Multiplicative (ZMod (p ^ m))) (c c' : Fin n), IsLocallyConstant ψ →
      (∀ b, b ≠ c → b ≠ c' → ψ (x b) = 1) → ∀ φ : ψ.ker → ℂ_[p], isContinuousHomToCp p ψ.ker φ →
      (∀ d : ψ.ker, (d : F) ∈ Cusp x → φ d = 0) → φ = 0
def RiemannHurwitzFree : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → IsFreeProP p (⊤ : Subgroup F) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) + V.index =
      1 + V.index * Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights
