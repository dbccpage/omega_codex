import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.InertiaProjectiveLifting (ActsOnFormByCyclotomicChar)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InertiaOfOpenSubgroup (Γ : Subgroup (padicAbsGaloisGroup p)) : Subgroup (padicInertiaSubgroup p) := Γ.comap (padicInertiaSubgroup p).subtype
def IsSectionConjOverInertia {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) : Prop :=
  ∃ s : InertiaOfOpenSubgroup p Γ →* E, Continuous s ∧
    (∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∧
    ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹
def NoStableNoncuspidalClassInExtension {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ c : π.ker, MaxCyc c → c ∉ Cusp x → ¬ ∃ S : Finset π.ker, ∀ (γ : E) (c' : π.ker),
    (c' : E) = γ * c * γ⁻¹ → ∃ z ∈ S, ConjCyc z c'
def ExistsSectionGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker →
    ∃ ρ, IsSectionConjOverInertia p π ρ ∧ isJointlyContinuousAction p (InertiaOfOpenSubgroup p Γ) π.ker ρ
def NoStableClassPassesToInertia : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    (∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      NoStableNoncuspidalClassInExtension p π x → NoStableNoncuspidalClass p ρ x) ∧
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)), GalHypS p (InertiaOfOpenSubgroup p Γ) π.ker ρ → SurfSys p ⊤ g a b →
      ActsOnFormByCyclotomicChar p ρ a b → NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) → NoStableMaximalProcyclicClass p ρ

def CappedGroupWeightsZeroOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → 1 ≤ g → ∀ Th, ThSpec p ρ ⊤ Th → 1 ≤ cappedWeightMultiplicity p x ⊤ Th 0 ∧ 1 ≤ cappedWeightMultiplicity p x ⊤ Th 1 ∧
      ∀ k : ℤ, k ≠ 0 → k ≠ 1 → (g = 1 → mult p (⊤ : Subgroup F) Th k = 0) ∧
        (mult p (⊤ : Subgroup F) Th k ≠ 0 → ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ThV,
          ThSpec p ρ V ThV → mult p V ThV k ≠ 0)

def ClosedGraphOfGroupsTheorem : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    (∃ d ∈ GaloisEigenclassElements p ρ, d ≠ 1) →
    ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (u u' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p (Fin.elim0 : Fin 0 → F) z D o t u u' gv nv α' β' y ∧ 0 < k ∧ k + 3 ≤ 3 * g ∧
      GaloisEigenclassElements p ρ ⊆ Cusp z ∧ (∀ s, MaxCyc (z s) ∧ WtC p ρ (z s) 1) ∧
      (∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧
        GaloisEigenclassElements p ρ1 ⊆ Cusp (y v) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)) ∧
      ((∀ v, gv v = 0) → OnlyWeightsZeroOne p ρ)

def ConditionDOfWAtNode : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    OnlyWeightsZeroOne p ρ → ∀ z : F, MaxCyc z → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ z → AbsoluteGrothendieck.MagnusFoxCusps.DepthAll p ρ

def MayerVietorisClosed : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (u u' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p (Fin.elim0 : Fin 0 → F) z D o t u u' gv nv α' β' y → 0 < k → (∀ s, MaxCyc (z s)) →
      (∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧ (gv v = 0 ∨ OnlyWeightsZeroOne p ρ1)) →
      OnlyWeightsZeroOne p ρ

def WeightTheoremGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)), GalHypS p (InertiaOfOpenSubgroup p Γ) π.ker ρ → SurfSys p ⊤ g a b →
      ActsOnFormByCyclotomicChar p ρ a b → NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) →
      (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ (∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
        (∑ᶠ k, s k) + 2 = 2 * g ∧ 1 ≤ s 0 ∧ AbsoluteGrothendieck.SenWeightsSurfaceGroups.Unif p ρ s) ∧ (g = 2 → OnlyWeightsZeroOne p ρ) ∧
      ∀ V : Subgroup π.ker, IsOpen (V : Set π.ker) → (∀ Th, ThSpec p ρ V Th → ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
        mult p V Th k = 0) → OnlyWeightsZeroOne p ρ
def WeightOccurrenceGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      NoStableNoncuspidalClassInExtension p π x → GaloisEigenclassElements p ρ ⊆ Cusp x ∧ OneDistributionPerCusp p (InertiaOfOpenSubgroup p Γ) π.ker ρ x ∧ UniformWeightsOpenGroups p (InertiaOfOpenSubgroup p Γ) π.ker ρ x ∧
      ∀ V N : Subgroup π.ker, IsOpen (V : Set π.ker) → IsOpen (N : Set π.ker) → N ≤ V →
        (∀ d ∈ Cusp x, d ∈ V → d ∈ N) → ∀ ThV ThN, ThSpec p ρ V ThV → ThSpec p ρ N ThN → ∀ k : ℤ,
          cappedWeightMultiplicity p x N ThN k + N.relIndex V * ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) =
            N.relIndex V * cappedWeightMultiplicity p x V ThV k + ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0))
def GenusZeroGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      g = 0 → OnlyWeightsZeroOne p ρ
def ConditionDOfWAtCuspsGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      OnlyWeightsZeroOne p ρ → ∀ c, ∃ ρ', IsSectionConjOverInertia p π ρ' ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ' (x c) ∧ AbsoluteGrothendieck.MagnusFoxCusps.DepthAll p ρ'
end
end AbsoluteGrothendieck.ClosedSurfaceGroups
