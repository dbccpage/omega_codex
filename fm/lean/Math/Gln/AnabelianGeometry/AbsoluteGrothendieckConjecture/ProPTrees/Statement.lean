import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement
namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Bdry {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (D : Subgroup F) {n : ℕ}
    (y : Fin n → D) (z : F) : Prop := ∃ e, ∃ v ∈ D, Cyc z = Cyc (v * y e * v⁻¹)

def GraphOf {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n k r : ℕ}
    (x : Fin n → F) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
    (gv nv : Fin r → ℕ) (α β : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v) : Prop :=
  (∀ v, IsClosed (D v : Set F) ∧ MarkSys p (α v) (β v) (y v)) ∧ (∀ b, ∃ s, z s = x b) ∧
  (∀ s, Bdry (D (o s)) (y (o s)) ((a s)⁻¹ * z s * a s) ∧ Bdry (D (t s)) (y (t s)) ((a' s)⁻¹ * z s * a' s)) ∧
  (∀ v e, ∃ s g, Cyc (y v e : F) = Cyc (g * z s * g⁻¹)) ∧
  ∀ b : Fin r → F → ZMod p, (∀ v, IsLocallyConstant (b v)) → (∀ v g, ∀ d ∈ D v, b v (g * d) = b v g) →
    (∀ s g, b (o s) (g * a s) = b (t s) (g * a' s)) → ∀ v v' g g', b v g = b v' g'

def TwistOn {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (D : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D) : Prop :=
  Continuous f ∧ (∀ σ τ, f (σ * τ) = f σ * ρ ⟨σ, h σ.2⟩ (f τ)) ∧
    ∀ σ (d : D), ((ρ1 σ d : D) : F) = f σ * ρ ⟨σ, h σ.2⟩ d * (f σ)⁻¹

def GraphOfGroupsVertexTheorem : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y ∧ GaloisEigenclassElements p ρ ⊆ Cusp z ∧ (∀ s, MaxCyc (z s) ∧ WtC p ρ (z s) 1) ∧
      ∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧
        GaloisEigenclassElements p ρ1 ⊆ Cusp (y v) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)

def TreeStabilisersFree : Prop := p ≠ 2 →
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.orthogonalProcyclicHypotheses p g a b c → 0 < k →
    ∃ (r : ℕ) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (u u' : Fin k → F) (gv nv : Fin r → ℕ)
      (α β : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p (Fin.elim0 : Fin 0 → F) c D o t u u' gv nv α β y ∧ ∑ v, nv v = 2 * k ∧
      (∑ v, gv v) + k + 1 = g + r
end
end AbsoluteGrothendieck.ProPTreeDecomposition
