import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModuleExistsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) → Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsModAtEveryPrime X V d e R b ab D T

def Rk_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), 2 ≤ M.R

def Dim_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.MarkedFormHasWeight 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0

def Ad_Cut_atEveryPrime : Prop := Dim_Cut_atEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M),
    (∀ c : Fin M.h → ℂ_[p], M.MarkedFormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

theorem ex_of_atEveryPrime (h1 : CleanPairModuleExistsAtEveryPrime p) (h3 : Rk_Cut_atEveryPrime p) (h4 : Dim_Cut_atEveryPrime p)
    (h5 : Ad_Cut_atEveryPrime p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : MarkedGroupDataExistAtEveryPrime p := by
  refine ⟨he, hG, trivial, fun X => ⟨trivial, h1 X, fun M => ⟨h3 X M, ?_, trivial, trivial, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ex

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fox_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ β0 : M'.B → z.G.CC, β0 = (fun a => z.β (π a)) →
    Lin z.G.io β0 ∧ (∀ i j, Tate (M'.T i j)) ∧ (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = z.β a) ∧
    (∃ x w i0, Split p β0 (M'.T.map (onS z.G.io β0)) x w ∧ x i0 = 0 ∧
      dd β0 (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd β0 (fun r => M'.ab (M'.b r)) (w i) = 0) ∧
    IsSublatticeBasisIso k z.β z.T (fun r => M.ab (M.b r)) β0 (M'.T.map (onS z.G.io β0)) fun r => M'.ab (M'.b r)

def Eta_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M), ∃ c C : ℝ, 0 < c ∧
    ∀ (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z') (μ : ℝ), 0 < μ → (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) →
    ∀ x' κ, z'.RepresentsMarkedClass x' → z.RepresentsMarkedClass κ → ‖x' - s.φ κ‖ ≤ μ →
      (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta κ i j)‖ ≤ c * μ) ∧
      (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ c * μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def FoxMatrixPropertyAtEveryPrime : Prop := MarkedGroupDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPointAtEveryPrime p → SenCommutesTwistedEquivariantMapAtEveryPrime p → Fox_Cut_atEveryPrime p

def EtaBoundStatementAtEveryPrime : Prop := EtaExistsUnique p → EtaEmbeddingNaturality p → EtaBoundByIndex p → ClassesOfPointAtEveryPrime p → Eta_Cut_atEveryPrime p

def StepBoundStatementAtEveryPrime : Prop := MarkedGroupDataExistAtEveryPrime p → FunAuxiliaryStatement p → SplittingProperty p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p → Cmp_Cut p → Iso_Cut p →
  Fox_Cut_atEveryPrime p → Eta_Cut_atEveryPrime p → StepPropertiesAtEveryPrime p

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DataAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    Bare p M.d M.e M.R act c up U M.T

def delAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : Fin M.R → M.B := fun r => M.ab (M.b r)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InCAtEveryPrime : Prop where
  ex : MarkedGroupDataExistAtEveryPrime p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPointAtEveryPrime p

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def foxColumnMatrix₂AtEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) {m : ℕ}
    (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC)) :
    Matrix (Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC) :=
  fun r t => Sum.elim (fun l => onZ z.G.io z.β (M.D (M'.b l : X.F) r)) (fun j => Ψ2 r j) t

def FoxBasisSublatticeAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ (m n : ℕ) (q : Fin m → Fin M.h → ℤ_[p]) (ξ : Fin n → Fin M.h → ℤ_[p])
      (Ψ2 : Matrix (Fin M.R) (Fin m) (PowerSeries z.G.CC))
      (Θ : Matrix (Fin M'.R ⊕ Fin m) (Fin n × Fin M.R) (PowerSeries z.G.CC))
      (Θ' : Matrix (Fin n × Fin M.R) (Fin M'.R ⊕ Fin m) (PowerSeries z.G.CC)),
      (∀ j, ¬ Cong k (q j) 0) ∧ (∀ j j', Cong k (q j) (q j') → j = j') ∧
      (∀ a, ∃ i, Cong k a (ξ i)) ∧ (∀ i i', Cong k (ξ i) (ξ i') → i = i') ∧
      (∀ r j, Hol z.β (Ψ2 r j)) ∧
      (∀ t u, Hol (fun a => z.β (π a)) (Θ t u) ∧ Hol (fun a => z.β (π a)) (Θ' u t)) ∧
      (∀ (r : Fin M.R) (u : Fin n × Fin M.R), (foxColumnMatrix₂AtEveryPrime p M M' z Ψ2 * Θ) r u =
        if r = u.2 then es (z.β (ξ u.1)) else 0) ∧ Θ * Θ' = 1 ∧
      ∀ j, dd z.β (fun r => M.ab (M.b r)) (fun r => Ψ2 r j) = es (z.β (q j)) - 1

def FoxBasisSublatticeOfInputsAtEveryPrime : Prop := MarkedGroupDataExistAtEveryPrime p → FunAuxiliaryStatement p → ClassesOfPointAtEveryPrime p → FoxBasisSublatticeAtEveryPrime p

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FoxSplittingSublatticeAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    ∃ x w i0, Split p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) x w ∧ x i0 = 0 ∧
      dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) (w i) = 0

def FoxSplittingSublatticeOfInputsAtEveryPrime : Prop := MarkedGroupDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPointAtEveryPrime p → SenCommutesTwistedEquivariantMapAtEveryPrime p → FoxSplittingSublatticeAtEveryPrime p

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end
