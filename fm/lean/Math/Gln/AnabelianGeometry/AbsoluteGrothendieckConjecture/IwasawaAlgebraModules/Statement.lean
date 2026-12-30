import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement
namespace AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsChi {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) : Prop :=
  ∀ σ a i, act σ a i = ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * a i
def IsFoxMatrix {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    {h : ℕ} (b : Fin h → F) (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) : Prop :=
  ∀ (σ : H0) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ), IsPPowerOrderChar p ⊤ ψ → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j,
    φ ⟨ρ σ (b j), Subgroup.mem_top _⟩ = ∑ i, φ ⟨b i, Subgroup.mem_top _⟩ *
      evalPadicIntSeries p (fun k => (ψ ⟨b k, Subgroup.mem_top _⟩ : ℂ_[p]) - 1) (U σ i j)

def GenusZeroHodgeTateJets : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (d : ℕ) (x : Fin (d + 1 + 0 + 1) → F), MarkedGaloisHypotheses p H0 F ρ (Fin.elim0 : Fin 0 → F) Fin.elim0 x →
    ∀ c, AtCusp p ρ (x c) → ∀ act, IsChi p act →
    ∃ U, IsFoxMatrix p ρ (fun i : Fin (d + 1 + 0) => x i.castSucc) U ∧ hasGaloisHodgeTateJetsCocycle p (d + 1 + 0) (d + 1 + 0) act H0 U

def GenusZeroLeafSenSplitting : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (d : ℕ) (x : Fin (d + 1 + 0 + 1) → F), MarkedGaloisHypotheses p H0 F ρ (Fin.elim0 : Fin 0 → F) Fin.elim0 x →
    ∀ c, AtCusp p ρ (x c) → ∃ act cc up U, IsChi p act ∧ isHodgeTateDatum p d 0 act cc up ∧
      IsFoxMatrix p ρ (fun i : Fin (d + 1 + 0) => x i.castSucc) U ∧
      (∃ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (_ : liesOverOpenImage d 0 act cc up S), W4Norm S ∧ S.sDom) ∧
      ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (O : liesOverOpenImage d 0 act cc up S), W4Norm S → S.sDom →
        ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
          ∃ D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y, openImageSenDataCompat O Y H0 U D ∧
            ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
              AbsoluteGrothendieck.SenModuleBundle.Stmt.leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N
end
end AbsoluteGrothendieck.IwasawaAlgebraModules
