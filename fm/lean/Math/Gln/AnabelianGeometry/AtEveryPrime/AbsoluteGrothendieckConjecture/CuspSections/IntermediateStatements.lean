import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements

namespace AbsoluteGrothendieck.TruncatedMagnusSeries
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EX_Cut_atEveryPrime : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ n f f', Coc p ρ f → Coc p ρ f' → ∃ Θ, Der p ρ μ n f f' Θ

def LogarithmPropertiesAtEveryPrime : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ f z, TwistActsByCharacterPower p ρ f z → ∀ Θ, Der p ρ μ 3 f f Θ → ∃ ξ : W0 R 3 → ℂ_[p], ξ emptyWord = 0 ∧
      (∀ i, ξ ⟨[i], by simp⟩ = padicIntToComplexPadic p (μ z [i])) ∧ infiniteMatrixMulVec p Θ ξ = ξ

def FirstReductionStatementAtEveryPrime : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ e : Multiplicative ℤ_[p] →* V, Continuous e → Function.Injective e →
      Near p H (fun σ => ρ σ (e (Multiplicative.ofAdd 1)) =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) →
      ∀ f, Coc p ρ f → Near p H (fun σ => f σ ∈ e.range) → Tr p ρ μ ⊤ f 1

def DerivativeDiagonalisableLengthTwoAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → ∀ Θ, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ →
      isDiagonalisableZeroOne p (Matrix.of fun i j => Θ ⟨[i], by simp⟩ ⟨[j], by simp⟩) ∧ isDiagonalisableIntEigen p Θ

def HodgeTateOfEigenvectorSpanAtEveryPrime : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ → KK p Θ = ⊤ → isHodgeTateAugmentationModCube p H V ρ

def HypothesesPassToTwistAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (f : H0 → F) (ρ' : H0 →* MulAut F), Continuous f → (∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) →
      (∀ σ z, ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) →
      MarkedGaloisHypothesesAtEveryPrime p H0 F ρ' α β x ∧ GaloisEigenclassElements p ρ' ⊆ GaloisEigenclassElements p ρ ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ')

def CuspSectionDerivativePropertyAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e →
    ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → ∀ f, Coc p ρ f → ∀ c (v : V), TwistActsByCharacterPower p ρ f (v * x c * v⁻¹) →
      Tr p ρ μ ⊤ f 1

def MarkedVertexDataAtEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (D : Subgroup F) {g n : ℕ} (α β : Fin g → D) (y : Fin n → D) : Prop :=
  IsClosed (D : Set F) ∧ (∀ e (t : F), t * y e = y e * t → t ∈ D) ∧
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
      TwistOn p ρ D H1 h f ρ1 ∧ MarkedGaloisHypothesesAtEveryPrime p H1 D ρ1 α β y ∧ GaloisEigenclassElements p ρ1 ⊆ Cusp y ∧ OnlyWeightsZeroOne p ρ1

def VertexGroupPresentationAtEveryPrime : Prop := OpenSubgroupTypeWithCusps p → LinkStatementAtEveryPrime p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (D : Subgroup F) (g n : ℕ) (α β : Fin g → D) (y : Fin n → D), isJointlyContinuousAction p H0 F ρ → MarkedVertexDataAtEveryPrime p ρ D α β y →
    (∀ z, Bdry D y z → ∃ f, Coc p ρ f ∧ TwistActsByCharacterPower p ρ f z) ∧
    ∃ (HG : Subgroup (padicInertiaSubgroup p)) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (ρG : HG →* MulAut G) (g' m : ℕ) (α' β' : Fin g' → G) (x : Fin (m + 1) → G)
      (e : Multiplicative ℤ_[p] →* G) (ι : G →* F) (f0 : H0 → F),
      MarkedGroupHypothesesAtEveryPrime p HG G ρG α' β' x e ∧ Continuous ι ∧ ι.range = D ∧ Coc p ρ f0 ∧
      HoldsNearOnePair p H0 HG (fun σ σ' => ∀ γ, ι (ρG σ' γ) = f0 σ * ρ σ (ι γ) * (f0 σ)⁻¹) ∧
      ∀ f z, Coc p ρ f → Bdry D y z → TwistActsByCharacterPower p ρ f z → ∃ (c : HG → G) (k : Fin (m + 1)) (v : G),
        Coc p ρG c ∧ TwistActsByCharacterPower p ρG c (v * x k * v⁻¹) ∧ HoldsNearOnePair p H0 HG fun σ σ' => f σ = ι (c σ') * f0 σ

def VertexSectionsTrivialAtEveryPrime : Prop := OpenSubgroupTypeWithCusps p → LinkStatementAtEveryPrime p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ0, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0 →
    ∀ (D : Subgroup F) (g n : ℕ) (α β : Fin g → D) (y : Fin n → D), MarkedVertexDataAtEveryPrime p ρ D α β y →
    ∀ (s : F) f z, Coc p ρ f → Bdry D y z → TwistActsByCharacterPower p ρ f z → Tr p ρ μ (KK p Θ0) f s →
      (∀ d ∈ D, seriesLinearPart (mu0 p μ 2 d) ∈ KK p Θ0) ∧
      ∀ f' z', Coc p ρ f' → Bdry D y z' → TwistActsByCharacterPower p ρ f' z' → Tr p ρ μ (KK p Θ0) f' s

def HT_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → isHodgeTateAugmentationModCube p H0 F ρ

end

end AbsoluteGrothendieck.TruncatedMagnusSeries
