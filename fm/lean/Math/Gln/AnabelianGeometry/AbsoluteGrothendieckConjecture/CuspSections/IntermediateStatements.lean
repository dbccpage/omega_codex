import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Statement
namespace AbsoluteGrothendieck.TruncatedMagnusSeries
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev W0 (R n : ℕ) : Type := {w : List (Fin R) // w.length ≤ n}
instance W0_finite (R n : ℕ) : Finite (W0 R n) := (List.finite_length_le (α := Fin R) (n := n)).to_subtype
instance W0_fintype (R n : ℕ) : Fintype (W0 R n) := Fintype.ofFinite _
abbrev emptyWord {R n : ℕ} : W0 R n := ⟨[], Nat.zero_le n⟩
def truncMul {K : Type} [CommRing K] {R n : ℕ} (x y : W0 R n → K) : W0 R n → K := fun w =>
  ∑ u : W0 R n, ∑ v : W0 R n, if u.1 ++ v.1 = w.1 then x u * y v else 0
def truncOne {K : Type} [CommRing K] {R n : ℕ} : W0 R n → K := fun w => if w.1 = [] then 1 else 0
def mu0 {V : Type} {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) (v : V) : W0 R n → ℂ_[p] :=
  fun w => padicIntToComplexPadic p (μ v w.1)
def seriesLinearPart {K : Type} {R : ℕ} (u : W0 R 2 → K) : Fin R → K := fun i => u ⟨[i], by simp⟩
def truncateLengthTwo {K : Type} {R : ℕ} (u : W0 R 3 → K) : W0 R 2 → K := fun w => u ⟨w.1, w.2.trans (by norm_num)⟩
def linZ {I J : Type} [Fintype I] (L : J → I → ℤ_[p]) (u : I → ℂ_[p]) : J → ℂ_[p] :=
  fun j => ∑ i, padicIntToComplexPadic p (L j i) * u i

def Near (H : Subgroup (padicInertiaSubgroup p)) (P : H → Prop) : Prop :=
  ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H ∧
    ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H1 → P σ
def HoldsNearOnePair (H H' : Subgroup (padicInertiaSubgroup p)) (P : H → H' → Prop) : Prop :=
  ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H ∧ H1 ≤ H' ∧
    ∀ (σ : H) (σ' : H'), (σ : padicInertiaSubgroup p) = σ' → (σ : padicInertiaSubgroup p) ∈ H1 → P σ σ'
def Coc {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] (ρ : H →* MulAut V)
    (f : H → V) : Prop :=
  ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H ∧
    ContinuousOn f {σ | (σ : padicInertiaSubgroup p) ∈ H1} ∧
    ∀ σ τ : H, (σ : padicInertiaSubgroup p) ∈ H1 → (τ : padicInertiaSubgroup p) ∈ H1 → f (σ * τ) = f σ * ρ σ (f τ)
def TwistActsByCharacterPower {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] (ρ : H →* MulAut V)
    (f : H → V) (z : V) : Prop :=
  ∃ e : Multiplicative ℤ_[p] →* V, Continuous e ∧ e (Multiplicative.ofAdd 1) = z ∧
    Near p H fun σ => f σ * ρ σ z * (f σ)⁻¹ = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
def Der {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] (ρ : H →* MulAut V) {R : ℕ}
    (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) (f f' : H → V) (Θ : W0 R n → W0 R n → ℂ_[p]) : Prop :=
  ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix (W0 R n) (W0 R n) ℤ_[p]),
    IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H ∧
    (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : V) (w : W0 R n),
      μ (f σ * ρ σ v * (f' σ)⁻¹) w.1 = ∑ w', B σ w w' * μ v w'.1) ∧
    isContinuousPadicRep p H1 B ∧ isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ
def KK {R : ℕ} (Θ : W0 R 2 → W0 R 2 → ℂ_[p]) : Submodule ℂ_[p] (Fin R → ℂ_[p]) :=
  Submodule.span ℂ_[p] {y | ∃ (u : W0 R 2 → ℂ_[p]) (k : ℤ), infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u ∧ y = seriesLinearPart u}
def Tr {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] (ρ : H →* MulAut V) {R : ℕ}
    (μ : V → List (Fin R) → ℤ_[p]) (K : Submodule ℂ_[p] (Fin R → ℂ_[p])) (f : H → V) (g : V) : Prop :=
  ∀ Θ, Der p ρ μ 2 f (fun _ => 1) Θ → ∃ u : W0 R 2 → ℂ_[p], u emptyWord = 1 ∧
    infiniteMatrixMulVec p Θ u = 0 ∧ seriesLinearPart u + seriesLinearPart (mu0 p μ 2 g) ∈ K

def SpanningStatement : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] (R : ℕ) (b : Fin R → (⊤ : Subgroup V))
    (μ : V → List (Fin R) → ℤ_[p]), IsMagnusSeries₂ p b μ → ∀ n,
    Submodule.span ℂ_[p] (Set.range (mu0 p μ n)) = ⊤
def HomActsByPadicMatrix : Prop := ∀ (V' : Type) [Group V'] [TopologicalSpace V'] [IsTopologicalGroup V']
    [CompactSpace V'] [T2Space V'] [TotallyDisconnectedSpace V'] (R' : ℕ) (b' : Fin R' → (⊤ : Subgroup V'))
    (μ' : V' → List (Fin R') → ℤ_[p]), ProP p V' → IsFreeProPBasis p ⊤ R' b' → IsMagnusSeries₂ p b' μ' →
    ∀ (V : Type) [Group V] [TopologicalSpace V] (R : ℕ) (b : Fin R → (⊤ : Subgroup V))
    (μ : V → List (Fin R) → ℤ_[p]), IsMagnusSeries₂ p b μ → ∀ ι : V' →* V, Continuous ι → ∀ n,
    ∃ L : W0 R n → W0 R' n → ℤ_[p], ∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1
def EX_Cut : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ n f f', Coc p ρ f → Coc p ρ f' → ∃ Θ, Der p ρ μ n f f' Θ
def DerivativeCommutesEquivariant : Prop := ∀ (H' : Subgroup (padicInertiaSubgroup p)) (V' : Type) [Group V'] [TopologicalSpace V']
    (ρ' : H' →* MulAut V') (R' : ℕ) (b' : Fin R' → (⊤ : Subgroup V')) (μ' : V' → List (Fin R') → ℤ_[p]),
    IsMagnusSeries₂ p b' μ' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] (ρ : H →* MulAut V) (R : ℕ)
    (μ : V → List (Fin R) → ℤ_[p]) (ι : V' → V) (n n' : ℕ) (L : W0 R n → W0 R' n' → ℤ_[p]),
    (∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1) → ∀ (f f' : H → V) (c c' : H' → V') Θ Θ',
    HoldsNearOnePair p H H' (fun σ σ' => ∀ v, ι (c σ' * ρ' σ' v * (c' σ')⁻¹) = f σ * ρ σ (ι v) * (f' σ)⁻¹) →
    Der p ρ μ n f f' Θ → Der p ρ' μ' n' c c' Θ' →
    ∀ u, infiniteMatrixMulVec p Θ (linZ p L u) = linZ p L (infiniteMatrixMulVec p Θ' u)
def BasicProperties₂ : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H →* MulAut V) (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsMagnusSeries₂ p b μ →
    (∀ n f f' Θ Θ', Der p ρ μ n f f' Θ → Der p ρ μ n f f' Θ' → Θ = Θ') ∧
    (∀ n f f' Θ, Der p ρ μ n f f' Θ → ∀ u, infiniteMatrixMulVec p Θ u emptyWord = 0) ∧
    (∀ n f f' Θ, Der p ρ μ n f f' Θ → ∀ v, Near p H (fun σ => f σ * ρ σ v * (f' σ)⁻¹ = v) →
      infiniteMatrixMulVec p Θ (mu0 p μ n v) = 0) ∧
    ∀ f f' Θ3 Θ2, Der p ρ μ 3 f f' Θ3 → Der p ρ μ 2 f f' Θ2 →
      ∀ u, infiniteMatrixMulVec p Θ2 (truncateLengthTwo u) = truncateLengthTwo (infiniteMatrixMulVec p Θ3 u)
def DerivativeLeibnizRule : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H →* MulAut V) (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsMagnusSeries₂ p b μ → ∀ n f f' f'' Θ1 Θ2 Θ3, Der p ρ μ n f f' Θ1 → Der p ρ μ n f' f'' Θ2 →
      Der p ρ μ n f f'' Θ3 → ∀ x y, infiniteMatrixMulVec p Θ3 (truncMul x y) =
        truncMul (infiniteMatrixMulVec p Θ1 x) y + truncMul x (infiniteMatrixMulVec p Θ2 y)
def LogarithmProperties : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ f z, TwistActsByCharacterPower p ρ f z → ∀ Θ, Der p ρ μ 3 f f Θ → ∃ ξ : W0 R 3 → ℂ_[p], ξ emptyWord = 0 ∧
      (∀ i, ξ ⟨[i], by simp⟩ = padicIntToComplexPadic p (μ z [i])) ∧ infiniteMatrixMulVec p Θ ξ = ξ
def FirstReductionStatement : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ e : Multiplicative ℤ_[p] →* V, Continuous e → Function.Injective e →
      Near p H (fun σ => ρ σ (e (Multiplicative.ofAdd 1)) =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) →
      ∀ f, Coc p ρ f → Near p H (fun σ => f σ ∈ e.range) → Tr p ρ μ ⊤ f 1
def DerivativeDiagonalisableLengthTwo : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → ∀ Θ, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ →
      isDiagonalisableZeroOne p (Matrix.of fun i j => Θ ⟨[i], by simp⟩ ⟨[j], by simp⟩) ∧ isDiagonalisableIntEigen p Θ
def HodgeTateOfEigenvectorSpan : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H V ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ → KK p Θ = ⊤ → isHodgeTateAugmentationModCube p H V ρ
def TruncatedDerivationWeightOne : Prop := ∀ (R m : ℕ) (Θ : W0 R 3 → W0 R 3 → ℂ_[p]) (ξ ℓ : Fin (m + 1) → W0 R 3 → ℂ_[p]),
    (∀ x y, infiniteMatrixMulVec p Θ (truncMul x y) = truncMul (infiniteMatrixMulVec p Θ x) y + truncMul x (infiniteMatrixMulVec p Θ y)) →
    (∀ i, Θ emptyWord ⟨[i], by simp⟩ = 0) →
    isDiagonalisableZeroOne p (Matrix.of fun i j => Θ ⟨[i], by simp⟩ ⟨[j], by simp⟩) →
    isDiagonalisableIntEigen p (fun w w' : W0 R 2 => Θ ⟨w.1, w.2.trans (by norm_num)⟩ ⟨w'.1, w'.2.trans (by norm_num)⟩) →
    (∀ c, ξ c emptyWord = 0 ∧ ℓ c emptyWord = 0 ∧
      infiniteMatrixMulVec p Θ (ξ c) + truncMul (ℓ c) (ξ c) - truncMul (ξ c) (ℓ c) = ξ c) → ℓ (Fin.last m) = 0 →
    LinearIndependent ℂ_[p] (fun (c : Fin m) (i : Fin R) => ξ c.castSucc ⟨[i], by simp⟩) →
    (∀ i, ∑ c, ξ c ⟨[i], by simp⟩ = 0) → ∀ c, ∃ u : W0 R 3 → ℂ_[p], u emptyWord = 1 ∧
      ∀ w : W0 R 3, w.1.length ≤ 2 → (infiniteMatrixMulVec p Θ u + truncMul (ℓ c) u) w = 0
def SectionAtConjugateCusp : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H →* MulAut F)
    (n : ℕ) (x : Fin n → F), IsOpen (H : Set (padicInertiaSubgroup p)) → ProP p F → isJointlyContinuousAction p H F ρ → Marked p ρ x →
    ∀ c (v : F), ∃ (f : H → F) (ρ' : H →* MulAut F), Continuous f ∧
      (∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) ∧ (∀ σ z, ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) ∧
      AtCusp p ρ' (v * x c * v⁻¹) ∧ Coc p ρ f ∧ TwistActsByCharacterPower p ρ f (v * x c * v⁻¹)
def HypothesesPassToTwist : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (f : H0 → F) (ρ' : H0 →* MulAut F), Continuous f → (∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) →
      (∀ σ z, ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) →
      MarkedGaloisHypotheses p H0 F ρ' α β x ∧ GaloisEigenclassElements p ρ' ⊆ GaloisEigenclassElements p ρ ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ')
def CentralityStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    ProP p F → MarkSys p α β x → (∀ z t : F, MaxCyc z → t * z = z * t → t ∈ Cyc z) ∧
      ∀ e : Multiplicative ℤ_[p] →* F, Continuous e → e (Multiplicative.ofAdd 1) ≠ 1 →
        Function.Injective e
def CuspSectionDerivativeProperty : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V), MarkedGroupHypotheses p H0 V ρ α β x e →
    ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → ∀ f, Coc p ρ f → ∀ c (v : V), TwistActsByCharacterPower p ρ f (v * x c * v⁻¹) →
      Tr p ρ μ ⊤ f 1
def MarkedVertexData {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (D : Subgroup F) {g n : ℕ} (α β : Fin g → D) (y : Fin n → D) : Prop :=
  IsClosed (D : Set F) ∧ (∀ e (t : F), t * y e = y e * t → t ∈ D) ∧
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
      TwistOn p ρ D H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 D ρ1 α β y ∧ GaloisEigenclassElements p ρ1 ⊆ Cusp y ∧ OnlyWeightsZeroOne p ρ1
def VertexGroupPresentation : Prop := OpenSubgroupTypeWithCusps p → LinkStatement p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (D : Subgroup F) (g n : ℕ) (α β : Fin g → D) (y : Fin n → D), isJointlyContinuousAction p H0 F ρ → MarkedVertexData p ρ D α β y →
    (∀ z, Bdry D y z → ∃ f, Coc p ρ f ∧ TwistActsByCharacterPower p ρ f z) ∧
    ∃ (HG : Subgroup (padicInertiaSubgroup p)) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (ρG : HG →* MulAut G) (g' m : ℕ) (α' β' : Fin g' → G) (x : Fin (m + 1) → G)
      (e : Multiplicative ℤ_[p] →* G) (ι : G →* F) (f0 : H0 → F),
      MarkedGroupHypotheses p HG G ρG α' β' x e ∧ Continuous ι ∧ ι.range = D ∧ Coc p ρ f0 ∧
      HoldsNearOnePair p H0 HG (fun σ σ' => ∀ γ, ι (ρG σ' γ) = f0 σ * ρ σ (ι γ) * (f0 σ)⁻¹) ∧
      ∀ f z, Coc p ρ f → Bdry D y z → TwistActsByCharacterPower p ρ f z → ∃ (c : HG → G) (k : Fin (m + 1)) (v : G),
        Coc p ρG c ∧ TwistActsByCharacterPower p ρG c (v * x k * v⁻¹) ∧ HoldsNearOnePair p H0 HG fun σ σ' => f σ = ι (c σ') * f0 σ
def VertexSectionsTrivial : Prop := OpenSubgroupTypeWithCusps p → LinkStatement p →
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup F)) (μ : F → List (Fin R) → ℤ_[p]), IsFreeProPContinuousAction p H0 F ρ b → IsMagnusSeries₂ p b μ →
    ∀ Θ0, Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0 →
    ∀ (D : Subgroup F) (g n : ℕ) (α β : Fin g → D) (y : Fin n → D), MarkedVertexData p ρ D α β y →
    ∀ (s : F) f z, Coc p ρ f → Bdry D y z → TwistActsByCharacterPower p ρ f z → Tr p ρ μ (KK p Θ0) f s →
      (∀ d ∈ D, seriesLinearPart (mu0 p μ 2 d) ∈ KK p Θ0) ∧
      ∀ f' z', Coc p ρ f' → Bdry D y z' → TwistActsByCharacterPower p ρ f' z' → Tr p ρ μ (KK p Θ0) f' s
def JumpsGenerateGroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (n k r : ℕ) (x : Fin n → F) (z : Fin k → F)
    (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F) gv nv α β y,
    ProP p F → GraphOf p x z D o t a a' gv nv α β y →
    ∀ (K : Subgroup F) (P : Fin r → F → Prop) (v0 : Fin r) (g0 : F), IsClosed (K : Set F) → P v0 g0 →
      (∀ s g, P (o s) (g * a s) ↔ P (t s) (g * a' s)) → (∀ v g, P v g → D v ≤ K) →
      (∀ v g g', P v g → P v g' → g⁻¹ * g' ∈ K) → K = ⊤
def HT_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → isHodgeTateAugmentationModCube p H0 F ρ
end
end AbsoluteGrothendieck.TruncatedMagnusSeries
