import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
def Bd (r c : ℝ) (g : PowerSeries CC) : Prop := ∀ n : ℕ, ‖PowerSeries.coeff n g‖ * r ^ n ≤ c
variable {p : ℕ} [Fact p.Prime]
def Lin (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : Prop :=
  ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)
def Sys (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) {n : ℕ} (ξ : Fin n → Fin h → ℤ_[p]) : Prop :=
  (∀ a, ∃ i, r * ‖β a - β (ξ i)‖ < expConvergenceRadius p) ∧ ∀ i j, i ≠ j → expConvergenceRadius p < r * ‖β (ξ i) - β (ξ j)‖
def Tate (f : padicComplexPowerSeries p h) : Prop := ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r
def IsNearModLattice (β : (Fin h → ℤ_[p]) → CC) (μ : ℝ) (y x : CC) : Prop := ∃ a, ‖x - y - β a‖ ≤ μ
def ev0 (w : Fin R → PowerSeries CC) : Fin R → CC := fun r => PowerSeries.constantCoeff (w r)
def Cong (k : ℕ) (a a' : Fin h → ℤ_[p]) : Prop := ∀ i, (p : ℤ_[p]) ^ k ∣ a i - a' i
def KernelEigensectionsVanishingAtZero (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (x : CC) : Submodule CC (Fin R → PowerSeries CC) :=
  Submodule.span CC {w | w ∈ KK β T δ x ∧ ∀ r, PowerSeries.constantCoeff (w r) = 0}
def KernelEigensectionsVanishingAtTorsion (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (k : ℕ) (x : CC) : Submodule CC (Fin R → PowerSeries CC) :=
  Submodule.span CC {w | w ∈ KK β T δ x ∧ ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, (∀ a, ψ a ^ p ^ k = 1) →
    ∀ r, val β ψ (w r) = 0}
def IsSublatticeBasisIso {h' R' : ℕ} (k : ℕ) (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → Fin h → ℤ_[p]) (β0 : (Fin h' → ℤ_[p]) → CC) (T0 : Matrix (Fin R') (Fin R') (PowerSeries CC))
    (δ0 : Fin R' → Fin h' → ℤ_[p]) : Prop :=
  ∃ (m n : ℕ) (q : Fin m → Fin h → ℤ_[p]) (ξ : Fin n → Fin h → ℤ_[p])
    (Ψ : Matrix (Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC))
    (Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC))
    (Θ' : Matrix (Fin n × Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)),
    (∀ j, ¬ Cong k (q j) 0) ∧ (∀ j j', Cong k (q j) (q j') → j = j') ∧
    (∀ a, ∃ i, Cong k a (ξ i)) ∧ (∀ i i', Cong k (ξ i) (ξ i') → i = i') ∧
    (∀ r t, Hol β (Ψ r t)) ∧ (∀ t u, Hol β0 (Θ t u) ∧ Hol β0 (Θ' u t)) ∧
    (∀ (r : Fin R) (u : Fin n × Fin R), (Ψ * Θ) r u = if r = u.2 then es (β (ξ u.1)) else 0) ∧ Θ * Θ' = 1 ∧
    (∀ l, dd β δ (fun r => Ψ r (Sum.inl l)) = es (β0 (δ0 l)) - 1) ∧
    (∀ j, dd β δ (fun r => Ψ r (Sum.inr j)) = es (β (q j)) - 1) ∧
    ∀ w : Fin R' → PowerSeries CC, ThetaConnection T (fun r => ∑ l, Ψ r (Sum.inl l) * w l) =
      fun r => ∑ l, Ψ r (Sum.inl l) * ThetaConnection T0 w l
end

variable (p : ℕ) [Fact p.Prime]

def Gen_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC), (∀ a, ‖io a‖ = ‖a‖) → Lin io β →
    (∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧ 0 < r ∧ (∃ a : CC, ‖a‖ = r) ∧ ∃ (n : ℕ) (ξ : Fin n → Fin h → ℤ_[p]), Sys β r ξ) ∧
    ∀ (r : ℝ) (n : ℕ) (ξ : Fin n → Fin h → ℤ_[p]), 0 < r → Sys β r ξ → ∀ f, IsHolomorphicOverRadius β r f →
      ∃ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) ∧ f = ∑ i, es (β (ξ i)) * g i

def Mult_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β0 : (Fin h → ℤ_[p]) → CC), (∀ a, ‖io a‖ = ‖a‖) → Lin io β0 →
    ∀ (r : ℝ) (n : ℕ) (ξ : Fin n → Fin h → ℤ_[p]), 0 < r → (∃ a : CC, ‖a‖ = r) → Sys β0 r ξ →
    ∀ f : padicComplexPowerSeries p h, Tate f → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ β1 : (Fin h → ℤ_[p]) → CC, Lin io β1 → (∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) →
      ∃ m0 m1 : Matrix (Fin n) (Fin n) (PowerSeries CC),
        (∀ a b, Conv r (m0 a b) ∧ Conv r (m1 a b) ∧ Bd r ε (m1 a b - m0 a b) ∧
          PowerSeries.constantCoeff (m1 a b) = PowerSeries.constantCoeff (m0 a b)) ∧
        ∀ b, onS io β0 f * es (β0 (ξ b)) = ∑ a, es (β0 (ξ a)) * m0 a b ∧
          onS io β1 f * es (β1 (ξ b)) = ∑ a, es (β1 (ξ a)) * m1 a b

open Classical in
def Core_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
    (ι : Type) [Fintype ι] (r μ δ : ℝ) (l0 l1 : ι → CC) (G H E : Matrix ι ι (PowerSeries CC)),
    0 < r → r⁻¹ ≤ μ → 0 ≤ δ → δ < μ → (∀ i j, Conv r (G i j) ∧ Conv r (H i j) ∧ Bd r δ (E i j)) → G * H = 1 →
    (∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) →
    ∃ Φ : Matrix ι ι CC, (∀ i j, ‖(Φ - 1) i j‖ ≤ δ / μ) ∧ ∀ i j,
      (Φ * G.map PowerSeries.constantCoeff) i j =
        if ‖l0 i - l1 j‖ ≤ μ then PowerSeries.constantCoeff (G i j) else 0

open Classical in
def Rank_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    (ι : Type) [Fintype ι] (R : ℕ) (Y : Matrix (Fin R) ι CC), ∃ κ : ℝ, 0 < κ ∧
    ∀ (Φ G H : Matrix ι ι CC), (∀ i j, ‖(Φ - 1) i j‖ ≤ κ) → G * H = 1 → ∀ S0 S1 : Finset ι,
      (∀ i j, (Φ * G) i j ≠ 0 → (i ∈ S0 ↔ j ∈ S1)) → S0.card = S1.card ∧
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i ∈ S0, v = fun r => Y r i}) ≤
        Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1, v = fun r => (Y * G) r j})

open Classical in
def Cmp_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β0 : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (x0 : Fin R → CC) (w0 : Fin R → Fin R → PowerSeries CC),
    (∀ a, ‖io a‖ = ‖a‖) → Lin io β0 → (∀ i j, Tate (T i j)) → Split p β0 (T.map (onS io β0)) x0 w0 →
    ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧
      ∀ β1 : (Fin h → ℤ_[p]) → CC, Lin io β1 → (∀ i, ‖β1 (Pi.single i 1) - β0 (Pi.single i 1)‖ ≤ η) →
      ∀ (x1 : Fin R → CC) (w1 : Fin R → Fin R → PowerSeries CC), Split p β1 (T.map (onS io β1)) x1 w1 →
      ∀ y : CC, (Finset.univ.filter fun i => IsNearModLattice β0 μ y (x1 i)).card =
          (Finset.univ.filter fun i => IsNearModLattice β0 μ y (x0 i)).card ∧
        Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice β0 μ y (x0 i) ∧ v = ev0 (w0 i)}) ≤
          Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i, IsNearModLattice β0 μ y (x1 i) ∧ v = ev0 (w1 i)})

def Tau_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC), (∀ a, ‖io a‖ = ‖a‖) → Lin io β →
    ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ → ∃ τ : PowerSeries CC → PowerSeries CC,
      (∀ f, Hol β f → Hol β (τ f) ∧ τ (PowerSeries.derivative (R := CC) f) = PowerSeries.derivative (R := CC) (τ f) ∧
        ∀ g, Hol β g → τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g) ∧
      τ PowerSeries.X = PowerSeries.X ∧ (∀ c, τ (PowerSeries.C c) = PowerSeries.C c) ∧
      ∀ (f : padicComplexPowerSeries p h) (ζ : Fin h → ℂ_[p]), Tate f → (∀ i, ψ (Pi.single i 1) = io (ζ i)) →
        Tate (shift p ζ f) ∧ τ (onS io β f) = onS io β (shift p ζ f)

def Dir_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h h' k : ℕ) (β : (Fin h → ℤ_[p]) → CC) (β0 : (Fin h' → ℤ_[p]) → CC)
    (c : ℝ), (∀ a, ‖io a‖ = ‖a‖) → Lin io β → Lin io β0 → 0 < c → (∀ a, c * ‖a‖ ≤ ‖β a‖) →
    (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = β a) →
    (∀ f, Hol β0 f → Hol β f ∧ ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, (∀ a, ψ a ^ p ^ k = 1) →
      val β ψ f = PowerSeries.constantCoeff f) ∧
    ∀ (ι : Type) [Fintype ι] (ξ : ι → Fin h → ℤ_[p]), (∀ i i', Cong k (ξ i) (ξ i') → i = i') →
      (∀ g : ι → PowerSeries CC, (∀ i, Hol β0 (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0) ∧
      ((∀ a, ∃ i, Cong k a (ξ i)) → ∀ f, Hol β f →
        ∃ g : ι → PowerSeries CC, (∀ i, Hol β0 (g i)) ∧ f = ∑ i, es (β (ξ i)) * g i)

def Iso_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h h' k R R' : ℕ) (β : (Fin h → ℤ_[p]) → CC) (β0 : (Fin h' → ℤ_[p]) → CC)
    (c : ℝ) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (T0 : Matrix (Fin R') (Fin R') (PowerSeries CC)) (δ0 : Fin R' → Fin h' → ℤ_[p]),
    (∀ a, ‖io a‖ = ‖a‖) → Lin io β → Lin io β0 → 0 < c → (∀ a, c * ‖a‖ ≤ ‖β a‖) →
    (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = β a) → (∀ i j, Hol β0 (T0 i j)) →
    IsSublatticeBasisIso k β T δ β0 T0 δ0 → ∀ x : CC, FiniteDimensional CC (KK β T δ x) →
      FiniteDimensional CC (KK β0 T0 δ0 x) ∧
      Module.finrank CC (KK β0 T0 δ0 x) = Module.finrank CC (KK β T δ x) ∧
      Module.finrank CC (KernelEigensectionsVanishingAtZero β0 T0 δ0 x) ≤ Module.finrank CC (KernelEigensectionsVanishingAtTorsion β T δ k x)

def Fox_Cut : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ β0 : M'.B → z.G.CC, β0 = (fun a => z.β (π a)) →
    Lin z.G.io β0 ∧ (∀ i j, Tate (M'.T i j)) ∧ (∀ y, (∃ a', y = β0 a') ↔ ∃ a, Cong k a 0 ∧ y = z.β a) ∧
    (∃ x w i0, Split p β0 (M'.T.map (onS z.G.io β0)) x w ∧ x i0 = 0 ∧
      dd β0 (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd β0 (fun r => M'.ab (M'.b r)) (w i) = 0) ∧
    IsSublatticeBasisIso k z.β z.T (fun r => M.ab (M.b r)) β0 (M'.T.map (onS z.G.io β0)) fun r => M'.ab (M'.b r)

def Eta_Cut : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M), ∃ c C : ℝ, 0 < c ∧
    ∀ (z' : Pt M') (s : Step z z') (μ : ℝ), 0 < μ → (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) →
    ∀ x' κ, z'.Cl x' → z.Cl κ → ‖x' - s.φ κ‖ ≤ μ →
      (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta κ i j)‖ ≤ c * μ) ∧
      (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ c * μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def GenerationReduction : Prop := FunAuxiliaryStatement p → IndependenceStatement p → Gen_Cut p
def MultiplicationMatrixReduction : Prop := FunAuxiliaryStatement p → Gen_Cut p → Mult_Cut p
def SplittingComparisonReduction : Prop := FunAuxiliaryStatement p → Gen_Cut p → Mult_Cut p → Core_Cut → Rank_Cut → Cmp_Cut p
def TorsionTranslationReduction : Prop := FunAuxiliaryStatement p → Tau_Cut p
def DirectSumReduction : Prop := FunAuxiliaryStatement p → Gen_Cut p → Dir_Cut p
def EigensectionIsoReduction : Prop := FunAuxiliaryStatement p → Dir_Cut p → Iso_Cut p
def FoxCalculusReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → SenCommutesTwistedEquivariantMap p → Fox_Cut p
def EtaBoundReduction : Prop := EtaExistsUnique p → EtaEmbeddingNaturality p → EtaBoundByIndex p → ClassesOfPoint p → Eta_Cut p
def BU : Prop := GenusZeroDataExist p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigma p → SplittingOnTorsionTranslates p → BaseChangeStatement p →
  FunAuxiliaryStatement p → Cmp_Cut p → Tau_Cut p → ClassesEqOnTorsionTranslates p
def NearPointStepReduction : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → SplittingProperty p → BaseChangeStatement p → ClassesOfPoint p → Cmp_Cut p → Iso_Cut p →
  Fox_Cut p → Eta_Cut p → StepProperties p

def U_Top : Prop := GenusZeroDataExist p → EmbeddingStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → FreeModuleSplittingOnSigma p → SplittingOnTorsionTranslates p → BaseChangeStatement p →
  FunAuxiliaryStatement p → IndependenceStatement p → ClassesEqOnTorsionTranslates p
def Step_Top : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → SplittingProperty p → BaseChangeStatement p → ClassesOfPoint p → EtaExistsUnique p →
  EtaEmbeddingNaturality p → EtaBoundByIndex p → SenCommutesTwistedEquivariantMap p → StepProperties p
def Iso_Top : Prop := GenusZeroDataExist p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → ClassesOfPoint p → SenCommutesTwistedEquivariantMap p → KernelClassesInvariant p
def StepEx_Top : Prop := GenusZeroDataExist p → EmbeddingStatement p → TransportsAndPairsExist p → StepsExist p

end
end AbsoluteGrothendieck.W72
