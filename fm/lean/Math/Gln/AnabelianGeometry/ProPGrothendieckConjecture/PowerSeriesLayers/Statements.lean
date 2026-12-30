import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.IR (SurfacePowerSeriesRing)
open scoped MvPowerSeries.WithPiTopology
section
variable {K : Type} [Field K] (R : ValuationSubring K) {r : ℕ} (Ω : Matrix (Fin r) (Fin r) K)
def IsIntegralMatrix₁₃ {m n : Type} (b : Matrix m n K) : Prop := ∀ i j, b i j ∈ R
def MatrixEntryCondition {m n : Type} (b : Matrix m n K) : Prop := ∀ i j, R.valuation (b i j) < 1
def MatrixOfVector₂ (c : Fin r → K) : Matrix (Fin r) (Fin r) K := vecMulVec c (Ω *ᵥ c)
def IsUnimodularAlternatingForm : Prop := 2 ≤ r ∧ IsIntegralMatrix₁₃ R Ω ∧ Ωᵀ = -Ω ∧ R.valuation Ω.det = 1 ∧ ∀ n : ℕ, n ≠ 0 → R.valuation (n : K) = 1
def IsReductionSymplecticStable (B : Submodule K (Matrix (Fin r) (Fin r) K)) : Prop := ∀ b ∈ B, IsIntegralMatrix₁₃ R b → ∀ c, (∀ i, c i ∈ R) → ∃ b' ∈ B, MatrixEntryCondition R (b' - (MatrixOfVector₂ Ω c * b - b * MatrixOfVector₂ Ω c))
def LinearSubgroupCondition (N : Subgroup (GL (Fin r) K)) : Prop := ∀ B : Submodule K (Matrix (Fin r) (Fin r) K), (∀ n ∈ N, ∀ b ∈ B, n.1 * b * (n⁻¹).1 ∈ B) → IsReductionSymplecticStable R Ω B
def SquareMatrixCondition (b : Matrix (Fin r) (Fin r) K) : Prop := ∃ s : K, b = s • 1
def MatrixSubmoduleCondition (B : Submodule K (Matrix (Fin r) (Fin r) K)) : Prop := ∀ b ∈ B, (∀ b' ∈ B, (b * b').trace = 0) → b = 0
abbrev sp (N : Subgroup (GL (Fin r) K)) : Submodule K (Matrix (Fin r) (Fin r) K) := .span K ((↑) '' (N : Set (GL (Fin r) K)))
end
def ForAllValuedMatrices (T : ∀ (K : Type) [Field K] (_ : ValuationSubring K) (r : ℕ), Matrix (Fin r) (Fin r) K → Prop) : Prop := ∀ (K : Type) [Field K] R r Ω, IsUnimodularAlternatingForm R Ω → T K R r Ω
def StableLieAlgebras : Prop := ∀ (k : Type) [Field k] [CharZero k] r (Ω : Matrix (Fin r) (Fin r) k), Ωᵀ = -Ω → Ω.det ≠ 0 → Algebra.adjoin k (Set.range (MatrixOfVector₂ Ω)) = ⊤ ∧
  ∀ L : Submodule k (Matrix (Fin r) (Fin r) k), (∀ a ∈ L, (∀ b ∈ L, a * b - b * a ∈ L) ∧ ∀ c, MatrixOfVector₂ Ω c * a - a * MatrixOfVector₂ Ω c ∈ L) → (∀ a ∈ L, SquareMatrixCondition a) ∨ ∀ c, MatrixOfVector₂ Ω c ∈ L
def AlgebraicLogarithmExists : Prop := ∀ (K : Type) [Field K] [CharZero K] r (n : GL (Fin r) K), (∀ m : ℕ, m ≠ 0 → ¬ SquareMatrixCondition (n ^ m).1) →
  ∃ (x : Matrix (Fin r) (Fin r) K) (c : ℕ →₀ K), ¬ SquareMatrixCondition x ∧ ∀ b, x * b - b * x = c.sum fun m t => t • ((n ^ m).1 * b * ((n ^ m)⁻¹).1)
def FirstLayerStatement : Prop := ForAllValuedMatrices fun K _ R r _ => ∀ (n : Matrix (Fin r) (Fin r) K) (m : ℕ), m ≠ 0 → MatrixEntryCondition R (n - 1) → SquareMatrixCondition (n ^ m) → SquareMatrixCondition n
def SecondLayerStatement : Prop := ForAllValuedMatrices fun _ _ R _ Ω => ∀ B, IsReductionSymplecticStable R Ω B → 1 ∈ B → (∃ b ∈ B, ¬ SquareMatrixCondition b) → (∀ a ∈ B, ∀ b ∈ B, a * b - b * a ∈ B) →
  (∀ c, (∀ i, c i ∈ R) → ∃ b ∈ B, MatrixEntryCondition R (b - MatrixOfVector₂ Ω c)) ∧ ((∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) → B = ⊤)
def LieAlgebraOfGroupStatement : Prop := ForAllValuedMatrices fun K _ R r Ω => ∀ N : Subgroup (GL (Fin r) K), (∀ n ∈ N, MatrixEntryCondition R (n.1 - 1)) → (∃ n ∈ N, ¬ SquareMatrixCondition n.1) → ∃ L : Submodule K (Matrix (Fin r) (Fin r) K), 1 ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) ∧
  (IsReductionSymplecticStable R Ω L → LinearSubgroupCondition R Ω N) ∧ ∀ (γ : K ≃+* K) (θ : RingAut (Matrix (Fin r) (Fin r) K)), (∀ s b, θ (s • b) = γ s • θ b) → (∀ n ∈ N, ∃ n' ∈ N, θ n.1 = n'.1) → ∀ a ∈ L, θ a ∈ L
def LayerDescentStatement : Prop := ForAllValuedMatrices fun K _ R r Ω => ∀ M N : Subgroup (GL (Fin r) K), LinearSubgroupCondition R Ω M → sp M = ⊤ ∧ ((∀ n ∈ N, MatrixEntryCondition R (n.1 - 1)) → (∃ n ∈ N, ¬ SquareMatrixCondition n.1) → (∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) → LinearSubgroupCondition R Ω N)
def BaseCaseMatrixStatement : Prop := ForAllValuedMatrices fun K _ R r Ω => ∀ (N : Subgroup (GL (Fin r) K)) (γ : K ≃+* K) (S : GL (Fin r) K), (∀ n ∈ N, MatrixEntryCondition R (n.1 - 1) ∧ ∃ n' ∈ N, S.1 * n.1.map γ * (S⁻¹).1 = n'.1) → (∃ n ∈ N, ¬ SquareMatrixCondition n.1) → MatrixSubmoduleCondition (sp N) →
  (∀ B, MatrixSubmoduleCondition B → (∀ b ∈ B, S.1 * b.map γ * (S⁻¹).1 ∈ B) → IsReductionSymplecticStable R Ω B) → LinearSubgroupCondition R Ω N
def TensorEigenvalues : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C] (ν : C →* ℝ) k (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (T : Fin k → Module.End C V) (q : Fin k → ℝ)
  (P : MultilinearMap C (fun _ : Fin k => V) C) (u : C), P ≠ 0 → (∀ i α, (T i).HasEigenvalue α → ν α = q i) → (∀ v : Fin k → V, P (fun i => T i (v i)) = u * P v) → ν u = ∏ i, q i
section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
def IsPointOfLevel₂ (n : ℕ) (ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) : Prop := Continuous ev ∧ ∀ i, (1 + ev (X i)) ^ p ^ n = 1
def IsTorusMapWithRootSize (γ : RingAut (MvPowerSeries I ℤ_[p])) (ν : ℂ_[p] →* ℝ) (q : ℝ) : Prop := Continuous γ ∧ (∀ n ev, IsPointOfLevel₂ n ev → ∀ f, ev ((γ ^ p ^ n) f) = ev f) ∧ ∃ A : Matrix I I ℤ_[p],
  (∀ i j, (1 + X i) * pderiv (R := ℤ_[p]) i (γ (X j)) = C (A i j) * (1 + γ (X j))) ∧ ∀ α, (A.map (zC p)).charpoly.IsRoot α → ν α = q
end
def ForAllPrimesAndIndexTypes (T : ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I], p ≠ 2 → T p I
def LF : Prop := ForAllPrimesAndIndexTypes fun p _ I _ _ => ∀ (γ : RingAut (MvPowerSeries I ℤ_[p])) ν q n ev f u, IsTorusMapWithRootSize γ ν q → IsPointOfLevel₂ n ev → f ≠ 0 → ev f = 0 → (γ ^ p ^ n) f = u * f → ∃ k ≠ 0, ν (ev u) = q ^ (k : ℕ)
def C2 : Prop := ForAllPrimesAndIndexTypes fun p _ I _ _ => ∀ f g : MvPowerSeries I ℤ_[p], IsRelPrime f g → ¬ (p : MvPowerSeries I ℤ_[p]) ∣ f → ∃ (φ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries (Fin 2) ℤ_[p]) (m : ℕ),
  ∀ n ev, IsPointOfLevel₂ n ev → IsPointOfLevel₂ n (ev.comp φ) ∧ (IsPointOfLevel₂ 0 (ev.comp φ) ∨ ev (φ f) = 0 ∧ ev (φ g) = 0 → IsPointOfLevel₂ m ev)
def ThirdLayerStatement : Prop := ForAllPrimesAndIndexTypes fun p _ I _ _ => ∀ (F : MvPowerSeries I ℤ_[p]) m n, (∀ ev, IsPointOfLevel₂ n ev → IsPointOfLevel₂ m ev ∨ ev F = 0) → (p : ℤ_[p]) ^ (Fintype.card I * n) ∣ p ^ (Fintype.card I * m) * constantCoeff F
def NP : Prop := ForAllPrimesAndIndexTypes fun p _ I _ _ => ∀ (γ : RingAut (MvPowerSeries I ℤ_[p])) ν q f g u, IsTorusMapWithRootSize γ ν q → 0 < q → q ≠ 1 → IsRelPrime f g → ¬ (p : MvPowerSeries I ℤ_[p]) ∣ f → γ f = u * f →
  (∀ n ev, IsPointOfLevel₂ n ev → ev f = 0 → IsPointOfLevel₂ 0 ev ∨ ev g = 0) → constantCoeff f ≠ 0
section
variable {A : Type} [CommRing A] {h k : ℕ} (ξ : Fin h ⊕ Fin h → A) (P : MultilinearMap A (fun _ : Fin k => Fin h ⊕ Fin h → A) A)
def VectorFamilyCondition (v : Fin k → Fin h ⊕ Fin h → A) : Prop := ∀ i, mu ξ (v i) = 0
def MiddleHomologyForm : Prop := ∀ v, VectorFamilyCondition ξ v → ∀ i, v i = ξ → P v = 0
def dv (c : Fin h ⊕ Fin h → A) (v : Fin k → Fin h ⊕ Fin h → A) : A := ∑ i, P (Function.update v i (mu (v i) c • c))
end
def H0 : Prop := ∀ (C : Type) [Field C] [CharZero C] h k d (P : (Fin h ⊕ Fin h → C) → MultilinearMap C (fun _ : Fin k => Fin h ⊕ Fin h → C) C), (∀ ξ, ξ ≠ 0 → MiddleHomologyForm ξ (P ξ)) →
  (∀ u v : Fin k → Fin h ⊕ Fin h → C, ∃ G : MvPolynomial (Fin h ⊕ Fin h) C, G.IsHomogeneous d ∧ ∀ ξ, ξ ≠ 0 → P ξ (fun i => mu ξ (u i) • v i - mu ξ (v i) • u i) = G.eval ξ) →
  ∀ ξ v, ξ ≠ 0 → VectorFamilyCondition ξ v → (d < k → P ξ v = 0) ∧ (d = k → ∀ c, mu ξ c = 0 → dv (P ξ) c v = 0)
section
variable (p : ℕ) [Fact p.Prime] (h : ℕ)
abbrev LayerCoefficientField : Type := FractionRing (SurfacePowerSeriesRing p h)
abbrev ge : SurfacePowerSeriesRing p h →+* LayerCoefficientField p h := algebraMap _ _
structure OrderValuationLatticeBasis where
  R : ValuationSubring (LayerCoefficientField p h)
  s : Matrix (Fin h ⊕ Fin h) (Fin (2 * h - 2)) (LayerCoefficientField p h)
  π : Matrix (Fin (2 * h - 2)) (Fin h ⊕ Fin h) (LayerCoefficientField p h)
  Ω : Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) (LayerCoefficientField p h)
  val : ∀ a b, b ≠ 0 → (ge p h a / ge p h b ∈ R ↔ b.order ≤ a.order)
  int : IsIntegralMatrix₁₃ R s ∧ IsIntegralMatrix₁₃ R π ∧ IsUnimodularAlternatingForm R Ω
  bas : π * s = 1 ∧ π *ᵥ (ge p h ∘ X) = 0 ∧ ∀ w, mu (ge p h ∘ X) w = 0 ↔ ∃ t : LayerCoefficientField p h, w = s *ᵥ (π *ᵥ w) + t • (ge p h ∘ X)
  frm : ∀ v w, v ⬝ᵥ Ω *ᵥ w = mu (s *ᵥ v) (s *ᵥ w)
variable {p h} {k : ℕ} (P : MultilinearMap (LayerCoefficientField p h) (fun _ : Fin k => Fin h ⊕ Fin h → LayerCoefficientField p h) (LayerCoefficientField p h)) (γ : RingAut (SurfacePowerSeriesRing p h)) (J J' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (SurfacePowerSeriesRing p h)) (ν : ℂ_[p] →* ℝ)
def FirstLayerCondition : Prop := ∃ f : SurfacePowerSeriesRing p h, constantCoeff f ≠ 0 ∧ ∀ v, VectorFamilyCondition X v → ge p h f * P (fun i => ge p h ∘ v i) ∈ (ge p h).range
def tw (w : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h) : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h := J *ᵥ (γ ∘ w)
def IsSurjectiveSemilinearOnMiddleHomology : Prop := (∃ t : SurfacePowerSeriesRing p h, tw γ J X = t • X) ∧ ∀ w, mu X w = 0 → mu X (tw γ J w) = 0 ∧ ∃ (w' : _) (t : SurfacePowerSeriesRing p h), mu X w' = 0 ∧ w = tw γ J w' + t • X
def HasOneWeightAtEachPoint : Prop := ∀ n ev, IsPointOfLevel₂ n ev → ¬ IsPointOfLevel₂ 0 ev → ∃ q, ∀ (M : Matrix _ _ (SurfacePowerSeriesRing p h)) v (α t : ℂ_[p]), (∀ w, (tw γ J)^[p ^ n] w = tw (γ ^ p ^ n) M w) → mu (ev ∘ X) v = 0 → M.map ev *ᵥ v = α • v + t • (ev ∘ X) →
  ν α = q ∨ ∃ t : ℂ_[p], v = t • (ev ∘ X)
def SecondLayerCondition : Prop := ∃ ν q, 0 < q ∧ q ≠ 1 ∧ IsTorusMapWithRootSize γ ν q ∧ IsSurjectiveSemilinearOnMiddleHomology γ J ∧ IsSurjectiveSemilinearOnMiddleHomology γ J' ∧ HasOneWeightAtEachPoint γ J ν ∧ ∀ a b, mu X a = 0 → mu X b = 0 → mu (tw γ J a) (tw γ J' b) = γ (mu a b)
end
def ForAllPrimesAndNaturals (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] h, p ≠ 2 → 2 ≤ h → T p h
def FourthLayerStatement : Prop := ForAllPrimesAndNaturals fun p _ h => Nonempty (OrderValuationLatticeBasis p h)
def H1 : Prop := ForAllPrimesAndNaturals fun p _ h => ∀ (Φ : OrderValuationLatticeBasis p h) k (P : MultilinearMap (LayerCoefficientField p h) (fun _ : Fin k => Fin h ⊕ Fin h → LayerCoefficientField p h) (LayerCoefficientField p h)), MiddleHomologyForm (ge p h ∘ X) P → FirstLayerCondition P → ∀ v, VectorFamilyCondition (ge p h ∘ X) v → IsIntegralMatrix₁₃ Φ.R (of v) →
  P v ∈ Φ.R ∧ ∀ c, mu (ge p h ∘ X) c = 0 → (∀ i, c i ∈ Φ.R) → Φ.R.valuation (dv P c v) < 1
def FixedTensorsRegular : Prop := ForAllPrimesAndNaturals fun p _ h => ∀ (γ : RingAut (SurfacePowerSeriesRing p h)) (γ' : RingAut (LayerCoefficientField p h)) J J' (P : MultilinearMap (LayerCoefficientField p h) (fun _ : Fin 4 => Fin h ⊕ Fin h → LayerCoefficientField p h) (LayerCoefficientField p h)), SecondLayerCondition γ J J' → (∀ a, γ' (ge p h a) = ge p h (γ a)) →
  MiddleHomologyForm (ge p h ∘ X) P → (∀ v, VectorFamilyCondition X v → P (fun i => ge p h ∘ tw γ (![J, J', J, J'] i) (v i)) = γ' (P fun i => ge p h ∘ v i)) → FirstLayerCondition P
def ProjectorStatement : Prop := ForAllPrimesAndNaturals fun p _ h => ∀ (Φ : OrderValuationLatticeBasis p h) (γ : RingAut (SurfacePowerSeriesRing p h)) (γ' : RingAut (LayerCoefficientField p h)) J J' (S : GL _ (LayerCoefficientField p h)), SecondLayerCondition γ J J' → (∀ a, γ' (ge p h a) = ge p h (γ a)) → S.1 = Φ.π * J.map (ge p h) * Φ.s.map γ' →
  ∀ B, MatrixSubmoduleCondition B → (∀ b ∈ B, S.1 * b.map γ' * (S⁻¹).1 ∈ B) → IsReductionSymplecticStable Φ.R Φ.Ω B
def OfA : Prop := (StableLieAlgebras → SecondLayerStatement) ∧ (AlgebraicLogarithmExists → FirstLayerStatement → SecondLayerStatement → LieAlgebraOfGroupStatement) ∧ (SecondLayerStatement → LieAlgebraOfGroupStatement → LayerDescentStatement ∧ BaseCaseMatrixStatement) ∧ (TensorEigenvalues → LF) ∧ (LF → C2 → ThirdLayerStatement → NP) ∧ (H0 → H1) ∧ (TensorEigenvalues → LF → NP → FixedTensorsRegular) ∧ (H1 → FixedTensorsRegular → ProjectorStatement)
end ProPGrothendieck.PowerSeriesLayers
