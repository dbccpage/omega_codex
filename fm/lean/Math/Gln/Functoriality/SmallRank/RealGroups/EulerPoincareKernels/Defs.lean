import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.ForMathlib.Compatibility.ShortNames
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
section hasIntegral_antiholomorphic_mul_gaussian_via_fock
variable {ι : Type} [Fintype ι] [LinearOrder ι] (R : Type) [CommRing R]
def eps (i : ι) : Matrix (Finset ι) (Finset ι) R := of fun S T =>
  if i ∉ T ∧ S = insert i T then (-1) ^ (T.filter (· < i)).card else 0
def exteriorParityMatrix : Matrix (Finset ι) (Finset ι) R := diagonal fun S => (-1) ^ S.card
variable {R}
def Lam (a : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R := of fun S T =>
  if h : T.card = S.card then (a.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin h)).det else 0
def dLam (a : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R := ∑ i, ∑ j, a i j • (eps R i * (eps R j)ᵀ)
end hasIntegral_antiholomorphic_mul_gaussian_via_fock

structure Sym (G A ι κ : Type) [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] extends LG G A where
  K : Subgroup G
  cpt : IsCompact (K : Set G)
  Y : ι → g
  X : κ → g
  span : ∀ Z ∈ g, ∃ (y : ι → ℝ) (x : κ → ℝ), Z = ∑ i, y i • (Y i).1 + ∑ a, x a • (X a).1
  adp : G → Matrix ι ι ℝ
  adk : G → Matrix κ κ ℝ
  adjointNoncompactEq : ∀ k ∈ K, ∀ j, r k * (Y j).1 = (∑ i, adp k i j • (Y i).1) * r k
  adjointCompactEq : ∀ k ∈ K, ∀ b, r k * (X b).1 = (∑ a, adk k a b • (X a).1) * r k
  adjointP_orthogonal : ∀ k ∈ K, (adp k)ᵀ * adp k = 1
  adjointK_orthogonal : ∀ k ∈ K, (adk k)ᵀ * adk k = 1
  exK : ∀ a t, ex (X a) t ∈ K
  c : κ → Matrix ι ι ℝ
  c_anti : ∀ a, (c a)ᵀ = -c a
  brXY : ∀ a j, (X a).1 * (Y j).1 - (Y j).1 * (X a).1 = ∑ i, c a i j • (Y i).1
  brYY : ∀ i j, (Y i).1 * (Y j).1 - (Y j).1 * (Y i).1 = ∑ a, c a i j • (X a).1
  genK : ∀ k ∈ K, k ∈ Subgroup.closure {x | ∃ (Z : g) (t : ℝ) (y : κ → ℝ), Z.1 = ∑ a, y a • (X a).1 ∧ x = ex Z t}
  genG : ∀ x, x ∈ Subgroup.closure {g | ∃ Z t, g = ex Z t}
  loc : ∀ V ∈ 𝓝 (0 : g), {x | ∃ Z ∈ V, x = ex Z 1} ∈ 𝓝 (1 : G)
  U : Set (ι → ℝ)
  U_open : IsOpen U
  U_zero : 0 ∈ U
  act : A → (ι → ℝ) → ι → ℝ
  actionSmooth : ∀ x, ∀ y ∈ U, ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun p : A × (ι → ℝ) => act p.1 p.2) (r x, y)
  act_mem : ∀ x, ∀ y ∈ U, act (r x) y ∈ U
  act_one : ∀ y ∈ U, act (r 1) y = y
  act_mul : ∀ x x', ∀ y ∈ U, act (r (x * x')) y = act (r x) (act (r x') y)
  act_K : ∀ k ∈ K, ∀ y ∈ U, act (r k) y = adp k *ᵥ y
  act_Y : ∀ i, HasDerivAt (fun t => act (r (ex (Y i) t)) 0) (Pi.single i 1) 0
  stab : ∀ x, act (r x) 0 = 0 → x ∈ K
  trans : ∀ y ∈ U, ∃ x, act (r x) 0 = y
  proper : ∀ Q ⊆ U, IsCompact Q → IsCompact {x | act (r x) 0 ∈ Q}
  θ : G ≃* G
  θ_cont : Continuous θ
  θθ : ∀ x, θ (θ x) = x
  θK : ∀ k ∈ K, θ k = k
  s : ℝ
  hs : s = 1 ∨ s = -1
  θY : ∀ i t, θ (ex (Y i) t) = ex (Y i) (s * t)
  ϑ : (ι → ℝ) → ι → ℝ
  contDiffOn_theta : ContDiffOn ℝ (⊤ : ℕ∞) ϑ U
  ϑ_act : ∀ x, ϑ (act (r x) 0) = act (r (θ x)) 0

variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (μ : Measure G)
structure EulerPoincareKernel (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) : Prop where
  cont : ∀ P Q, Continuous fun x => Φ x P Q
  cs : ∀ P Q, HasCompactSupport fun x => Φ x P Q
  sm : ∀ P Q x, ∃ F : A → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, Φ y P Q = F (S.r y)
  deg : ∀ x P Q, P.card ≠ Q.card → Φ x P Q = 0
  eqL : ∀ k ∈ S.K, ∀ x, Φ (k * x) = Lam (S.adp k) * Φ x
  eqR : ∀ k ∈ S.K, ∀ x, Φ (x * k) = Φ x * Lam (S.adp k)
  chain : ∀ x, ∑ i, eps ℝ i * (of fun P Q => deriv (fun t => Φ (S.ex (S.Y i) t * x) P Q) 0) =
    ∑ i, (of fun P Q => deriv (fun t => Φ (x * S.ex (S.Y i) t) P Q) 0) * eps ℝ i
  one : ∫ x, Φ x ∅ ∅ ∂μ = 1
def Sym.sc (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) : ℝ :=
  (exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ)) * Φ x).trace
structure Sym.Ell (k : G) : Prop where
  mem : k ∈ S.K
  nd : (1 - S.s • S.adp k).det ≠ 0
  uniq : ∀ x, (S.θ x)⁻¹ * k * x ∈ S.K → x ∈ S.K
  prop : ∀ Q, IsCompact Q → IsCompact {x | (S.θ x)⁻¹ * k * x ∈ Q}
def EulerPoincareExistsAt : Prop := (∀ V, IsOpen V → (S.K : Set G) ⊆ V → ∃ Φ, EulerPoincareKernel S μ Φ ∧ ∀ x ∉ V, Φ x = 0) ∧
  ∀ Φ Φ', EulerPoincareKernel S μ Φ → EulerPoincareKernel S μ Φ' → EulerPoincareKernel S μ fun x => of fun P Q => ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ
def EulerPoincareLefschetzAt : Prop := ∀ k, S.Ell k → ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧
  ∀ Φ, EulerPoincareKernel S μ Φ → (∀ x ∉ V, Φ x = 0) → ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂μ = 1
def EPidAt : Prop := ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S μ Φ → (∀ x ∉ V, Φ x = 0) →
  ∀ b : G → Matrix (Finset ι) (Finset ι) ℂ,
  (∀ P Q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, b y P Q = F (S.r y)) →
  (∀ k ∈ S.K, ∀ x, b (k * x) = b x * (Lam (S.adp k⁻¹)).map Complex.ofReal ∧ b (x * k) = (Lam (S.adp k⁻¹)).map Complex.ofReal * b x) →
  (∀ x, ∑ i, eps ℂ i * (of fun P Q => deriv (fun t => b (x * S.ex (S.Y i) t) P Q) 0) = 0) →
  (∀ x, ∑ i, (of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0) →
  ∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂μ = (b 1).trace
def ForallSymmetricSpaceData (P : ∀ (G A ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ], Sym G A ι κ → Measure G → Prop) : Prop :=
  ∀ (G A ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (μ : Measure G),
  μ.IsHaarMeasure → μ.IsMulRightInvariant → P G A ι κ S μ
def EulerPoincareExists : Prop := ForallSymmetricSpaceData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ => EulerPoincareExistsAt S μ
def EulerPoincareLefschetz : Prop := ForallSymmetricSpaceData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ => EulerPoincareLefschetzAt S μ
def EulerPoincareHomotopicToIdentity : Prop := ForallSymmetricSpaceData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ => EPidAt S μ
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
def FTr {E : Type} [AddCommGroup E] [Module ℂ E] (Q : E →ₗ[ℂ] E) (c : ℂ) : Prop :=
  ∃ (F : Submodule ℂ E) (h : ∀ x, Q x ∈ F), FiniteDimensional ℂ F ∧
    LinearMap.trace ℂ F (Q.restrict fun x _ => h x) = c
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (μ : Measure G)
def Sym.SmV (π : UnitaryContinuousRep G) (v : π.E) : Prop :=
  ∀ x, ∃ F : A → π.E, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, π.ρ y v = F (S.r y)
def Sym.DL (π : UnitaryContinuousRep G) (Z : S.g) (v : π.E) : π.E := deriv (fun t => π.ρ (S.ex Z t) v) 0
def Sym.CasimirActsByScalar (π : UnitaryContinuousRep G) (c : ℝ) : Prop := ∀ v, S.SmV π v →
  ∑ i, S.DL π (S.Y i) (S.DL π (S.Y i) v) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v) = (c : ℂ) • v
structure Sym.CoefficientSystem (δ : Type) [Fintype δ] [DecidableEq δ] where
  W : G →* Matrix δ δ ℂ
  sm : ∀ a b x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, W y a b = F (S.r y)
  dW : S.g → Matrix δ δ ℂ
  hasDerivAtCoefficient : ∀ Z a b, HasDerivAt (fun t => W (S.ex Z t) a b) (dW Z a b) 0
  herm : ∀ i, (dW (S.Y i))ᴴ = dW (S.Y i)
  unit : ∀ k ∈ S.K, (W k)ᴴ * W k = 1
  cas : ℝ
  casimirEq : ∑ i, dW (S.Y i) * dW (S.Y i) - ∑ a, dW (S.X a) * dW (S.X a) = (cas : ℂ) • 1
  I : Matrix δ δ ℂ
  I_eq : ∀ x, I * W x = W (S.θ x) * I
variable {δ : Type} [Fintype δ] [DecidableEq δ]
def matrixTensorOperator {J E : Type} [Fintype J] [AddCommGroup E] [Module ℂ E] (B : Matrix J J ℂ) (M : E →ₗ[ℂ] E) :
    (J → E) →ₗ[ℂ] (J → E) where
  toFun c p := ∑ q, B p q • M (c q)
  map_add' c c' := by ext p; simp [Finset.sum_add_distrib]
  map_smul' z c := by ext p; simp [Finset.smul_sum, smul_comm z]
variable {S}
def Sym.CoefficientSystem.RelativeLieCochains (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G) : Submodule ℂ (Finset ι × δ → π.E) :=
  ⨅ k ∈ S.K, LinearMap.ker (matrixTensorOperator ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) (π.ρ k).toLinearEquiv.toLinearMap - 1)
def Sym.CoefficientSystem.d (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G) (c : Finset ι × δ → π.E) : Finset ι × δ → π.E :=
  ∑ i, (matrixTensorOperator (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun p => S.DL π (S.Y i) (c p)) +
    matrixTensorOperator (eps ℂ i ⊗ₖ w.dW (S.Y i)) 1 c)
def Sym.CoefficientSystem.φ (w : S.CoefficientSystem δ) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) : ℂ :=
  S.sc Φ x * (w.I * w.W x).trace
def Sym.CoefficientSystem.sθ (w : S.CoefficientSystem δ) {E : Type} [AddCommGroup E] [Module ℂ E] (M : E →ₗ[ℂ] E) :=
  matrixTensorOperator ((exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ))).map Complex.ofReal ⊗ₖ w.I) M
variable (S)
def EulerPoincareCasimirEigenvalueAt : Prop := ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S μ Φ → (∀ x ∉ V, Φ x = 0) →
  ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c →
  FiniteDimensional ℂ (w.RelativeLieCochains π) → (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧
  (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
  ∀ (h : Integrable (w.φ Φ) μ) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
    ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π,
      FTr (M ∘L π.op μ h).toLinearMap
        (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0)
def EulerPoincareDecompositionAt : Prop := (∀ π : UnitaryContinuousRep G, (∀ (a : G → ℂ) (h : Integrable a μ), Continuous a → HasCompactSupport a →
    IsCompactOperator (π.op μ h)) →
  ∃ (Z : ℕ → Submodule ℂ π.E) (hZ : ∀ m, π.IsClosedInvariant (Z m)) (c : ℕ → ℝ), c.Injective ∧
    (∀ m m', m ≠ m' → Z m ⟂ Z m') ∧ (⨆ m, Z m).topologicalClosure = ⊤ ∧ (∀ m, S.CasimirActsByScalar (π.sub (hZ m)) (c m)) ∧
    (∀ m (δ : Type) [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ), FiniteDimensional ℂ (w.RelativeLieCochains (π.sub (hZ m)))) ∧
    (∀ m (M : π.E →L[ℂ] π.E), ((∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) ∨ ∀ x v, M (π.ρ x v) = π.ρ x (M v)) →
      ∀ v ∈ Z m, M v ∈ Z m) ∧ ∀ W, π.IrrSub W → ∃ m, W ≤ Z m) ∧
  ∀ Φ Φ', EulerPoincareKernel S μ Φ → EulerPoincareKernel S μ Φ' → ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ),
    ∃ (r : ℕ) (a b : Fin r → G → ℂ), (∀ j, Continuous (a j) ∧ HasCompactSupport (a j) ∧ Continuous (b j) ∧
      HasCompactSupport (b j)) ∧ ∀ x, w.φ (fun x => of fun P Q => ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ) x =
        ∑ j, ∫ y, b j y * a j (x * y) ∂μ
def EulerPoincareDecomposition : Prop := ForallSymmetricSpaceData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ => EulerPoincareDecompositionAt S μ
def EulerPoincareCasimirEigenvalue : Prop := EulerPoincareHomotopicToIdentity → ForallSymmetricSpaceData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ => EulerPoincareCasimirEigenvalueAt S μ
end UnitaryBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]

theorem eps_apply (i : ι) (S T : Finset ι) : eps R i S T =
    if i ∉ T ∧ S = insert i T then (-1) ^ (T.filter (· < i)).card else 0 := rfl

theorem neg_one_pow_card_filter_lt_insert {i j : ι} {T : Finset ι} (hj : j ∉ T) : ((-1 : R) ^ ((insert j T).filter (· < i)).card) =
    (if j < i then -1 else 1) * (-1) ^ (T.filter (· < i)).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_comm]
  · rw [one_mul]

theorem filter_lt_erase_self {i : ι} {S : Finset ι} : (S.erase i).filter (· < i) = S.filter (· < i) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨ne_of_lt h', h⟩, h'⟩

theorem eps_mul_apply (i : ι) (M : Matrix (Finset ι) (Finset ι) R) (S T : Finset ι) :
    (eps R i * M) S T = if i ∈ S then (-1) ^ (S.filter (· < i)).card * M (S.erase i) T else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (S.erase i)]
    · rw [eps_apply, if_pos ⟨Finset.notMem_erase i S, (Finset.insert_erase h).symm⟩, filter_lt_erase_self]
    · intro U _ hU; rw [eps_apply, if_neg, zero_mul]; rintro ⟨h1, rfl⟩; exact hU (Finset.erase_insert h1).symm
    · simp
  · apply Finset.sum_eq_zero; intro U _; rw [eps_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩; exact h (Finset.mem_insert_self _ _)

theorem mul_eps_apply (M : Matrix (Finset ι) (Finset ι) R) (i : ι) (S T : Finset ι) :
    (M * eps R i) S T = if i ∉ T then M S (insert i T) * (-1) ^ (T.filter (· < i)).card else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ T
  · rw [if_neg (not_not.2 h)]
    apply Finset.sum_eq_zero; intro U _; rw [eps_apply, if_neg, mul_zero]; rintro ⟨h1, _⟩; exact h1 h
  · rw [if_pos h, Finset.sum_eq_single (insert i T)]
    · rw [eps_apply, if_pos ⟨h, rfl⟩]
    · intro U _ hU; rw [eps_apply, if_neg, mul_zero]; rintro ⟨_, rfl⟩; exact hU rfl
    · simp

theorem eps_transpose_mul_apply (i : ι) (M : Matrix (Finset ι) (Finset ι) R) (S T : Finset ι) :
    ((eps R i)ᵀ * M) S T = if i ∉ S then (-1) ^ (S.filter (· < i)).card * M (insert i S) T else 0 := by
  rw [← transpose_apply ((eps R i)ᵀ * M), transpose_mul, transpose_transpose, mul_eps_apply]
  simp only [transpose_apply, mul_comm]

theorem mul_eps_transpose_apply (M : Matrix (Finset ι) (Finset ι) R) (i : ι) (S T : Finset ι) :
    (M * (eps R i)ᵀ) S T = if i ∈ T then M S (T.erase i) * (-1) ^ (T.filter (· < i)).card else 0 := by
  rw [← transpose_apply (M * (eps R i)ᵀ), transpose_mul, transpose_transpose, eps_mul_apply]
  simp only [transpose_apply, mul_comm]

theorem eps_deg (i : ι) (P Q : Finset ι) (h : eps R i P Q ≠ 0) : P.card = Q.card + 1 := by
  rw [eps_apply] at h
  split_ifs at h with h1
  · rw [h1.2, Finset.card_insert_of_notMem h1.1]
  · exact absurd rfl h

theorem eps_map {R' : Type} [CommRing R'] (f : R →+* R') (i : ι) : (eps R i).map f = eps R' i := by
  ext S T; simp only [map_apply, eps_apply]; split_ifs <;> simp

theorem sgn_eps (i : ι) : exteriorParityMatrix R * eps R i = -(eps R i * exteriorParityMatrix R) := by
  ext S T
  rw [neg_apply]; simp only [exteriorParityMatrix, diagonal_mul, mul_diagonal]
  by_cases h : eps R i S T = 0
  · simp [h]
  · rw [eps_deg i S T h]; ring

theorem sgn_sq : (exteriorParityMatrix R : Matrix (Finset ι) _ R) * exteriorParityMatrix R = 1 := by
  rw [exteriorParityMatrix, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext S
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]

theorem eps_eps' (i j : ι) : eps R i * eps R j + eps R j * eps R i = 0 := by
  ext S T
  rw [Matrix.add_apply, mul_eps_apply, mul_eps_apply, eps_apply, eps_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T
  · simp [hi, Finset.mem_insert_of_mem hi]
  by_cases hj : j ∈ T
  · simp [hj, Finset.mem_insert_of_mem hj]
  have e : insert j (insert i T) = insert i (insert j T) := Finset.insert_comm _ _ _
  simp only [hi, hj, not_false_eq_true, if_true, Finset.mem_insert, hij, Ne.symm hij, or_self, e, true_and]
  split_ifs with hS
  · rw [neg_one_pow_card_filter_lt_insert hj, neg_one_pow_card_filter_lt_insert hi]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.2 h.le]; ring
    · simp [h, not_lt.2 h.le]; ring
  · simp

theorem eps_sq' (i : ι) : eps R i * eps R i = 0 := by
  ext S T; rw [mul_eps_apply, eps_apply]; simp

theorem eps_iota' (i j : ι) : eps R i * (eps R j)ᵀ + (eps R j)ᵀ * eps R i = if i = j then 1 else 0 := by
  ext S T
  rw [Matrix.add_apply, eps_mul_apply, eps_transpose_mul_apply, transpose_apply, eps_apply, eps_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi : i ∈ S
    · simp [hi, Finset.insert_erase hi, filter_lt_erase_self]
      by_cases h : T = S
      · subst h; simp [← mul_pow]
      · simp [h, Ne.symm h]
    · simp [hi]
      by_cases h : T = S
      · subst h; simp [hi, ← mul_pow]
      · rw [if_neg, one_apply_ne (Ne.symm h)]; rintro ⟨h1, h2⟩; apply h
        have := congrArg (·.erase i) h2
        simp only [Finset.erase_insert hi, Finset.erase_insert h1] at this; exact this.symm
  · rw [if_neg hij, Matrix.zero_apply]
    by_cases hj : j ∈ S
    · simp [hj, Finset.mem_erase, Ne.symm hij]
    by_cases hi : i ∈ S
    · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have key : (i ∉ T ∧ insert j S = insert i T) ↔ T = insert j (S.erase i) := by
        constructor
        · rintro ⟨h1, h2⟩
          have := congrArg (·.erase i) h2
          simp only [Finset.erase_insert h1, Finset.erase_insert_of_ne (Ne.symm hij)] at this
          exact this.symm
        · rintro rfl
          refine ⟨by simp [hij], ?_⟩
          rw [Finset.insert_comm, Finset.insert_erase hi]
      have e1 : ((-1 : R) ^ (S.filter (· < j)).card) =
          (if i < j then -1 else 1) * (-1) ^ ((S.erase i).filter (· < j)).card := by
        conv_lhs => rw [← Finset.insert_erase hi]
        exact neg_one_pow_card_filter_lt_insert (Finset.notMem_erase i S)
      simp only [hi, hj, hj', key, if_true, not_false_eq_true, true_and]
      split_ifs with hT
      · subst hT
        rw [neg_one_pow_card_filter_lt_insert hj', filter_lt_erase_self, e1]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [h, not_lt.2 h.le]; ring
        · simp [h, not_lt.2 h.le]; ring
      · simp
    · have : ¬ (i ∉ T ∧ insert j S = insert i T) := by
        rintro ⟨_, h2⟩
        have := h2 ▸ Finset.mem_insert_self i T
        rcases Finset.mem_insert.1 this with h | h
        · exact hij h
        · exact hi h
      simp [hi, hj, this]

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix Equiv
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]

theorem Lam_apply (a : Matrix ι ι R) (S T : Finset ι) : Lam a S T = if h : T.card = S.card then
    (a.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin h)).det else 0 := rfl

theorem Lam_eq (a : Matrix ι ι R) (S T : Finset ι) {k : ℕ} (hS : S.card = k) (hT : T.card = k) :
    Lam a S T = (a.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT)).det := by
  subst hS; rw [Lam_apply, dif_pos hT]

theorem Lam_deg' (a : Matrix ι ι R) (P Q : Finset ι) (h : P.card ≠ Q.card) : Lam a P Q = 0 := by
  rw [Lam_apply, dif_neg (Ne.symm h)]

theorem Lam_empty' (a : Matrix ι ι R) : Lam a ∅ ∅ = 1 := by
  rw [Lam_eq a ∅ ∅ Finset.card_empty Finset.card_empty]; exact det_isEmpty

theorem Lam_transpose' (a : Matrix ι ι R) : Lam aᵀ = (Lam a)ᵀ := by
  ext S T; rw [transpose_apply]
  by_cases h : T.card = S.card
  · rw [Lam_eq aᵀ S T rfl h, Lam_eq a T S h rfl, ← det_transpose]; rfl
  · rw [Lam_deg' _ _ _ (Ne.symm h), Lam_deg' _ _ _ h]

theorem Lam_map' {R' : Type} [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) : (Lam a).map f = Lam (a.map f) := by
  ext S T; rw [map_apply]
  by_cases h : T.card = S.card
  · rw [Lam_eq a S T rfl h, Lam_eq _ S T rfl h, RingHom.map_det]; rfl
  · rw [Lam_deg' _ _ _ (Ne.symm h), Lam_deg' _ _ _ (Ne.symm h), map_zero]

theorem Lam_univ' (a : Matrix ι ι R) : Lam a Finset.univ Finset.univ = a.det := by
  rw [Lam_eq a _ _ rfl rfl]
  set e := (Finset.univ : Finset ι).orderEmbOfFin rfl
  have hb : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.injective, by convert Fintype.card_fin _ using 1; exact Finset.card_univ.symm⟩
  exact det_submatrix_equiv_self (Equiv.ofBijective e hb) a

theorem sgn_Lam' (a : Matrix ι ι R) : exteriorParityMatrix R * Lam a = Lam a * exteriorParityMatrix R := by
  ext S T; simp only [exteriorParityMatrix, diagonal_mul, mul_diagonal]
  by_cases h : S.card = T.card
  · rw [h, mul_comm]
  · rw [Lam_deg' _ _ _ h, mul_zero, zero_mul]

theorem card_filter_lt_orderEmbOfFin (s : Finset ι) {n : ℕ} (h : s.card = n) (r : Fin n) :
    (s.filter (· < s.orderEmbOfFin h r)).card = r := by
  have : s.filter (· < s.orderEmbOfFin h r) = (Finset.Iio r).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hx
      exact ⟨y, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h y, (s.orderEmbOfFin h).lt_iff_lt.2 hy⟩
  rw [this, Finset.card_map, Fin.card_Iio]

theorem orderEmbOfFin_succAbove_eq_erase (S : Finset ι) {k : ℕ} (hS : S.card = k + 1) (r : Fin (k + 1))
    (h' : (S.erase (S.orderEmbOfFin hS r)).card = k) :
    (fun x => S.orderEmbOfFin hS (r.succAbove x)) = (S.erase (S.orderEmbOfFin hS r)).orderEmbOfFin h' := by
  apply Finset.orderEmbOfFin_unique
  · intro x; rw [Finset.mem_erase]
    exact ⟨fun e => Fin.succAbove_ne r x ((S.orderEmbOfFin hS).injective e), Finset.orderEmbOfFin_mem _ _ _⟩
  · exact (S.orderEmbOfFin hS).strictMono.comp (Fin.strictMono_succAbove r)

theorem laplace (a : Matrix ι ι R) (j : ι) (S T : Finset ι) {k : ℕ} (hS : S.card = k + 1) (hT : T.card = k) :
    (if j ∉ T then Lam a S (insert j T) * (-1) ^ (T.filter (· < j)).card else 0) =
    ∑ r : Fin (k + 1), (-1) ^ (r : ℕ) * a (S.orderEmbOfFin hS r) j * Lam a (S.erase (S.orderEmbOfFin hS r)) T := by
  set f := S.orderEmbOfFin hS
  set g := T.orderEmbOfFin hT
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) R := of fun r => Fin.cons (a (f r) j) (fun c => a (f r) (g c))
  have hB : B.det = ∑ r : Fin (k + 1), (-1) ^ (r : ℕ) * a (f r) j * Lam a (S.erase (f r)) T := by
    rw [det_succ_column_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h' : (S.erase (f r)).card = k := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hS]; rfl
    rw [Lam_eq a _ _ h' hT, ← orderEmbOfFin_succAbove_eq_erase S hS r h']
    rfl
  rw [← hB]
  by_cases hj' : j ∈ T
  · rw [if_neg (not_not.2 hj')]
    obtain ⟨c0, hc0⟩ : j ∈ Set.range g := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hj'
    exact (det_zero_of_column_eq (Fin.succ_ne_zero c0).symm (fun r => by simp [B, hc0])).symm
  · have hj := hj'
    rw [if_pos hj]
    have hT' : (insert j T).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hT]
    set g' := (insert j T).orderEmbOfFin hT'
    have hp : (T.filter (· < j)).card < k + 1 := Nat.lt_succ_of_le (hT ▸ Finset.card_filter_le _ _)
    set p : Fin (k + 1) := ⟨_, hp⟩
    have hjp : g' p = j := by
      obtain ⟨q, hq⟩ : j ∈ Set.range g' := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_insert_self j T)
      have := card_filter_lt_orderEmbOfFin (insert j T) hT' q
      rw [hq, Finset.filter_insert, if_neg (lt_irrefl j)] at this
      have : q = p := Fin.ext this.symm
      rw [← this, hq]
    have hsa : (fun x => g' (p.succAbove x)) = g := by
      apply Finset.orderEmbOfFin_unique
      · intro x
        have hm := Finset.orderEmbOfFin_mem (insert j T) hT' (p.succAbove x)
        rcases Finset.mem_insert.1 hm with h | h
        · exact absurd (g'.injective (h.trans hjp.symm)) (Fin.succAbove_ne p x)
        · exact h
      · exact g'.strictMono.comp (Fin.strictMono_succAbove p)
    have : B = (a.submatrix f g').submatrix id p.cycleRange.symm := by
      ext r c
      refine Fin.cases ?_ (fun c => ?_) c
      · simp [B, Fin.cycleRange_symm_zero, hjp]
      · simp only [B, of_apply, Fin.cons_succ, submatrix_apply, id, Fin.cycleRange_symm_succ, ← hsa]
    rw [this, det_permute', Perm.sign_symm, Fin.sign_cycleRange, Lam_eq a _ _ hS hT', mul_comm]
    simp [p]; rfl

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]

theorem Lam_eps' (a : Matrix ι ι R) (j : ι) : Lam a * eps R j = (∑ i, a i j • eps R i) * Lam a := by
  ext S T
  rw [mul_eps_apply, Finset.sum_mul, Matrix.sum_apply]
  simp_rw [smul_mul_assoc, Matrix.smul_apply, eps_mul_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  by_cases hd : S.card = T.card + 1
  · rw [laplace a j S T hd rfl]
    have hsum : ∀ F : ι → R, ∑ i ∈ S, F i = ∑ r, F (S.orderEmbOfFin hd r) := fun F => by
      conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S hd]
      exact Finset.sum_image fun x _ y _ e => (S.orderEmbOfFin hd).injective e
    rw [hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [card_filter_lt_orderEmbOfFin]; ring
  · rw [Finset.sum_eq_zero]
    · by_cases h : j ∈ T
      · rw [if_neg (not_not.2 h)]
      · rw [if_pos h, Lam_deg' _ _ _ (by rw [Finset.card_insert_of_notMem h]; exact hd), zero_mul]
    · intro i hi
      have := Finset.card_erase_of_mem hi
      have := Finset.card_pos.2 ⟨i, hi⟩
      rw [Lam_deg' _ _ _ (by omega), mul_zero, mul_zero]

theorem zero_of_eps (N : Matrix (Finset ι) (Finset ι) R) (u : ι → Matrix (Finset ι) (Finset ι) R)
    (h : ∀ j, N * eps R j = u j * N) (h0 : ∀ P, N P ∅ = 0) : N = 0 := by
  suffices ∀ n, ∀ Q : Finset ι, Q.card = n → ∀ P, N P Q = 0 by ext P Q; exact this _ Q rfl P
  intro n
  induction n with
  | zero => intro Q hQ P; rw [Finset.card_eq_zero.1 hQ]; exact h0 P
  | succ n ih =>
    intro Q hQ P
    obtain ⟨j, hj⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hQ' : (Q.erase j).card = n := by rw [Finset.card_erase_of_mem hj, hQ]; rfl
    have e := congrFun (congrFun (h j) P) (Q.erase j)
    rw [mul_eps_apply, if_pos (Finset.notMem_erase j Q), Finset.insert_erase hj, Matrix.mul_apply,
      Finset.sum_eq_zero (fun U _ => by rw [ih _ hQ' U, mul_zero])] at e
    have := congrArg (· * (-1 : R) ^ ((Q.erase j).filter (· < j)).card) e
    simpa [mul_assoc, ← mul_pow] using this

theorem ext_eps' (M M' : Matrix (Finset ι) (Finset ι) R) (u : ι → Matrix (Finset ι) (Finset ι) R)
    (h : ∀ j, M * eps R j = u j * M) (h' : ∀ j, M' * eps R j = u j * M') (h0 : ∀ P, M P ∅ = M' P ∅) : M = M' :=
  sub_eq_zero.1 (zero_of_eps (M - M') u (fun j => by rw [sub_mul, mul_sub, h, h'])
    (fun P => by rw [Matrix.sub_apply, h0, sub_self]))

theorem Lam_col (a : Matrix ι ι R) (P : Finset ι) : Lam a P ∅ = if P = ∅ then 1 else 0 := by
  split_ifs with h
  · rw [h, Lam_empty']
  · exact Lam_deg' _ _ _ (by simpa using h)

theorem Lam_one' : Lam (1 : Matrix ι ι R) = 1 := by
  refine ext_eps' _ _ (eps R) (fun j => ?_) (fun j => by rw [one_mul, mul_one]) (fun P => ?_)
  · rw [Lam_eps']; simp [one_apply]
  · rw [Lam_col, one_apply]

theorem Lam_mul' (a b : Matrix ι ι R) : Lam (a * b) = Lam a * Lam b := by
  refine ext_eps' _ _ (fun j => ∑ i, (a * b) i j • eps R i) (Lam_eps' _) (fun j => ?_) (fun P => ?_)
  · rw [mul_assoc, Lam_eps', Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [← mul_assoc, mul_smul_comm, Lam_eps', smul_mul_assoc, Finset.sum_mul, Finset.smul_sum,
      smul_mul_assoc, smul_smul, mul_apply, Finset.sum_smul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  · rw [mul_apply, Lam_col]
    simp_rw [Lam_col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Lam_col]

theorem Lam_smul_one' (s : R) : Lam (s • (1 : Matrix ι ι R)) = diagonal fun P => s ^ P.card := by
  refine ext_eps' _ _ (fun j => s • eps R j) (fun j => ?_) (fun j => ?_) (fun P => ?_)
  · rw [Lam_eps']; congr 1; simp [one_apply]
  · ext P Q; rw [diagonal_mul, smul_mul_assoc, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    by_cases h : eps R j P Q = 0
    · simp [h]
    · rw [eps_deg j P Q h]; ring
  · rw [Lam_col, diagonal_apply]; split_ifs <;> simp_all

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]

theorem eps_key (i j k : ι) : eps R i * (eps R j)ᵀ * eps R k - eps R k * (eps R i * (eps R j)ᵀ) =
    if j = k then eps R i else 0 := by
  have e1 : eps R k * eps R i = -(eps R i * eps R k) := eq_neg_of_add_eq_zero_left (eps_eps' k i)
  have e2 := eps_iota' (R := R) k j
  calc _ = eps R i * ((eps R k * (eps R j)ᵀ + (eps R j)ᵀ * eps R k)) := by
        rw [← mul_assoc (eps R k), e1]; noncomm_ring
    _ = _ := by rw [e2]; by_cases h : j = k <;> simp [h, eq_comm]

theorem dLam_eps' (a : Matrix ι ι R) (k : ι) : dLam a * eps R k - eps R k * dLam a = ∑ i, a i k • eps R i := by
  simp_rw [dLam, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, eps_key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem dLam_comm_sum (a : Matrix ι ι R) (c : ι → R) :
    dLam a * (∑ k, c k • eps R k) - (∑ k, c k • eps R k) * dLam a = ∑ i, (∑ k, a i k * c k) • eps R i := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    dLam_eps', Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem dLam_col (a : Matrix ι ι R) (P : Finset ι) : dLam a P ∅ = 0 := by
  simp [dLam, Matrix.sum_apply, mul_eps_transpose_apply]

theorem mul_dLam_col (M : Matrix (Finset ι) (Finset ι) R) (a : Matrix ι ι R) (P : Finset ι) :
    (M * dLam a) P ∅ = 0 := by
  simp [mul_apply, dLam_col]

theorem ext_der (M M' : Matrix (Finset ι) (Finset ι) R)
    (h : ∀ j, M * eps R j - eps R j * M = M' * eps R j - eps R j * M') (h0 : ∀ P, M P ∅ = M' P ∅) : M = M' :=
  sub_eq_zero.1 (zero_of_eps (M - M') (eps R) (fun j => by
      have := h j; rw [sub_mul, mul_sub]; rw [← sub_eq_zero] at this ⊢; rw [← this]; abel)
    (fun P => by rw [Matrix.sub_apply, h0, sub_self]))

theorem dLam_br' (a b : Matrix ι ι R) : dLam a * dLam b - dLam b * dLam a = dLam (a * b - b * a) := by
  refine ext_der _ _ (fun j => ?_) (fun P => ?_)
  · have hX : ∀ X Y E : Matrix (Finset ι) (Finset ι) R, (X * Y - Y * X) * E - E * (X * Y - Y * X) =
        (X * (Y * E - E * Y) - (Y * E - E * Y) * X) - (Y * (X * E - E * X) - (X * E - E * X) * Y) := by
      intros; noncomm_ring
    rw [hX, dLam_eps', dLam_eps', dLam_comm_sum, dLam_comm_sum, dLam_eps', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, Matrix.sub_apply, mul_apply, mul_apply]
  · rw [Matrix.sub_apply, mul_dLam_col, mul_dLam_col, dLam_col, sub_zero]

theorem dLam_transpose' (a : Matrix ι ι R) : dLam aᵀ = (dLam a)ᵀ := by
  simp only [dLam, transpose_sum, transpose_smul, transpose_mul, transpose_transpose, transpose_apply]
  exact Finset.sum_comm

theorem dLam_one' : dLam (1 : Matrix ι ι R) = diagonal fun P => (P.card : R) := by
  refine ext_der _ _ (fun j => ?_) (fun P => ?_)
  · rw [dLam_eps']
    ext P Q
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
    simp only [one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : eps R j P Q = 0
    · simp [h]
    · rw [eps_deg j P Q h]; push_cast; ring
  · rw [dLam_col, diagonal_apply]; split_ifs with h <;> simp [h]

theorem dLam_deg' (a : Matrix ι ι R) (P Q : Finset ι) (h : P.card ≠ Q.card) : dLam a P Q = 0 := by
  simp only [dLam, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [eps_mul_apply, transpose_apply]
  split_ifs with hi
  · by_cases h2 : eps R j Q (P.erase i) = 0
    · simp [h2]
    · have := eps_deg j Q (P.erase i) h2
      rw [Finset.card_erase_of_mem hi] at this
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
  · simp

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem contDiff_Lam' (P Q : Finset ι) : ContDiff ℝ (⊤ : ℕ∞) fun a : ι → ι → ℝ => Lam (of a) P Q := by
  by_cases h : Q.card = P.card
  · simp only [Lam_apply, dif_pos h, det_apply, submatrix_apply, of_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℝ _ _)
  · simp only [Lam_apply, dif_neg h]; exact contDiff_const

theorem hasDerivAt_mat_mul {κ : Type} [Fintype κ] {M N : ℝ → Matrix κ κ ℝ} {M' N' : Matrix κ κ ℝ} {t : ℝ}
    (hM : ∀ P Q, HasDerivAt (fun s => M s P Q) (M' P Q) t) (hN : ∀ P Q, HasDerivAt (fun s => N s P Q) (N' P Q) t)
    (P Q : κ) : HasDerivAt (fun s => (M s * N s) P Q) ((M' * N t + M t * N') P Q) t := by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun U _ => (hM P U).mul (hN U Q)

theorem hasDerivAt_Lam_curve (α : ℝ → Matrix ι ι ℝ) (v x : ι → ι → ℝ) (t : ℝ) (hx : α t = x)
    (h : ∀ i j, HasDerivAt (fun s => α s i j) (v i j) t) (P Q : Finset ι) :
    HasDerivAt (fun s => Lam (α s) P Q) (fderiv ℝ (fun a : ι → ι → ℝ => Lam (of a) P Q) x v) t := by
  have hα : HasDerivAt (fun s => (α s : ι → ι → ℝ)) (v : ι → ι → ℝ) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j
  have hf := ((contDiff_Lam' P Q).differentiable (by simp)).differentiableAt (x := x)
  subst hx
  exact hf.hasFDerivAt.comp_hasDerivAt t hα

theorem hasDerivAt_line (x v : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => (x + (s - t) • v) i j) (v i j) t := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simpa using (((hasDerivAt_id t).sub_const t).mul_const (v i j)).const_add (x i j)

theorem Lam_line_deriv (b : Matrix ι ι ℝ) (t : ℝ) (P Q : Finset ι) :
    HasDerivAt (fun s => Lam (1 + (s - t) • b) P Q) (dLam b P Q) t := by
  set c : ℝ → Matrix ι ι ℝ := fun s => 1 + (s - t) • b
  have hc0 : c t = 1 := by simp [c]
  let x1 : ι → ι → ℝ := (1 : Matrix ι ι ℝ)
  let vb : ι → ι → ℝ := b
  let D : Matrix (Finset ι) (Finset ι) ℝ := of fun P Q => fderiv ℝ (fun a : ι → ι → ℝ => Lam (of a) P Q) x1 vb
  have hD : ∀ P Q, HasDerivAt (fun s => Lam (c s) P Q) (D P Q) t := fun P Q =>
    hasDerivAt_Lam_curve c vb x1 t hc0 (hasDerivAt_line 1 b t) P Q
  suffices D = dLam b by rw [← this]; exact hD P Q
  refine ext_der _ _ (fun j => ?_) (fun P => ?_)
  · rw [dLam_eps']
    have hL : ∀ P Q, HasDerivAt (fun s => (Lam (c s) * eps ℝ j) P Q) ((D * eps ℝ j + Lam (c t) * (0 : Matrix (Finset ι) (Finset ι) ℝ)) P Q) t :=
      hasDerivAt_mat_mul (N' := 0) hD (fun _ _ => hasDerivAt_const _ _)
    have hM : ∀ P U, HasDerivAt (fun s => (∑ i, c s i j • eps ℝ i) P U) ((∑ i, b i j • eps ℝ i) P U) t := by
      intro P U
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_line 1 b t i j).mul_const _
    have hR := hasDerivAt_mat_mul hM hD
    have e : ∀ P Q, (D * eps ℝ j + Lam (c t) * (0 : Matrix (Finset ι) (Finset ι) ℝ)) P Q =
        ((∑ i, b i j • eps ℝ i) * Lam (c t) + (∑ i, c t i j • eps ℝ i) * D) P Q := fun P Q =>
      (hL P Q).unique (by simp_rw [Lam_eps'] at hR ⊢; convert hR P Q using 1)
    have e' : D * eps ℝ j = (∑ i, b i j • eps ℝ i) + eps ℝ j * D := by
      ext P Q; have := e P Q
      simp only [hc0, Lam_one', mul_zero, add_zero, mul_one] at this
      rw [this]; congr 2; simp [one_apply]
    rw [e']; abel
  · rw [dLam_col]
    have h0 : HasDerivAt (fun s => Lam (c s) P ∅) 0 t := by simp_rw [Lam_col]; exact hasDerivAt_const _ _
    exact (hD P ∅).unique h0

theorem hasDerivAt_Lam'' (a : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => a t i j) ((b * a t) i j) t) (P Q : Finset ι) :
    HasDerivAt (fun t => Lam (a t) P Q) ((dLam b * Lam (a t)) P Q) t := by
  have hβ : ∀ i j, HasDerivAt (fun s => ((1 + (s - t) • b) * a t) i j) ((b * a t) i j) t := by
    intro i j
    simp_rw [add_mul, one_mul, smul_mul_assoc]
    exact hasDerivAt_line (a t) (b * a t) t i j
  have h1 := hasDerivAt_Lam_curve _ _ (a t) t (by simp) hβ P Q
  have h2 := hasDerivAt_mat_mul (M := fun s => Lam (1 + (s - t) • b)) (N := fun _ => Lam (a t)) (N' := 0)
    (Lam_line_deriv b t) (fun _ _ => hasDerivAt_const _ _) P Q
  simp_rw [← Lam_mul'] at h2
  have := h1.unique h2
  rw [mul_zero, add_zero] at this
  rw [← this]
  exact hasDerivAt_Lam_curve a _ (a t) t rfl h P Q

theorem hasDerivAt_Lam''' (a : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => a t i j) ((a t * b) i j) t) (P Q : Finset ι) :
    HasDerivAt (fun t => Lam (a t) P Q) ((Lam (a t) * dLam b) P Q) t := by
  have hβ : ∀ i j, HasDerivAt (fun s => (a t * (1 + (s - t) • b)) i j) ((a t * b) i j) t := by
    intro i j
    simp_rw [mul_add, mul_one, mul_smul_comm]
    exact hasDerivAt_line (a t) (a t * b) t i j
  have h1 := hasDerivAt_Lam_curve _ _ (a t) t (by simp) hβ P Q
  have h2 := hasDerivAt_mat_mul (M := fun _ => Lam (a t)) (M' := 0) (N := fun s => Lam (1 + (s - t) • b))
    (fun _ _ => hasDerivAt_const _ _) (Lam_line_deriv b t) P Q
  simp_rw [← Lam_mul'] at h2
  have := h1.unique h2
  rw [zero_mul, zero_add] at this
  rw [← this]
  exact hasDerivAt_Lam_curve a _ (a t) t rfl h P Q

end UnitaryBaseChange.ExteriorMultiplicationMatrices
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {ι : Type} [Fintype ι] [LinearOrder ι] {R : Type} [CommRing R]
theorem eps_eps (i j : ι) : eps R i * eps R j + eps R j * eps R i = 0 := ExteriorMultiplicationMatrices.eps_eps' i j
theorem eps_sq (i : ι) : eps R i * eps R i = 0 := ExteriorMultiplicationMatrices.eps_sq' i
theorem eps_iota (i j : ι) : eps R i * (eps R j)ᵀ + (eps R j)ᵀ * eps R i = if i = j then 1 else 0 := ExteriorMultiplicationMatrices.eps_iota' i j
theorem eps_deg (i : ι) (P Q : Finset ι) (h : eps R i P Q ≠ 0) : P.card = Q.card + 1 := ExteriorMultiplicationMatrices.eps_deg i P Q h
theorem eps_map {R' : Type} [CommRing R'] (f : R →+* R') (i : ι) : (eps R i).map f = eps R' i := ExteriorMultiplicationMatrices.eps_map f i
theorem sgn_eps (i : ι) : exteriorParityMatrix R * eps R i = -(eps R i * exteriorParityMatrix R) := ExteriorMultiplicationMatrices.sgn_eps i
theorem sgn_sq : (exteriorParityMatrix R : Matrix (Finset ι) _ R) * exteriorParityMatrix R = 1 := ExteriorMultiplicationMatrices.sgn_sq
theorem Lam_one : Lam (1 : Matrix ι ι R) = 1 := ExteriorMultiplicationMatrices.Lam_one'
theorem Lam_mul (a b : Matrix ι ι R) : Lam (a * b) = Lam a * Lam b := ExteriorMultiplicationMatrices.Lam_mul' a b
theorem Lam_transpose (a : Matrix ι ι R) : Lam aᵀ = (Lam a)ᵀ := ExteriorMultiplicationMatrices.Lam_transpose' a
theorem Lam_map {R' : Type} [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) : (Lam a).map f = Lam (a.map f) := ExteriorMultiplicationMatrices.Lam_map' f a
theorem Lam_deg (a : Matrix ι ι R) (P Q : Finset ι) (h : P.card ≠ Q.card) : Lam a P Q = 0 := ExteriorMultiplicationMatrices.Lam_deg' a P Q h
theorem Lam_empty (a : Matrix ι ι R) : Lam a ∅ ∅ = 1 := ExteriorMultiplicationMatrices.Lam_empty' a
theorem Lam_univ (a : Matrix ι ι R) : Lam a Finset.univ Finset.univ = a.det := ExteriorMultiplicationMatrices.Lam_univ' a
theorem Lam_eps (a : Matrix ι ι R) (j : ι) : Lam a * eps R j = (∑ i, a i j • eps R i) * Lam a := ExteriorMultiplicationMatrices.Lam_eps' a j
theorem Lam_smul_one (s : R) : Lam (s • (1 : Matrix ι ι R)) = diagonal fun P => s ^ P.card := ExteriorMultiplicationMatrices.Lam_smul_one' s
theorem sgn_Lam (a : Matrix ι ι R) : exteriorParityMatrix R * Lam a = Lam a * exteriorParityMatrix R := ExteriorMultiplicationMatrices.sgn_Lam' a
theorem ext_eps (M M' : Matrix (Finset ι) (Finset ι) R) (u : ι → Matrix (Finset ι) (Finset ι) R)
    (h : ∀ j, M * eps R j = u j * M) (h' : ∀ j, M' * eps R j = u j * M') (h0 : ∀ P, M P ∅ = M' P ∅) : M = M' := ExteriorMultiplicationMatrices.ext_eps' M M' u h h' h0
theorem dLam_eps (a : Matrix ι ι R) (j : ι) : dLam a * eps R j - eps R j * dLam a = ∑ i, a i j • eps R i := ExteriorMultiplicationMatrices.dLam_eps' a j
theorem dLam_commutator (a b : Matrix ι ι R) : dLam a * dLam b - dLam b * dLam a = dLam (a * b - b * a) := ExteriorMultiplicationMatrices.dLam_br' a b
theorem dLam_transpose (a : Matrix ι ι R) : dLam aᵀ = (dLam a)ᵀ := ExteriorMultiplicationMatrices.dLam_transpose' a
theorem dLam_one : dLam (1 : Matrix ι ι R) = diagonal fun P => (P.card : R) := ExteriorMultiplicationMatrices.dLam_one'
theorem dLam_deg (a : Matrix ι ι R) (P Q : Finset ι) (h : P.card ≠ Q.card) : dLam a P Q = 0 := ExteriorMultiplicationMatrices.dLam_deg' a P Q h
theorem contDiff_Lam (P Q : Finset ι) : ContDiff ℝ (⊤ : ℕ∞) fun a : ι → ι → ℝ => Lam (of a) P Q := ExteriorMultiplicationMatrices.contDiff_Lam' P Q
theorem hasDerivAt_Lam (a : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => a t i j) ((b * a t) i j) t) (P Q : Finset ι) :
    HasDerivAt (fun t => Lam (a t) P Q) ((dLam b * Lam (a t)) P Q) t := ExteriorMultiplicationMatrices.hasDerivAt_Lam'' a b t h P Q
theorem hasDerivAt_Lam' (a : ℝ → Matrix ι ι ℝ) (b : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => a t i j) ((a t * b) i j) t) (P Q : Finset ι) :
    HasDerivAt (fun t => Lam (a t) P Q) ((Lam (a t) * dLam b) P Q) t := ExteriorMultiplicationMatrices.hasDerivAt_Lam''' a b t h P Q
end UnitaryBaseChange
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {ι : Type} [Fintype ι] [LinearOrder ι]
scoped instance (priority := high) topM {m n : Type} [Fintype m] [Fintype n] : TopologicalSpace (Matrix m n ℝ) :=
  (Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
abbrev ExteriorAlgebraEndMatrix (ι : Type) := Matrix (Finset ι) (Finset ι) ℝ
def io (q : ι → ℝ) : ExteriorAlgebraEndMatrix ι := ∑ l, q l • (eps ℝ l)ᵀ
def dL (a b : Matrix ι ι ℝ) : ExteriorAlgebraEndMatrix ι := ∑ j, eps ℝ j * Lam a * io (b j)
theorem eps_ac (i j : ι) : eps ℝ i * eps ℝ j = -(eps ℝ j * eps ℝ i) := eq_neg_of_add_eq_zero_left (eps_eps i j)
theorem io_mul_eps (q : ι → ℝ) (l : ι) : io q * eps ℝ l = q l • (1 : ExteriorAlgebraEndMatrix ι) - eps ℝ l * io q := by
  rw [eq_sub_iff_add_eq, io, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∀ i, q i • (eps ℝ i)ᵀ * eps ℝ l + eps ℝ l * q i • (eps ℝ i)ᵀ = if l = i then q i • (1 : ExteriorAlgebraEndMatrix ι) else 0 := by
    intro i
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, eps_iota]; split_ifs <;> simp
  simp only [this]; simp
theorem eps_mul_io (q : ι → ℝ) (l : ι) : eps ℝ l * io q = q l • (1 : ExteriorAlgebraEndMatrix ι) - io q * eps ℝ l := by
  rw [io_mul_eps]; abel
theorem io_apply_empty (q : ι → ℝ) (P : Finset ι) : io q P ∅ = 0 := by
  simp [io, Matrix.sum_apply, eps, (Finset.insert_ne_empty _ _).symm]
theorem anti_sum (c : ι → ι → ℝ) (h : ∀ i j, c i j = c j i) (Z : ExteriorAlgebraEndMatrix ι) :
    ∑ j, ∑ i, c j i • (eps ℝ j * (eps ℝ i * Z)) = 0 := by
  have : ∑ j, ∑ i, c j i • (eps ℝ j * (eps ℝ i * Z)) = -∑ j, ∑ i, c j i • (eps ℝ j * (eps ℝ i * Z)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, eps_ac, h i j, neg_mul, smul_neg, mul_assoc]
  have h2 := eq_neg_iff_add_eq_zero.1 this
  rw [← two_smul ℝ] at h2
  simpa using h2
theorem sum_eps_mul_dL_eq_zero (a : Matrix ι ι ℝ) (b : ι → Matrix ι ι ℝ) (h : ∀ j i l, b j i l = b i j l) :
    ∑ j, eps ℝ j * dL a (b j) = 0 := by
  simp only [dL, io, Finset.mul_sum, mul_smul_comm, mul_assoc]
  have : ∀ j, ∑ i, ∑ l, b j i l • (eps ℝ j * (eps ℝ i * (Lam a * (eps ℝ l)ᵀ))) =
    ∑ l, ∑ i, b j i l • (eps ℝ j * (eps ℝ i * (Lam a * (eps ℝ l)ᵀ))) := fun j => Finset.sum_comm
  simp only [this]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => anti_sum (fun j i => b j i l) (fun i j => h i j l) _
theorem sum_eps_Lam (a : Matrix ι ι ℝ) (Z : ι → ExteriorAlgebraEndMatrix ι) :
    ∑ j, eps ℝ j * (Lam a * ∑ l, a j l • Z l) = Lam a * ∑ l, eps ℝ l * Z l := by
  simp only [Finset.mul_sum, ← mul_assoc, Lam_eps, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_comm
def ent {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
@[simp] theorem ent_apply {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (i : m) (j : n) (a : Matrix m n ℝ) :
  ent i j a = a i j := rfl
section
variable {m n E : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem matrix_contDiffAt_of_entries {f : E → Matrix m n ℝ} {x} (h : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f y i j) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) f x := by
  have : f = fun y => ∑ i, ∑ j, f y i j • Matrix.single i j (1 : ℝ) := by
    funext y; simp only [smul_single, smul_eq_mul, mul_one]; exact matrix_eq_sum_single _
  rw [this]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const
theorem contDiffAt_matrix_entry {f : E → Matrix m n ℝ} {x} (h : ContDiffAt ℝ (⊤ : ℕ∞) f x) (i j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f y i j) x := (ent i j).contDiff.contDiffAt.comp x h
theorem hasDerivAt_matrix_of_apply {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t} (h : ∀ i j, HasDerivAt (fun y => f y i j) (f' i j) t) :
    HasDerivAt f f' t := by
  have e : ∀ a : Matrix m n ℝ, a = ∑ i, ∑ j, a i j • Matrix.single i j (1 : ℝ) := by
    intro y; simp only [smul_single, smul_eq_mul, mul_one]; exact matrix_eq_sum_single _
  rw [funext fun y => e (f y), e f']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).smul_const _
theorem hasDerivAt_ent {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t} (h : HasDerivAt f f' t) (i j) :
    HasDerivAt (fun y => f y i j) (f' i j) t := (ent i j).hasFDerivAt.comp_hasDerivAt t h
theorem of_deriv {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t} (h : HasDerivAt f f' t) :
    (of fun i j => deriv (fun y => f y i j) t) = f' := by
  ext i j; exact (hasDerivAt_ent h i j).deriv
def trL : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℝ ℝ)
@[simp] theorem trL_apply (a : Matrix n n ℝ) : trL a = a.trace := rfl
def tpL : Matrix m n ℝ →L[ℝ] Matrix n m ℝ := LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
@[simp] theorem tpL_apply (a : Matrix m n ℝ) : tpL a = aᵀ := rfl
end
def ioL : (ι → ℝ) →L[ℝ] ExteriorAlgebraEndMatrix ι := LinearMap.toContinuousLinearMap
  { toFun := io, map_add' := by intro a b; simp [io, add_smul, Finset.sum_add_distrib]
    map_smul' := by intro a b; simp [io, Finset.smul_sum, smul_smul] }
@[simp] theorem ioL_apply (q : ι → ℝ) : ioL q = io q := rfl
theorem contDiff_Lam₂ : ContDiff ℝ (⊤ : ℕ∞) (Lam : Matrix ι ι ℝ → ExteriorAlgebraEndMatrix ι) := contDiff_iff_contDiffAt.2 fun a =>
  matrix_contDiffAt_of_entries fun P Q => ((contDiff_Lam P Q).comp (f := fun (a : Matrix ι ι ℝ) i j => a i j)
    (contDiff_pi.2 fun i => contDiff_pi.2 fun j => (ent i j).contDiff)).contDiffAt
theorem dL_mul_eps (a b : Matrix ι ι ℝ) (j) : dL a b * eps ℝ j =
    (∑ i, a i j • eps ℝ i) * dL a b + (∑ i, b i j • eps ℝ i) * Lam a := by
  simp only [dL, Finset.sum_mul, mul_assoc, io_mul_eps, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, mul_one,
    smul_mul_assoc]
  rw [sub_eq_add_neg, add_comm]; congr 1
  simp only [← mul_assoc (Lam a), Lam_eps, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
    ← Finset.sum_neg_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, eps_ac, neg_mul, smul_neg, neg_neg, mul_assoc]
theorem hasDerivAt_Lam₂ {a : ℝ → Matrix ι ι ℝ} {b t} (h : HasDerivAt a b t) : HasDerivAt (fun t => Lam (a t)) (dL (a t) b) t := by
  have h1 := ((contDiff_Lam₂.differentiable (by simp)) (a t)).hasFDerivAt.comp_hasDerivAt t h
  set D := fderiv ℝ Lam (a t) b
  change HasDerivAt (fun t => Lam (a t)) D t at h1
  have : D - dL (a t) b = 0 := by
    refine ext_eps _ _ (fun j => ∑ i, a t i j • eps ℝ i) (fun j => ?_) (by simp) fun P => ?_
    · have h2 := h1.mul_const (eps ℝ j)
      simp only [Lam_eps] at h2
      have h3 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_ent h i j).smul_const (eps ℝ i)).fun_mul h1
      rw [sub_mul, h2.unique h3, dL_mul_eps, mul_sub]; abel
    · have h2 := hasDerivAt_ent h1 P ∅
      have e : ∀ s, Lam (a s) P ∅ = if P = ∅ then 1 else 0 := fun s => by
        split_ifs with hP
        · rw [hP, Lam_empty]
        · exact Lam_deg _ _ _ (by simpa using hP)
      simp only [e] at h2
      simp [h2.unique (hasDerivAt_const _ _), dL, Matrix.sum_apply, mul_apply (N := io _), io_apply_empty]
  rwa [← sub_eq_zero.1 this]
theorem dL_one_eq_dLam (b : Matrix ι ι ℝ) : dL 1 b = dLam b := by
  simp [dL, dLam, Lam_one, io, Finset.mul_sum]
theorem cartan (a b : Matrix ι ι ℝ) (r : ι → Matrix ι ι ℝ) (h : ∀ j i l, r j i l = r i j l) (q : ι → ℝ)
    (K : ExteriorAlgebraEndMatrix ι) (K1 K2 : ι → ExteriorAlgebraEndMatrix ι) :
    ∑ j, eps ℝ j * ((dL a (r j) * io q + Lam a * io (b j)) * K + Lam a * io q * (∑ l, a j l • K1 l + K2 j)) =
      dL a b * K + Lam a * ∑ l, q l • K1 l - Lam a * io q * ∑ l, eps ℝ l * K1 l
        + ∑ j, eps ℝ j * (Lam a * io q * K2 j) := by
  have h1 := sum_eps_mul_dL_eq_zero a r h
  have h2 := sum_eps_Lam a fun l => io q * K1 l
  simp only [← mul_assoc (eps ℝ _) (io q), eps_mul_io, sub_mul, smul_mul_assoc, one_mul, Finset.sum_sub_distrib, mul_sub] at h2
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← mul_assoc _ _ K, ← Finset.sum_mul, ← mul_assoc _ _ (io q), h1]
  rw [← add_assoc]; congr 1
  rw [add_sub_assoc]
  congr 1
  · simp [dL, mul_assoc]
  · convert h2 using 2 <;> simp [Finset.mul_sum, mul_assoc]
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Filter Topology MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {Z Z' A A' E E' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
def IsSmoothAtVia (ρ : Z → A) (f : Z → E) (z : Z) : Prop :=
  ∃ F : A → E, ContDiffAt ℝ (⊤ : ℕ∞) F (ρ z) ∧ ∀ᶠ y in 𝓝 z, f y = F (ρ y)
variable {ρ : Z → A} {f g : Z → E} {z : Z}
theorem IsSmoothAtVia.congr (h : IsSmoothAtVia ρ f z) (e : ∀ᶠ y in 𝓝 z, g y = f y) : IsSmoothAtVia ρ g z := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1, by filter_upwards [e, h2] with y a b using a.trans b⟩
theorem IsSmoothAtVia.self : IsSmoothAtVia ρ ρ z := ⟨id, contDiffAt_id, .of_forall fun _ => rfl⟩
theorem IsSmoothAtVia.const (c : E) : IsSmoothAtVia ρ (fun _ => c) z := ⟨fun _ => c, contDiffAt_const, .of_forall fun _ => rfl⟩
theorem IsSmoothAtVia.comp' {ρ' : Z' → A'} {f : Z' → E} {φ : Z → Z'} (h : IsSmoothAtVia ρ' f (φ z)) (c : ContinuousAt φ z)
    (h' : IsSmoothAtVia ρ (fun y => ρ' (φ y)) z) : IsSmoothAtVia ρ (fun y => f (φ y)) z := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨F', h3, h4⟩ := h'
  exact ⟨fun a => F (F' a), ContDiffAt.comp _ (by rwa [← h4.self_of_nhds]) h3,
    by filter_upwards [c.eventually h2, h4] with y a b using by rw [a, b]⟩
theorem IsSmoothAtVia.comp {T : E → E'} (h : IsSmoothAtVia ρ f z) (hT : ContDiffAt ℝ (⊤ : ℕ∞) T (f z)) : IsSmoothAtVia ρ (fun y => T (f y)) z := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨fun a => T (F a), ContDiffAt.comp _ (by rwa [← h2.self_of_nhds]) h1,
    by filter_upwards [h2] with y a using by rw [a]⟩
theorem IsSmoothAtVia.clm (T : E →L[ℝ] E') (h : IsSmoothAtVia ρ f z) : IsSmoothAtVia ρ (fun y => T (f y)) z := h.comp T.contDiff.contDiffAt
theorem IsSmoothAtVia.prod {g : Z → E'} (h : IsSmoothAtVia ρ f z) (h' : IsSmoothAtVia ρ g z) : IsSmoothAtVia ρ (fun y => (f y, g y)) z := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨F', h3, h4⟩ := h'
  exact ⟨fun a => (F a, F' a), h1.prodMk h3, by filter_upwards [h2, h4] with y a b using by rw [a, b]⟩
theorem IsSmoothAtVia.add (h : IsSmoothAtVia ρ f z) (h' : IsSmoothAtVia ρ g z) : IsSmoothAtVia ρ (fun y => f y + g y) z :=
  (h.prod h').comp (T := fun p => p.1 + p.2) (by fun_prop)
theorem IsSmoothAtVia.smul {f : Z → ℝ} (h : IsSmoothAtVia ρ f z) (h' : IsSmoothAtVia ρ g z) : IsSmoothAtVia ρ (fun y => f y • g y) z :=
  (h.prod h').comp (T := fun p => p.1 • p.2) (by fun_prop)
theorem IsSmoothAtVia.mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Z → R} (h : IsSmoothAtVia ρ f z) (h' : IsSmoothAtVia ρ g z) :
    IsSmoothAtVia ρ (fun y => f y * g y) z := (h.prod h').comp (T := fun p => p.1 * p.2) (by fun_prop)
theorem IsSmoothAtVia.sum {κ : Type} [Fintype κ] {f : κ → Z → E} (h : ∀ i, IsSmoothAtVia ρ (f i) z) : IsSmoothAtVia ρ (fun y => ∑ i, f i y) z := by
  choose F h1 h2 using h
  exact ⟨fun a => ∑ i, F i a, ContDiffAt.sum fun i _ => h1 i, by
    filter_upwards [eventually_all.2 h2] with y a using by simp only [a]⟩
theorem IsSmoothAtVia.pi {κ : Type} [Fintype κ] {f : Z → κ → E} (h : ∀ i, IsSmoothAtVia ρ (fun y => f y i) z) : IsSmoothAtVia ρ f z := by
  choose F h1 h2 using h
  exact ⟨fun a i => F i a, contDiffAt_pi.2 h1, by
    filter_upwards [eventually_all.2 h2] with y a using funext a⟩
theorem IsSmoothAtVia.app {κ : Type} [Fintype κ] {f : Z → κ → E} (h : IsSmoothAtVia ρ f z) (i) : IsSmoothAtVia ρ (fun y => f y i) z :=
  h.clm (ContinuousLinearMap.proj i)
open scoped Matrix.Norms.Operator in
theorem IsSmoothAtVia.mat {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m] {f : Z → Matrix m n ℝ}
    (h : ∀ i j, IsSmoothAtVia ρ (fun y => f y i j) z) : IsSmoothAtVia ρ f z := by
  choose F h1 h2 using h
  exact ⟨fun a => Matrix.of fun i j => F i j a, matrix_contDiffAt_of_entries h1, by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (h2 i)] with y a using Matrix.ext a⟩
theorem IsSmoothAtVia.cont (h : IsSmoothAtVia ρ f z) (c : ContinuousAt ρ z) : ContinuousAt f z := by
  obtain ⟨F, h1, h2⟩ := h
  exact (h1.continuousAt.comp c).congr (h2.mono fun _ a => a.symm)
theorem IsSmoothAtVia.cda {f : A → E} {z} (h : IsSmoothAtVia id f z) : ContDiffAt ℝ (⊤ : ℕ∞) f z := by
  obtain ⟨F, h1, h2⟩ := h
  exact h1.congr_of_eventuallyEq h2
def Lin (ρ : Z → A) (f : Z → E) (z : Z) (L : A →L[ℝ] E) : Prop := ∀ (γ : ℝ → Z) t v, ContinuousAt γ t → γ t = z →
  HasDerivAt (fun s => ρ (γ s)) v t → HasDerivAt (fun s => f (γ s)) (L v) t
theorem lin_of {F : A → E} (h1 : DifferentiableAt ℝ F (ρ z)) (h2 : ∀ᶠ y in 𝓝 z, f y = F (ρ y)) :
    Lin ρ f z (fderiv ℝ F (ρ z)) := by
  rintro γ t v c rfl d
  exact (h1.hasFDerivAt.comp_hasDerivAt t d).congr_of_eventuallyEq (c.eventually h2)
structure Fl (ρ : Z → A) where
  γ : Z → ℝ → Z
  v : A →L[ℝ] A
  cont : ∀ z, ContinuousAt (γ z) 0
  zero : ∀ z, γ z 0 = z
  der : ∀ z, HasDerivAt (fun t => ρ (γ z t)) (v (ρ z)) 0
def Fl.D (φ : Fl ρ) (f : Z → E) (z : Z) : E := deriv (fun t => f (φ.γ z t)) 0
theorem Lin.hd {L} (h : Lin ρ f z L) (φ : Fl ρ) : HasDerivAt (fun t => f (φ.γ z t)) (L (φ.v (ρ z))) 0 :=
  h _ _ _ (φ.cont z) (φ.zero z) (φ.der z)
theorem Lin.D {L} (h : Lin ρ f z L) (φ : Fl ρ) : φ.D f z = L (φ.v (ρ z)) := (h.hd φ).deriv
theorem Fl.D_congr (φ : Fl ρ) (e : ∀ᶠ y in 𝓝 z, f y = g y) : φ.D f z = φ.D g z :=
  EventuallyEq.deriv_eq ((φ.cont z).eventually (p := fun y => f y = g y) (by rwa [φ.zero]))
theorem D_ev {F : A → E} (c : ContinuousAt ρ z) (h1 : ContDiffAt ℝ (⊤ : ℕ∞) F (ρ z)) (h2 : ∀ᶠ y in 𝓝 z, f y = F (ρ y))
    (φ : Fl ρ) : ∀ᶠ y in 𝓝 z, φ.D f y = fderiv ℝ F (ρ y) (φ.v (ρ y)) := by
  have : ∀ᶠ a in 𝓝 (ρ z), ContDiffAt ℝ 1 F a := (h1.of_le (by simp)).eventually (by simp)
  filter_upwards [c.eventually this, h2.eventually_nhds] with y a b
  exact (lin_of (a.differentiableAt (by simp)) b).D φ
theorem IsSmoothAtVia.D (h : IsSmoothAtVia ρ f z) (c : ContinuousAt ρ z) (φ : Fl ρ) : IsSmoothAtVia ρ (φ.D f) z := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨fun a => fderiv ℝ F a (φ.v a), (h1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply φ.v.contDiff.contDiffAt,
    D_ev c h1 h2 φ⟩
theorem IsSmoothAtVia.exists_lin_flow_commutator_eq (h : IsSmoothAtVia ρ f z) (c : ContinuousAt ρ z) : ∃ L, Lin ρ f z L ∧ ∀ φ ψ : Fl ρ,
    φ.D (ψ.D f) z - ψ.D (φ.D f) z = L (ψ.v (φ.v (ρ z)) - φ.v (ψ.v (ρ z))) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨_, lin_of (h1.differentiableAt (by simp)) h2, ?_⟩
  have d := ((h1.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have : ∀ φ ψ : Fl ρ, φ.D (ψ.D f) z = fderiv ℝ (fderiv ℝ F) (ρ z) (φ.v (ρ z)) (ψ.v (ρ z)) +
      fderiv ℝ F (ρ z) (ψ.v (φ.v (ρ z))) := fun φ ψ => by
    have e := d.clm_apply ψ.v.hasFDerivAt
    rw [(lin_of e.differentiableAt (D_ev c h1 h2 ψ)).D φ, e.fderiv]; simp [add_comm]
  intro φ ψ
  rw [this, this, (h1.isSymmSndFDerivAt (by simp; skip)).eq (φ.v (ρ z)), map_sub]; abel
theorem IsSmoothAtVia.lin (h : IsSmoothAtVia ρ f z) : ∃ L, Lin ρ f z L := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨_, lin_of (h1.differentiableAt (by simp)) h2⟩
theorem IsSmoothAtVia.hd (h : IsSmoothAtVia ρ f z) (φ : Fl ρ) : HasDerivAt (fun t => f (φ.γ z t)) (φ.D f z) 0 := by
  obtain ⟨L, h⟩ := h.lin
  rw [h.D]; exact h.hd φ
theorem Fl.D_zero (φ : Fl ρ) (e : ∀ᶠ y in 𝓝 z, f y = 0) : φ.D f z = 0 := by
  rw [φ.D_congr e]; simp [Fl.D]
section int
variable {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
theorem hasDerivAt_integral_of_compact_support₂ [CompleteSpace E] {W w : ℝ → G → E} {I : Set ℝ} {t : ℝ} {C : Set G} (hI : IsCompact I) (ht : I ∈ 𝓝 t)
    (hC : IsCompact C) (c1 : ∀ s ∈ I, Continuous (W s)) (c2 : ContinuousOn w.uncurry (I ×ˢ univ))
    (d : ∀ s ∈ I, ∀ x, HasDerivAt (fun s => W s x) (w s x) s) (z : ∀ s ∈ I, ∀ x ∉ C, W s x = 0 ∧ w s x = 0) :
    HasDerivAt (fun s => ∫ x, W s x ∂μ) (∫ x, w t x ∂μ) t := by
  obtain ⟨M, hM⟩ := (hI.prod hC).exists_bound_of_continuousOn (c2.mono (prod_mono_right (subset_univ _)))
  have tI := mem_of_mem_nhds ht
  have c3 : Continuous (w t) := continuousOn_univ.1
    (c2.comp (f := fun x => (t, x)) (by fun_prop) fun x _ => ⟨tI, trivial⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (Filter.mem_of_superset ht fun s hs => (c1 s hs).aestronglyMeasurable) ((c1 t tI).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC fun g hg => (z t tI g hg).1)) c3.aestronglyMeasurable
    (bound := C.indicator fun _ => M) (.of_forall fun g s hs => ?_)
    ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const hC.measure_lt_top.ne))
    (.of_forall fun g s hs => d s hs g)).2
  by_cases e : g ∈ C
  · rw [indicator_of_mem e]; exact hM (s, g) ⟨hs, e⟩
  · rw [indicator_of_notMem e, (z s hs g e).2]; simp
theorem int_D [CompleteSpace E] {ρ : G → A} (c : Continuous ρ) (φ : Fl ρ) (c' : Continuous φ.γ.uncurry)
    (ad : ∀ x s t, φ.γ x (s + t) = φ.γ (φ.γ x s) t) (mp : ∀ (f : G → E) t, ∫ x, f (φ.γ x t) ∂μ = ∫ x, f x ∂μ)
    {f : G → E} (h : ∀ x, IsSmoothAtVia ρ f x) {C} (hC : IsCompact C) (z : ∀ x ∉ C, f x = 0) : ∫ x, φ.D f x ∂μ = 0 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (h x).cont c.continuousAt
  have cD : Continuous (φ.D f) :=
    continuous_iff_continuousAt.2 fun x => ((h x).D c.continuousAt φ).cont c.continuousAt
  have := hasDerivAt_integral_of_compact_support₂ μ (W := fun s x => f (φ.γ x s)) (w := fun s x => φ.D f (φ.γ x s)) (I := Icc (-1) 1) (t := 0)
    isCompact_Icc (Icc_mem_nhds (by norm_num) (by norm_num)) ((hC.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image c')
    (fun s _ => cf.comp (c'.comp (f := fun x => (x, s)) (by fun_prop)))
    (cD.comp (c'.comp continuous_swap)).continuousOn (fun s _ x => ?_) (fun s hs x hx => ?_)
  · simp only [mp, φ.zero] at this
    exact this.unique (hasDerivAt_const _ _)
  · have := (h (φ.γ x s)).hd φ
    simp only [← ad] at this
    rw [← sub_self s] at this
    simpa using this.comp_sub_const s s
  · have : φ.γ x s ∉ C := fun e => hx ⟨(_, -s), ⟨e, by linarith [hs.2], by linarith [hs.1]⟩, by
      simp [Function.uncurry, ← ad, φ.zero]⟩
    exact ⟨z _ this, φ.D_zero (Filter.mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds this) z)⟩
end int
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem hasDerivAt_congr_of_eq {f g : ℝ → E} {a b t} (h : HasDerivAt f a t) (e : ∀ s, g s = f s) (e' : b = a) :
    HasDerivAt g b t := by rw [funext e, e']; exact h
theorem rc : Continuous S.r := S.emb.continuous
def RightTranslationFlow (Z : S.g) : Fl (S.r : G → A) where
  γ x t := x * S.ex Z t
  v := (ContinuousLinearMap.mul ℝ A).flip Z.1
  cont _ := (continuous_const.mul (S.toLG.ex_cont Z)).continuousAt
  zero _ := by simp [LG.ex_zero]
  der x := by simpa [LG.ex_zero] using (S.toLG.ex_d Z 0).const_mul (S.r x)
def LF (Z : S.g) : Fl (S.r : G → A) where
  γ x t := S.ex Z t * x
  v := ContinuousLinearMap.mul ℝ A Z.1
  cont _ := ((S.toLG.ex_cont Z).mul continuous_const).continuousAt
  zero _ := by simp [LG.ex_zero]
  der x := by simpa [LG.ex_zero] using (S.toLG.ex_d Z 0).mul_const (S.r x)
@[simp] theorem RF_v_eq_mul (Z a) : (RightTranslationFlow S Z).v a = a * Z.1 := rfl
@[simp] theorem LF_v_eq_mul (Z a) : (LF S Z).v a = Z.1 * a := rfl
@[simp] theorem RF_gamma_eq_mul_ex (Z x t) : (RightTranslationFlow S Z).γ x t = x * S.ex Z t := rfl
@[simp] theorem LF_gamma_eq_ex_mul (Z x t) : (LF S Z).γ x t = S.ex Z t * x := rfl
abbrev RightBasisDerivative (i : ι) (f : G → E) : G → E := (RightTranslationFlow S (S.Y i)).D f
abbrev DL (i : ι) (f : G → E) : G → E := (LF S (S.Y i)).D f
theorem int_R [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (Z) {f : G → E}
    (h : ∀ x, IsSmoothAtVia S.r f x) {C} (hC : IsCompact C) (z : ∀ x ∉ C, f x = 0) : ∫ x, (RightTranslationFlow S Z).D f x ∂μ = 0 :=
  int_D μ (rc S) (RightTranslationFlow S Z) (continuous_fst.mul ((S.toLG.ex_cont Z).comp continuous_snd))
    (fun x s t => by simp [LG.ex_add, mul_assoc]) (fun f t => integral_mul_right_eq_self f _) h hC z
theorem int_L [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure] (Z) {f : G → E}
    (h : ∀ x, IsSmoothAtVia S.r f x) {C} (hC : IsCompact C) (z : ∀ x ∉ C, f x = 0) : ∫ x, (LF S Z).D f x ∂μ = 0 :=
  int_D μ (rc S) (LF S Z) (((S.toLG.ex_cont Z).comp continuous_snd).mul continuous_fst)
    (fun x s t => by simp [add_comm s, LG.ex_add, mul_assoc]) (fun f t => integral_mul_left_eq_self f _) h hC z
def p (x : G) : ι → ℝ := S.act (S.r x) 0
theorem smooth_p (x) : IsSmoothAtVia S.r (p S) x :=
  ⟨fun a => S.act a 0, ((S.actionSmooth x 0 S.U_zero).of_le le_top).comp (S.r x) (f := fun a => (a, (0 : ι → ℝ))) (by fun_prop),
    .of_forall fun _ => rfl⟩
theorem p_cont : Continuous (p S) := continuous_iff_continuousAt.2 fun x => (smooth_p S x).cont (rc S).continuousAt
theorem p_mem (x) : p S x ∈ S.U := S.act_mem x 0 S.U_zero
theorem p_mul (x y) : p S (x * y) = S.act (S.r x) (p S y) := S.act_mul x y 0 S.U_zero
variable {S}
theorem p_K {k} (h : k ∈ S.K) : p S k = 0 := by rw [p, S.act_K k h 0 S.U_zero, mulVec_zero]
theorem p_R {k} (h : k ∈ S.K) (x) : p S (x * k) = p S x := by rw [p_mul, p_K h, p]
theorem p_L {k} (h : k ∈ S.K) (x) : p S (k * x) = S.adp k *ᵥ p S x := by rw [p_mul, S.act_K k h _ (p_mem S x)]
theorem p_fib {x y} (h : p S x = p S y) : x⁻¹ * y ∈ S.K := S.stab _ (by
  change p S _ = 0
  rw [p_mul, ← h, ← p_mul, inv_mul_cancel, p_K S.K.one_mem])
variable (S) in
theorem ell : ∃ ℓ : A →L[ℝ] (ι → ℝ), ∀ i, ℓ (S.Y i).1 = Pi.single i 1 := by
  obtain ⟨L, h⟩ := (smooth_p S 1).lin
  refine ⟨L, fun i => ?_⟩
  have := h.hd (RightTranslationFlow S (S.Y i))
  simp only [RF_gamma_eq_mul_ex, one_mul, map_one, RF_v_eq_mul] at this
  exact this.unique (S.act_Y i)
theorem Y_inj {a b : ι → ℝ} (h : ∑ i, a i • (S.Y i).1 = ∑ i, b i • (S.Y i).1) : a = b := by
  obtain ⟨ℓ, hl⟩ := ell S
  have : ∀ a : ι → ℝ, ℓ (∑ i, a i • (S.Y i).1) = a := fun a => by
    ext j; simp [hl, Pi.single_apply, Finset.sum_apply]
  rw [← this a, h, this]
theorem conj_Y_eq_sum_adp {k} (h : k ∈ S.K) (j) : S.r k * (S.Y j).1 * S.r k⁻¹ = ∑ i, S.adp k i j • (S.Y i).1 := by
  rw [S.adjointNoncompactEq k h, mul_assoc, S.toLG.rr', mul_one]
theorem adjointMatrix_mul₃ {k k'} (h : k ∈ S.K) (h' : k' ∈ S.K) : S.adp (k * k') = S.adp k * S.adp k' := by
  ext i j
  have : ∑ i, S.adp (k * k') i j • (S.Y i).1 = ∑ i, (S.adp k * S.adp k') i j • (S.Y i).1 := by
    have e : S.r (k * k') * (S.Y j).1 * S.r (k * k')⁻¹ = S.r k * (S.r k' * (S.Y j).1 * S.r k'⁻¹) * S.r k⁻¹ := by
      simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
    rw [← conj_Y_eq_sum_adp (S.K.mul_mem h h'), e, conj_Y_eq_sum_adp h']
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, conj_Y_eq_sum_adp h, mul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [mul_comm]
  exact congrFun (Y_inj this) i
theorem adjointMatrix_one₂ : S.adp 1 = 1 := by
  ext i j
  have : ∑ i, S.adp 1 i j • (S.Y i).1 = ∑ i, (1 : Matrix ι ι ℝ) i j • (S.Y i).1 := by
    rw [← conj_Y_eq_sum_adp S.K.one_mem]; simp [one_apply]
  exact congrFun (Y_inj this) i
theorem adp_mul_adp_inv {k} (h : k ∈ S.K) : S.adp k * S.adp k⁻¹ = 1 := by rw [← adjointMatrix_mul₃ h (S.K.inv_mem h), mul_inv_cancel, adjointMatrix_one₂]
theorem adjointMatrix_inv_eq_transpose {k} (h : k ∈ S.K) : S.adp k⁻¹ = (S.adp k)ᵀ := by
  rw [← mul_one (S.adp k)ᵀ, ← adp_mul_adp_inv h, ← mul_assoc, S.adjointP_orthogonal k h, one_mul]
theorem adp_mulVec_dotProduct_self {k} (h : k ∈ S.K) (y : ι → ℝ) : (S.adp k *ᵥ y) ⬝ᵥ (S.adp k *ᵥ y) = y ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, S.adjointP_orthogonal k h, one_mulVec]
theorem hasDerivAt_adp_ex_inv (a) : HasDerivAt (fun t => S.adp (S.ex (S.X a) t)⁻¹) (-S.c a) 0 := by
  obtain ⟨ℓ, hl⟩ := ell S
  have l : ∀ (a : ι → ℝ), ℓ (∑ i, a i • (S.Y i).1) = a := fun a => by
    ext j; simp [hl, Pi.single_apply, Finset.sum_apply]
  refine hasDerivAt_matrix_of_apply fun i j => ?_
  have h1 := ((S.toLG.ex_d (-S.X a) 0).mul_const (S.Y j).1).fun_mul (S.toLG.ex_d (S.X a) 0)
  have h2 := hasDerivAt_pi.1 (ℓ.hasFDerivAt.comp_hasDerivAt _ h1) i
  simp only [LG.ex_neg, LG.ex_zero, inv_one, map_one, one_mul, mul_one, Function.comp] at h2
  refine hasDerivAt_congr_of_eq h2 (fun t => ?_) ?_
  · have := conj_Y_eq_sum_adp (S.K.inv_mem (S.exK a t)) j
    rw [inv_inv] at this
    rw [this, l]
  · have : (-S.X a).1 * (S.Y j).1 + (S.Y j).1 * (S.X a).1 = ∑ i, (-S.c a i j) • (S.Y i).1 := by
      simp only [neg_smul, Finset.sum_neg_distrib, ← S.brXY]; simp [add_comm, sub_eq_add_neg]
    rw [this, l]; rfl
theorem bianchi (i j m l) : ∑ a, S.c a i j * S.c a l m + ∑ a, S.c a j m * S.c a l i + ∑ a, S.c a m i * S.c a l j = 0 := by
  have e : ∀ i j m, ((S.Y i).1 * (S.Y j).1 - (S.Y j).1 * (S.Y i).1) * (S.Y m).1 -
      (S.Y m).1 * ((S.Y i).1 * (S.Y j).1 - (S.Y j).1 * (S.Y i).1) = ∑ l, (∑ a, S.c a i j * S.c a l m) • (S.Y l).1 := by
    intro i j m
    simp only [S.brYY, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, S.brXY, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have : ∑ l, (∑ a, S.c a i j * S.c a l m + ∑ a, S.c a j m * S.c a l i + ∑ a, S.c a m i * S.c a l j) • (S.Y l).1 =
      ∑ l, (0 : ℝ) • (S.Y l).1 := by
    simp only [add_smul, Finset.sum_add_distrib, ← e, zero_smul, Finset.sum_const_zero]; noncomm_ring
  exact congrFun (Y_inj this) l
variable {f : G → E} {x : G}
theorem hasDerivAt_conj_exp_right (h : IsSmoothAtVia S.r f x) {k} (hk : k ∈ S.K) (j) :
    HasDerivAt (fun t => f (x * k * S.ex (S.Y j) t * k⁻¹)) (∑ i, S.adp k i j • RightBasisDerivative S i f x) 0 := by
  obtain ⟨L, h⟩ := h.lin
  have := h (fun t => x * k * S.ex (S.Y j) t * k⁻¹) 0 _
    ((continuous_const.mul (S.toLG.ex_cont _)).mul continuous_const).continuousAt (by simp [LG.ex_zero])
    (by simpa only [map_mul] using ((S.toLG.ex_d (S.Y j) 0).const_mul (S.r x * S.r k)).mul_const (S.r k⁻¹))
  refine hasDerivAt_congr_of_eq this (fun _ => rfl) ?_
  simp only [h.D, RF_v_eq_mul, LG.ex_zero, map_one, one_mul, mul_assoc]
  rw [← mul_assoc (S.r k), conj_Y_eq_sum_adp hk]; simp [Finset.mul_sum]
theorem hasDerivAt_conj_exp_left (h : IsSmoothAtVia S.r f x) {k} (hk : k ∈ S.K) (j) :
    HasDerivAt (fun t => f (k⁻¹ * (S.ex (S.Y j) t * (k * x)))) (∑ i, S.adp k⁻¹ i j • DL S i f x) 0 := by
  obtain ⟨L, h⟩ := h.lin
  have := h (fun t => k⁻¹ * (S.ex (S.Y j) t * (k * x))) 0 _
    (continuous_const.mul ((S.toLG.ex_cont _).mul continuous_const)).continuousAt (by simp [LG.ex_zero])
    (by simpa only [map_mul] using ((S.toLG.ex_d (S.Y j) 0).mul_const (S.r k * S.r x)).const_mul (S.r k⁻¹))
  refine hasDerivAt_congr_of_eq this (fun _ => rfl) ?_
  have e := conj_Y_eq_sum_adp (S.K.inv_mem hk) j
  rw [inv_inv] at e
  simp only [h.D, LF_v_eq_mul, LG.ex_zero, map_one, one_mul, ← mul_assoc, e]
  simp [Finset.sum_mul]
theorem D_symm (h : IsSmoothAtVia S.r f x) (hK : ∀ k ∈ S.K, ∀ y, f (y * k) = f y) (i j) :
    RightBasisDerivative S i (RightBasisDerivative S j f) x = RightBasisDerivative S j (RightBasisDerivative S i f) x := by
  obtain ⟨L, h1, h2⟩ := h.exists_lin_flow_commutator_eq (rc S).continuousAt
  rw [← sub_eq_zero, h2]
  have : ∀ a, L (S.r x * (S.X a).1) = 0 := fun a => by
    have := h1.hd (RightTranslationFlow S (S.X a))
    simp only [RF_gamma_eq_mul_ex, hK _ (S.exK _ _)] at this
    exact this.unique (hasDerivAt_const _ _)
  simp [mul_assoc, ← mul_sub, S.brYY, Finset.mul_sum, this]
theorem D_comm (h : IsSmoothAtVia S.r f x) (i j) : RightBasisDerivative S i (DL S j f) x = DL S j (RightBasisDerivative S i f) x := by
  obtain ⟨L, h1, h2⟩ := h.exists_lin_flow_commutator_eq (rc S).continuousAt
  rw [← sub_eq_zero, h2]; simp [mul_assoc]
theorem DL_commutator (h : IsSmoothAtVia S.r f x) (i j) :
    DL S j (DL S i f) x - DL S i (DL S j f) x = ∑ a, S.c a i j • (LF S (S.X a)).D f x := by
  obtain ⟨L, h1, h2⟩ := h.exists_lin_flow_commutator_eq (rc S).continuousAt
  simp [h2, h1.D, ← mul_assoc, ← sub_mul, S.brYY, Finset.sum_mul]
def Dm (S : Sym G A ι κ) (q : G → ι → ℝ) (x : G) : Matrix ι ι ℝ := of fun j => RightBasisDerivative S j q x
theorem smooth_Dm {q : G → ι → ℝ} (h : IsSmoothAtVia S.r q x) : IsSmoothAtVia S.r (Dm S q) x :=
  IsSmoothAtVia.mat fun j l => (h.D (rc S).continuousAt _).app l
theorem hasDerivAt_Dm {q : G → ι → ℝ} (h : IsSmoothAtVia S.r q x) (i) : HasDerivAt (fun t => Dm S q (x * S.ex (S.Y i) t))
    (of fun j => RightBasisDerivative S i (RightBasisDerivative S j q) x) 0 :=
  hasDerivAt_matrix_of_apply fun j l => hasDerivAt_pi.1 ((h.D (rc S).continuousAt (RightTranslationFlow S (S.Y j))).hd (RightTranslationFlow S (S.Y i))) l
theorem Dm_mul_right_of_mem_K {k} (hk : k ∈ S.K) (x) : Dm S (p S) (x * k) = S.adp k⁻¹ * Dm S (p S) x := by
  ext j l
  have := hasDerivAt_conj_exp_right (smooth_p S x) hk j
  simp only [p_R (S.K.inv_mem hk)] at this
  simp [Dm, Fl.D, this.deriv, adjointMatrix_inv_eq_transpose hk, mul_apply, Finset.sum_apply]
theorem Dm_mul_left_of_mem_K {k} (hk : k ∈ S.K) (x) : Dm S (p S) (k * x) = Dm S (p S) x * S.adp k⁻¹ := by
  ext j l
  have := (LinearMap.toContinuousLinearMap (S.adp k).mulVecLin).hasFDerivAt.comp_hasDerivAt _
    ((smooth_p S x).hd (RightTranslationFlow S (S.Y j)))
  have e : RightBasisDerivative S j (p S) (k * x) = S.adp k *ᵥ RightBasisDerivative S j (p S) x := by
    refine HasDerivAt.deriv ?_
    simp only [RF_gamma_eq_mul_ex, mul_assoc, p_L hk]; exact this
  simp [Dm, e, adjointMatrix_inv_eq_transpose hk, mul_apply, mulVec, dotProduct, mul_comm]
theorem rightDerivativeMatrix_one : Dm S (p S) 1 = 1 := by
  ext j l
  have : RightBasisDerivative S j (p S) 1 = Pi.single j 1 := by
    refine HasDerivAt.deriv ?_
    simp only [RF_gamma_eq_mul_ex, one_mul]; exact S.act_Y j
  simp [Dm, this, Pi.single_apply, one_apply, eq_comm]
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
section par
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
theorem hasFDerivAt_integral_unitInterval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Θ : A × ℝ → F} {Θ'} (h1 : Continuous Θ')
    (h2 : ∀ p, HasFDerivAt Θ (Θ' p) p) (a) : HasFDerivAt (fun a => ∫ h in Icc (0 : ℝ) 1, Θ (a, h))
      (∫ h in Icc (0 : ℝ) 1, (Θ' (a, h)).comp (ContinuousLinearMap.inl ℝ A ℝ)) a := by
  have h3 : Continuous fun p => (Θ' p).comp (ContinuousLinearMap.inl ℝ A ℝ) := h1.clm_comp continuous_const
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall a 1).prod hK).exists_bound_of_continuousOn h3.continuousOn
  have c0 : Continuous Θ := continuous_iff_continuousAt.2 fun p => (h2 p).continuousAt
  have c1 : ∀ b, Continuous fun h => Θ (b, h) := fun b => by fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.closedBall a 1) (bound := fun _ => B)
    (F' := fun b h => (Θ' (b, h)).comp (ContinuousLinearMap.inl ℝ A ℝ))
    (Metric.closedBall_mem_nhds a one_pos) (.of_forall fun b => (c1 b).aestronglyMeasurable)
    ((c1 a).continuousOn.integrableOn_compact hK)
    (h3.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_ (integrable_const B)
    (.of_forall fun h b _ => (h2 (b, h)).comp b (hasFDerivAt_prodMk_left b h))
  filter_upwards [ae_restrict_mem hK.measurableSet] with h hh b hb using hB (b, h) ⟨hb, hh⟩
theorem contDiff_integral_unitInterval (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (Θ : A × ℝ → F), ContDiff ℝ n Θ →
      ContDiff ℝ n fun a => ∫ h in Icc (0 : ℝ) 1, Θ (a, h) := by
  induction n with
  | zero =>
    intro F _ _ Θ hΘ
    exact contDiff_zero.2 (continuous_parametric_integral_of_continuous (f := fun a h => Θ (a, h))
      hΘ.continuous isCompact_Icc)
  | succ n ih =>
    intro F _ _ Θ hΘ
    push_cast at hΘ ⊢
    obtain ⟨Θ', h1, h2⟩ := contDiff_succ_iff_hasFDerivAt.1 hΘ
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih _ _ (h1.clm_comp contDiff_const), hasFDerivAt_integral_unitInterval h1.continuous h2⟩
end par
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem contDiff_dotProduct_self : ContDiff ℝ (⊤ : ℕ∞) fun y : ι → ℝ => y ⬝ᵥ y := by unfold dotProduct; fun_prop
theorem dot_smul {y : ι → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t • y) ⬝ᵥ (t • y) ≤ y ⬝ᵥ y := by
  have : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  exact mul_le_of_le_one_left this (mul_le_one₀ ht.2 ht.1 ht.2)
theorem norm_dot (y : ι → ℝ) : ‖y‖ ≤ √(y ⬝ᵥ y) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
  Real.abs_le_sqrt (by rw [sq]; exact Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i))
theorem ball_of {P : (ι → ℝ) → Prop} (h : ∀ᶠ y in 𝓝 0, P y) : ∃ a > 0, ∀ y, y ⬝ᵥ y ≤ a → P y := by
  obtain ⟨ε, e0, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  exact ⟨ε ^ 2, by positivity, fun y hy => h (by
    simpa using (norm_dot y).trans (Real.sqrt_le_iff.2 ⟨e0.le, hy⟩))⟩
theorem ball_cpt (a : ℝ) : IsCompact {y : ι → ℝ | y ⬝ᵥ y ≤ a} :=
  (isCompact_closedBall 0 √a).of_isClosed_subset (isClosed_le contDiff_dotProduct_self.continuous continuous_const) fun y hy => by
    simpa using (norm_dot y).trans (Real.sqrt_le_sqrt hy)
theorem bump {b m : ℝ} (h : b < m) : ∃ χ : (ι → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y, y ⬝ᵥ y ≤ b → χ y = 1) ∧ ∀ y, m ≤ y ⬝ᵥ y → χ y = 0 := by
  have := sub_pos.2 h
  refine ⟨fun y => Real.smoothTransition ((m - y ⬝ᵥ y) / (m - b)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_dotProduct_self).div_const _),
    fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hy => Real.smoothTransition.one_of_one_le ((one_le_div this).2 (by linarith)),
    fun y hy => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le)⟩
theorem exists_contDiff_extension_of_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : (ι → ℝ) → E} {a b : ℝ} (h : b < a)
    (hα : ∀ y, y ⬝ᵥ y < a → ContDiffAt ℝ (⊤ : ℕ∞) α y) :
    ∃ β : (ι → ℝ) → E, ContDiff ℝ (⊤ : ℕ∞) β ∧ ∀ y, y ⬝ᵥ y < b → β y = α y := by
  obtain ⟨χ, h1, -, h2, h3⟩ := bump (ι := ι) (b := b) (m := (a + b) / 2) (by linarith)
  refine ⟨fun y => χ y • α y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => by simp [h2 y hy.le]⟩
  by_cases hy : y ⬝ᵥ y < a
  · exact h1.contDiffAt.smul (hα y hy)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const contDiff_dotProduct_self.continuous).mem_nhds
      (show (a + b) / 2 < y ⬝ᵥ y by linarith)] with z hz using by simp [h3 z hz.le]
def dd : ((ι → ℝ) →L[ℝ] ExteriorAlgebraEndMatrix ι) →L[ℝ] ExteriorAlgebraEndMatrix ι :=
  ∑ l, (ContinuousLinearMap.mul ℝ _ (eps ℝ l)).comp (ContinuousLinearMap.apply ℝ _ (Pi.single l 1))
theorem exteriorDerivSymbol_apply (T : (ι → ℝ) →L[ℝ] ExteriorAlgebraEndMatrix ι) : dd T = ∑ l, eps ℝ l * T (Pi.single l 1) := by
  rw [dd, _root_.sum_apply]; rfl
theorem clm_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : (ι → ℝ) →L[ℝ] E) (v : ι → ℝ) :
    T v = ∑ l, v l • T (Pi.single l 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp
def kap (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) (y : ι → ℝ) : ExteriorAlgebraEndMatrix ι := ∫ t in Icc (0 : ℝ) 1, Lam (t • (1 : Matrix ι ι ℝ)) * io y * α (t • y)
def Th (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) (z : (ι → ℝ) × ℝ) : ExteriorAlgebraEndMatrix ι := Lam (z.2 • (1 : Matrix ι ι ℝ)) * io z.1 * α (z.2 • z.1)
theorem contDiff_io : ContDiff ℝ (⊤ : ℕ∞) (io : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) := by
  unfold io; exact ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).smul contDiff_const
theorem contDiff_poincareHomotopyIntegrand {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ (⊤ : ℕ∞) α) : ContDiff ℝ (⊤ : ℕ∞) (Th α) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : (ι → ℝ) × ℝ => Lam (z.2 • (1 : Matrix ι ι ℝ)) :=
    contDiff_Lam₂.comp (f := fun z : (ι → ℝ) × ℝ => z.2 • (1 : Matrix ι ι ℝ)) (contDiff_snd.smul contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun z : (ι → ℝ) × ℝ => io z.1 := contDiff_io.fst'
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun z : (ι → ℝ) × ℝ => α (z.2 • z.1) :=
    h.comp (f := fun z : (ι → ℝ) × ℝ => z.2 • z.1) (contDiff_snd.smul contDiff_fst)
  exact (h1.mul h2).mul h3
theorem Th_d {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ (⊤ : ℕ∞) α) (y v t) : fderiv ℝ (Th α) (y, t) (v, 0) =
    Lam (t • (1 : Matrix ι ι ℝ)) * io v * α (t • y) + Lam (t • (1 : Matrix ι ι ℝ)) * io y * fderiv ℝ α (t • y) (t • v) := by
  have l : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have h5 := ((contDiff_poincareHomotopyIntegrand h).differentiable (by simp) (y, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (l.prodMk (hasDerivAt_const _ t)) (by simp)
  have h6 := ((ioL.hasFDerivAt.comp_hasDerivAt 0 l).const_mul (Lam (t • (1 : Matrix ι ι ℝ)))).fun_mul
    ((h.differentiable (by simp) (t • y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (l.fun_const_smul t) (by simp))
  simp only [Function.comp_def, ioL_apply, Th, zero_smul, add_zero] at h5 h6
  exact h5.unique h6
theorem exteriorDeriv_homotopyIntegrand_eq_deriv {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ (⊤ : ℕ∞) α) (y t) (hy : dd (fderiv ℝ α (t • y)) = 0) :
    dd ((fderiv ℝ (Th α) (y, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) =
      deriv (fun t : ℝ => Lam (t • (1 : Matrix ι ι ℝ)) * α (t • y)) t := by
  have h3 := (hasDerivAt_Lam₂ ((hasDerivAt_id' t).smul_const (1 : Matrix ι ι ℝ))).fun_mul
    ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const y))
  simp only [one_smul, Function.comp] at h3
  have h4 := cartan (t • (1 : Matrix ι ι ℝ)) 1 0 (by simp) y (α (t • y)) (fun l => fderiv ℝ α (t • y) (Pi.single l 1)) 0
  rw [← exteriorDerivSymbol_apply, hy, ← clm_basis] at h4
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h4
  rw [h3.deriv, ← h4, exteriorDerivSymbol_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (1 : Matrix ι ι ℝ) j = Pi.single j 1 := by ext l; simp [one_apply, Pi.single_apply, eq_comm]
  have e' : (t • (1 : Matrix ι ι ℝ)) j = t • Pi.single j (1 : ℝ) := by rw [← e]; rfl
  have e0 : dL (t • (1 : Matrix ι ι ℝ)) 0 = 0 := by simp [dL, io]
  rw [← clm_basis, e, e', e0, zero_mul, zero_add, ← Th_d h]; rfl
theorem kap_glob {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ (⊤ : ℕ∞) α) : ContDiff ℝ (⊤ : ℕ∞) (kap α) ∧
    ∀ y, (∀ t ∈ Icc (0 : ℝ) 1, dd (fderiv ℝ α (t • y)) = 0) → dd (fderiv ℝ (kap α) y) = α y - Lam 0 * α 0 := by
  have c := contDiff_poincareHomotopyIntegrand h
  have ek : kap α = fun a => ∫ t in Icc (0 : ℝ) 1, Th α (a, t) := rfl
  refine ⟨ek ▸ contDiff_infty.2 fun n => contDiff_integral_unitInterval n _ _ (c.of_le (by norm_cast; exact le_top)), fun y hy => ?_⟩
  have c' := c.continuous_fderiv (by simp)
  have h1 := (hasFDerivAt_integral_unitInterval c' (fun z => (c.differentiable (by simp) z).hasFDerivAt) y).fderiv
  have cW : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Lam (t • (1 : Matrix ι ι ℝ)) * α (t • y) :=
    (contDiff_Lam₂.comp (f := fun t : ℝ => t • (1 : Matrix ι ι ℝ)) (contDiff_id.smul contDiff_const)).mul
      (h.comp (f := fun t : ℝ => t • y) (contDiff_id.smul contDiff_const))
  have h2 := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := 1) (fun t _ => cW.differentiable (by simp) t)
    ((cW.continuous_deriv (by simp)).intervalIntegrable _ _)
  simp only [one_smul, zero_smul, Lam_one, one_mul] at h2
  have i : IntegrableOn (fun t : ℝ => (fderiv ℝ (Th α) (y, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) (Icc 0 1) :=
    ((c'.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [ek, h1, ← dd.integral_comp_comm i, ← h2,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => exteriorDeriv_homotopyIntegrand_eq_deriv h y t (hy t ht)
theorem ball_smul {y : ι → ℝ} {t a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : y ⬝ᵥ y < a) : (t • y) ⬝ᵥ (t • y) < a :=
  (dot_smul ht).trans_lt h
theorem ball_nhds {y : ι → ℝ} {a : ℝ} (h : y ⬝ᵥ y < a) : ∀ᶠ z in 𝓝 y, z ⬝ᵥ z < a :=
  (isOpen_lt contDiff_dotProduct_self.continuous continuous_const).mem_nhds h
theorem poincare_lemma_ball {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {a : ℝ} (h : ∀ y, y ⬝ᵥ y < a → ContDiffAt ℝ (⊤ : ℕ∞) α y)
    (hd : ∀ y, y ⬝ᵥ y < a → dd (fderiv ℝ α y) = 0) (y) (hy : y ⬝ᵥ y < a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (kap α) y ∧ dd (fderiv ℝ (kap α) y) = α y - Lam 0 * α 0 := by
  obtain ⟨b, h1, h2⟩ := exists_between hy
  obtain ⟨β, c, e⟩ := exists_contDiff_extension_of_ball h2 h
  obtain ⟨h3, h4⟩ := kap_glob c
  have : kap α =ᶠ[𝓝 y] kap β := (ball_nhds h1).mono fun z hz =>
    setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [e _ (ball_smul ht hz)]
  refine ⟨h3.contDiffAt.congr_of_eventuallyEq this, ?_⟩
  rw [this.fderiv_eq, h4 y fun t ht => ?_, e y h1, e 0 (by simpa using ball_smul (t := 0) (by simp) h1)]
  rw [EventuallyEq.fderiv_eq ((ball_nhds (ball_smul ht h1)).mono e), hd _ (ball_smul ht hy)]
theorem Lam_transpose_mul_io {u : Matrix ι ι ℝ} (y : ι → ℝ) : Lam uᵀ * io (u *ᵥ y) = io y * Lam uᵀ := by
  apply transpose_injective
  simp only [io, transpose_mul, transpose_sum, transpose_smul, transpose_transpose, Lam_transpose, Finset.mul_sum,
    mul_smul_comm, Lam_eps, Finset.sum_mul, smul_mul_assoc, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]; simp only [mul_comm]
theorem kap_eq {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {a : ℝ} (h : ∀ y, y ⬝ᵥ y < a → ContDiffAt ℝ (⊤ : ℕ∞) α y) {u : Matrix ι ι ℝ}
    (hu : ∀ y, (u *ᵥ y) ⬝ᵥ (u *ᵥ y) = y ⬝ᵥ y) {c : ExteriorAlgebraEndMatrix ι} (e : ∀ y, y ⬝ᵥ y < a → Lam uᵀ * α (u *ᵥ y) = α y * c) (y)
    (hy : y ⬝ᵥ y < a) : Lam uᵀ * kap α (u *ᵥ y) = kap α y * c := by
  have i : ∀ y, y ⬝ᵥ y < a → IntegrableOn (fun t : ℝ => Lam (t • (1 : Matrix ι ι ℝ)) * io y * α (t • y)) (Icc 0 1) :=
    fun y hy => ContinuousOn.integrableOn_compact isCompact_Icc fun t ht => (ContinuousAt.mul
      ((contDiff_Lam₂.continuous.comp (by fun_prop)).mul continuous_const).continuousAt
      ((h _ (ball_smul ht hy)).continuousAt.comp (f := fun t : ℝ => t • y) (by fun_prop))).continuousWithinAt
  rw [kap, kap, ← integral_const_mul_of_integrable (i _ (by rwa [hu])), ← integral_mul_const_of_integrable (i _ hy)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have : Lam uᵀ * Lam (t • (1 : Matrix ι ι ℝ)) = Lam (t • (1 : Matrix ι ι ℝ)) * Lam uᵀ := by simp [← Lam_mul]
  rw [← mul_assoc, ← mul_assoc, this, mul_assoc (Lam _), Lam_transpose_mul_io, ← mulVec_smul, mul_assoc, mul_assoc,
    e _ (ball_smul ht hy)]; simp only [mul_assoc]
def RowsVanishFromDegree (n : ℕ) (M : ExteriorAlgebraEndMatrix ι) : Prop := ∀ P Q, n ≤ P.card → M P Q = 0
theorem RowsVanishFromDegree.lam {n} {M : ExteriorAlgebraEndMatrix ι} (h : RowsVanishFromDegree n M) (a) : RowsVanishFromDegree n (Lam a * M) := fun P Q hP => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases e : P.card = T.card
  · rw [h T Q (e ▸ hP), mul_zero]
  · rw [Lam_deg a P T e, zero_mul]
theorem RowsVanishFromDegree.io {n} {M : ExteriorAlgebraEndMatrix ι} (h : RowsVanishFromDegree (n + 1) M) (q) : RowsVanishFromDegree n (io q * M) := fun P Q hP => by
  simp only [mul_apply, EulerPoincareKernelHomotopy.io, Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply, transpose_apply]
  refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases e : eps ℝ l T P = 0
  · simp [e]
  · rw [h T Q (by rw [eps_deg l T P e]; omega), mul_zero]
theorem kap_rw {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {a : ℝ} {n} (h : ∀ y, y ⬝ᵥ y < a → RowsVanishFromDegree (n + 1) (α y)) (y) (hy : y ⬝ᵥ y < a) :
    RowsVanishFromDegree n (kap α y) := fun P Q hP => by
  by_cases i : IntegrableOn (fun t : ℝ => Lam (t • (1 : Matrix ι ι ℝ)) * io y * α (t • y)) (Icc 0 1)
  · refine ((ent P Q).integral_comp_comm i).symm.trans (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
    rw [mul_assoc]; exact (((h _ (ball_smul ht hy)).io y).lam _) P Q hP
  · rw [kap, integral_undef i]; rfl
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)

structure Sec where
  a : ℝ
  a0 : 0 < a
  σ : (ι → ℝ) → G
  σ0 : σ 0 = 1
  sub : ∀ y, y ⬝ᵥ y ≤ a → y ∈ S.U
  cont : ∀ y, y ⬝ᵥ y < a → ContinuousAt σ y
  cd : ∀ y, y ⬝ᵥ y < a → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => S.r (σ y)) y
  contDiffAt_section_inv : ∀ y, y ⬝ᵥ y < a → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => S.r (σ y)⁻¹) y
  pσ : ∀ y, y ⬝ᵥ y < a → p S (σ y) = y
  det : ∀ y, y ⬝ᵥ y < a → IsUnit (Dm S (p S) (σ y)).det
theorem sec : Nonempty (Sec S) := by
  let z : (ι → ℝ) → S.g := fun s => ∑ i, s i • S.Y i
  have hz : ContDiff ℝ ⊤ fun s => (z s).1 := by
    simp only [z, Submodule.coe_sum, Submodule.coe_smul]; fun_prop
  have ex : ContDiff ℝ ⊤ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have c1 : ContDiff ℝ ⊤ fun s => S.r (S.ex (z s) 1) := by
    simp only [S.r_ex, one_smul]; exact ex.comp hz
  have c2 : ContDiff ℝ ⊤ fun s => S.r (S.ex (z s) 1)⁻¹ := by
    simp only [← LG.ex_neg, S.r_ex, one_smul]; exact ex.comp hz.neg
  have c3 : Continuous fun s => S.ex (z s) 1 := S.emb.continuous_iff.2 c1.continuous
  have z0 : S.ex (z 0) 1 = 1 := by simp [z, LG.ex_z]
  let e : (ι → ℝ) → ι → ℝ := fun s => p S (S.ex (z s) 1)
  have e0 : e 0 = 0 := by simp only [e, z0, p_K S.K.one_mem]
  have ce : ContDiffAt ℝ ⊤ e 0 := (S.actionSmooth _ 0 S.U_zero).comp 0 (f := fun s => (S.r (S.ex (z s) 1), (0 : ι → ℝ)))
    (c1.contDiffAt.prodMk contDiffAt_const)
  have de : HasFDerivAt e (ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 := by
    have d := (ce.differentiableAt (by simp)).hasFDerivAt
    refine d.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have : ∀ i, fderiv ℝ e 0 (Pi.single i 1) = Pi.single i 1 := fun i => by
      have l : HasDerivAt (fun t : ℝ => t • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : ι → ℝ)
      refine (d.comp_hasDerivAt_of_eq 0 l (by simp)).unique (hasDerivAt_congr_of_eq (S.act_Y i) (fun t => ?_) rfl)
      simp [e, p, S.r_ex, z, Pi.single_apply]
    rw [clm_basis]; simp only [this]; exact (pi_eq_sum_univ' v).symm
  let s := ce.localInverse de (by simp)
  have s0 : s 0 = 0 := by simpa only [e0] using ce.localInverse_apply_image de (by simp)
  have s1 : ContDiffAt ℝ ⊤ s 0 := by simpa only [e0] using ce.to_localInverse de (by simp)
  have s2 : ∀ᶠ y in 𝓝 0, e (s y) = y := by
    have := (ce.hasStrictFDerivAt' de (by simp)).eventually_right_inverse
    rwa [e0] at this
  have s3 : ∀ᶠ y in 𝓝 0, (Dm S (p S) (S.ex (z (s y)) 1)).det ≠ 0 := by
    have : Continuous fun x => (Dm S (p S) x).det := Continuous.matrix_det
      (continuous_iff_continuousAt.2 fun x => (smooth_Dm (smooth_p S x)).cont (rc S).continuousAt)
    exact ((this.comp c3).continuousAt.comp s1.continuousAt).eventually_ne (by simp [s0, z0, rightDerivativeMatrix_one])
  obtain ⟨a, a0, h⟩ := ball_of ((s1.eventually (by simp)).and (s2.and (s3.and (S.U_open.mem_nhds S.U_zero))))
  exact ⟨⟨a, a0, fun y => S.ex (z (s y)) 1, by rw [s0, z0], fun y hy => (h y hy).2.2.2,
    fun y hy => c3.continuousAt.comp (h y hy.le).1.continuousAt,
    fun y hy => (c1.contDiffAt.comp y (h y hy.le).1).of_le le_top,
    fun y hy => (c2.contDiffAt.comp y (h y hy.le).1).of_le le_top,
    fun y hy => (h y hy.le).2.1, fun y hy => (h y hy.le).2.2.1.isUnit⟩⟩
variable {S} (T : Sec S)
def Sec.N (y : ι → ℝ) : Matrix ι ι ℝ := (Dm S (p S) (T.σ y))⁻¹
def Sec.V : Set G := {x | p S x ⬝ᵥ p S x < T.a}
theorem Sec.V_nhds {x} (h : x ∈ T.V) : ∀ᶠ y in 𝓝 x, y ∈ T.V :=
  (isOpen_lt (contDiff_dotProduct_self.continuous.comp (p_cont S)) continuous_const).mem_nhds h
theorem Sec.V_R {x k} (h : x ∈ T.V) (hk : k ∈ S.K) : x * k ∈ T.V := by simpa only [Sec.V, mem_setOf, p_R hk] using h
theorem Sec.V_L {x k} (h : x ∈ T.V) (hk : k ∈ S.K) : k * x ∈ T.V := by
  simpa only [Sec.V, mem_setOf, p_L hk, adp_mulVec_dotProduct_self hk] using h
theorem Sec.σV {y} (h : y ⬝ᵥ y < T.a) : T.σ y ∈ T.V := by simpa only [Sec.V, mem_setOf, T.pσ y h] using h
theorem Sec.one : 1 ∈ T.V := by simpa [Sec.V, p_K S.K.one_mem] using T.a0
theorem Sec.sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} {y} (h : y ⬝ᵥ y < T.a)
    (hf : IsSmoothAtVia S.r f (T.σ y)) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f (T.σ y)) y :=
  (hf.comp' (ρ := id) (T.cont y h) ⟨_, T.cd y h, .of_forall fun _ => rfl⟩).cda
theorem Sec.contDiffAt_N {y} (h : y ⬝ᵥ y < T.a) : ContDiffAt ℝ (⊤ : ℕ∞) T.N y := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).2 (T.det y h)
  have : T.N = fun y => Ring.inverse (Dm S (p S) (T.σ y)) := funext fun y => nonsing_inv_eq_ringInverse _
  rw [this]
  exact ContDiffAt.comp y (g := Ring.inverse) (hu ▸ contDiffAt_ringInverse ℝ u) (T.sm h (smooth_Dm (smooth_p S _)))
theorem Sec.N0 : T.N 0 = 1 := by simp [Sec.N, T.σ0, rightDerivativeMatrix_one]
theorem Sec.exterior_frame_mul_exterior_jacobian {y} (h : y ⬝ᵥ y < T.a) : Lam (T.N y) * Lam (Dm S (p S) (T.σ y)) = 1 := by
  rw [← Lam_mul, Sec.N, nonsing_inv_mul _ (T.det y h), Lam_one]
theorem Sec.exists_section_mul_compact_jacobian_eq {x} (h : x ∈ T.V) : ∃ k ∈ S.K, x = T.σ (p S x) * k ∧ Dm S (p S) x * T.N (p S x) = S.adp k⁻¹ := by
  have hk := p_fib (T.pσ _ h)
  refine ⟨_, hk, by simp, ?_⟩
  have := Dm_mul_right_of_mem_K hk (T.σ (p S x))
  rw [mul_inv_cancel_left] at this
  rw [this, mul_assoc, Sec.N, mul_nonsing_inv _ (T.det _ h), mul_one]
def dG (S : Sym G A ι κ) (C : G → ExteriorAlgebraEndMatrix ι) (x : G) : ExteriorAlgebraEndMatrix ι := ∑ j, eps ℝ j * RightBasisDerivative S j C x
theorem dG_pullback {γ : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {x} (h : DifferentiableAt ℝ γ (p S x)) :
    dG S (fun x => Lam (Dm S (p S) x) * γ (p S x)) x = Lam (Dm S (p S) x) * dd (fderiv ℝ γ (p S x)) := by
  have : ∀ j, RightBasisDerivative S j (fun x => Lam (Dm S (p S) x) * γ (p S x)) x =
      dL (Dm S (p S) x) (of fun i => RightBasisDerivative S j (RightBasisDerivative S i (p S)) x) * γ (p S x) +
      Lam (Dm S (p S) x) * ∑ l, Dm S (p S) x j l • fderiv ℝ γ (p S x) (Pi.single l 1) := fun j => by
    have := (hasDerivAt_Lam₂ (hasDerivAt_Dm (smooth_p S x) j)).fun_mul (h.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((smooth_p S x).hd (RightTranslationFlow S (S.Y j))) (by simp [LG.ex_zero]))
    simp only [LG.ex_zero, mul_one, Function.comp, RF_gamma_eq_mul_ex] at this
    rw [← clm_basis]
    exact this.deriv
  simp only [dG, this, mul_add, Finset.sum_add_distrib, sum_eps_Lam]
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [sum_eps_mul_dL_eq_zero _ (fun j => of fun i => RightBasisDerivative S j (RightBasisDerivative S i (p S)) x) fun j i l => congrFun (D_symm (smooth_p S x) (fun k hk y => p_R hk y) j i) l, exteriorDerivSymbol_apply]; simp
def Sec.fm (C : G → ExteriorAlgebraEndMatrix ι) (y : ι → ℝ) : ExteriorAlgebraEndMatrix ι := Lam (T.N y) * C (T.σ y)
variable {C : G → ExteriorAlgebraEndMatrix ι}
theorem Sec.contDiffAt_fm {y} (h : y ⬝ᵥ y < T.a) (hC : IsSmoothAtVia S.r C (T.σ y)) : ContDiffAt ℝ (⊤ : ℕ∞) (T.fm C) y :=
  (contDiff_Lam₂.contDiffAt.comp y (T.contDiffAt_N h)).mul (T.sm h hC)
theorem Sec.eq_Lam_mul_fm_of_equivariant (e : ∀ x ∈ T.V, ∀ k ∈ S.K, C (x * k) = Lam (S.adp k⁻¹) * C x) {x} (h : x ∈ T.V) :
    C x = Lam (Dm S (p S) x) * T.fm C (p S x) := by
  obtain ⟨k, hk, h1, h2⟩ := T.exists_section_mul_compact_jacobian_eq h
  rw [Sec.fm, ← mul_assoc, ← Lam_mul, h2, ← e _ (T.σV h) k hk, ← h1]
theorem dG_congr_of_eventually {C' : G → ExteriorAlgebraEndMatrix ι} {x} (e : ∀ᶠ y in 𝓝 x, C y = C' y) : dG S C x = dG S C' x := by
  simp only [dG, Fl.D_congr _ e]
theorem Sec.dd_fderiv_fm (e : ∀ x ∈ T.V, ∀ k ∈ S.K, C (x * k) = Lam (S.adp k⁻¹) * C x) {y} (h : y ⬝ᵥ y < T.a)
    (hC : IsSmoothAtVia S.r C (T.σ y)) : dd (fderiv ℝ (T.fm C) y) = Lam (T.N y) * dG S C (T.σ y) := by
  rw [dG_congr_of_eventually ((T.V_nhds (T.σV h)).mono fun x hx => T.eq_Lam_mul_fm_of_equivariant e hx),
    dG_pullback (by rw [T.pσ y h]; exact (T.contDiffAt_fm h hC).differentiableAt (by simp)), ← mul_assoc, T.exterior_frame_mul_exterior_jacobian h, one_mul, T.pσ y h]
structure Sec.E (C : G → ExteriorAlgebraEndMatrix ι) : Prop where
  sm : ∀ x ∈ T.V, IsSmoothAtVia S.r C x
  R : ∀ x ∈ T.V, ∀ k ∈ S.K, C (x * k) = Lam (S.adp k⁻¹) * C x
  L : ∀ x ∈ T.V, ∀ k ∈ S.K, C (k * x) = C x * Lam (S.adp k⁻¹)
theorem Sec.poincare_lemma_equivariant (h : T.E C) (hd : ∀ x ∈ T.V, dG S C x = 0) {n} (hn : ∀ x ∈ T.V, RowsVanishFromDegree (n + 1) (C x)) :
    ∃ β, T.E β ∧ (∀ x ∈ T.V, RowsVanishFromDegree n (β x)) ∧ ∀ x ∈ T.V, dG S β x = C x - Lam 0 * C 1 := by
  have c := fun y hy => T.contDiffAt_fm hy (h.sm _ (T.σV (y := y) hy))
  have P := EulerPoincareKernelHomotopy.poincare_lemma_ball c fun y hy => by rw [T.dd_fderiv_fm h.R hy (h.sm _ (T.σV hy)), hd _ (T.σV hy), mul_zero]
  refine ⟨fun x => Lam (Dm S (p S) x) * kap (T.fm C) (p S x), ⟨fun x hx => ((smooth_Dm (smooth_p S x)).comp
    contDiff_Lam₂.contDiffAt).mul ((smooth_p S x).comp (P _ hx).1), fun x hx k hk => ?_, fun x hx k hk => ?_⟩,
    fun x hx => (kap_rw (fun y hy => (hn _ (T.σV hy)).lam _) _ hx).lam _, fun x hx => ?_⟩
  · simp only [Dm_mul_right_of_mem_K hk, p_R hk, Lam_mul, mul_assoc]
  · simp only [Dm_mul_left_of_mem_K hk, p_L hk, Lam_mul, mul_assoc]
    congr 1
    rw [adjointMatrix_inv_eq_transpose hk]
    refine kap_eq c (adp_mulVec_dotProduct_self hk) (fun y hy => ?_) _ hx
    have e := T.eq_Lam_mul_fm_of_equivariant h.R (T.V_L (T.σV hy) hk)
    rw [h.L _ (T.σV hy) k hk, Dm_mul_left_of_mem_K hk, p_L hk, T.pσ y hy, Lam_mul, adjointMatrix_inv_eq_transpose hk, mul_assoc] at e
    rw [Sec.fm, Sec.fm, mul_assoc, e, ← mul_assoc (Lam (T.N y)), T.exterior_frame_mul_exterior_jacobian hy, one_mul, Sec.fm]
  · rw [dG_pullback ((P _ hx).1.differentiableAt (by simp)), (P _ hx).2, mul_sub, ← T.eq_Lam_mul_fm_of_equivariant h.R hx, ← mul_assoc, ← Lam_mul]
    simp [Sec.fm, T.N0, T.σ0, Lam_one]
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)

section gen
variable {Z B E E' : Type} [TopologicalSpace Z] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ρ : Z → B} {z : Z}
theorem D_sum (φ : Fl ρ) {f : ι → Z → E} (h : ∀ i, IsSmoothAtVia ρ (f i) z) (L : ι → E →L[ℝ] E') :
    φ.D (fun y => ∑ i, L i (f i y)) z = ∑ i, L i (φ.D (f i) z) :=
  (HasDerivAt.fun_sum fun i _ => (L i).hasFDerivAt.comp_hasDerivAt _ ((h i).hd φ)).deriv
theorem D_clm (φ : Fl ρ) {f : Z → E} (h : IsSmoothAtVia ρ f z) (L : E →L[ℝ] E') : φ.D (fun y => L (f y)) z = L (φ.D f z) :=
  (L.hasFDerivAt.comp_hasDerivAt _ (h.hd φ)).deriv
theorem D_tr (φ : Fl ρ) {f g : Z → ExteriorAlgebraEndMatrix ι} (h : IsSmoothAtVia ρ f z) (h' : IsSmoothAtVia ρ g z) :
    φ.D (fun y => (f y * g y).trace) z = (φ.D f z * g z).trace + (f z * φ.D g z).trace := by
  have := trL.hasFDerivAt.comp_hasDerivAt _ ((h.hd φ).fun_mul (h'.hd φ))
  simp only [φ.zero, trL_apply, trace_add] at this
  exact this.deriv
end gen
def mL (a : ExteriorAlgebraEndMatrix ι) : ExteriorAlgebraEndMatrix ι →L[ℝ] ExteriorAlgebraEndMatrix ι := ContinuousLinearMap.mul ℝ _ a
def mR (a : ExteriorAlgebraEndMatrix ι) : ExteriorAlgebraEndMatrix ι →L[ℝ] ExteriorAlgebraEndMatrix ι := (ContinuousLinearMap.mul ℝ _).flip a
@[simp] theorem leftMulOperator_apply (a b : ExteriorAlgebraEndMatrix ι) : mL a b = a * b := rfl
@[simp] theorem rightMulOperator_apply (a b : ExteriorAlgebraEndMatrix ι) : mR a b = b * a := rfl
def dl (C : G → ExteriorAlgebraEndMatrix ι) (x : G) : ExteriorAlgebraEndMatrix ι := ∑ j, DL S j C x * eps ℝ j
variable {S} {C : G → ExteriorAlgebraEndMatrix ι} {x : G}
theorem dl_congr_of_eventually {C' : G → ExteriorAlgebraEndMatrix ι} (e : ∀ᶠ y in 𝓝 x, C y = C' y) : dl S C x = dl S C' x := by
  simp only [dl, Fl.D_congr _ e]
theorem smoothAt_dl (h : IsSmoothAtVia S.r C x) : IsSmoothAtVia S.r (dl S C) x :=
  IsSmoothAtVia.sum fun _ => (h.D (rc S).continuousAt _).mul (IsSmoothAtVia.const _)
theorem smoothAt_dG (h : IsSmoothAtVia S.r C x) : IsSmoothAtVia S.r (dG S C) x :=
  IsSmoothAtVia.sum fun _ => (IsSmoothAtVia.const _).mul (h.D (rc S).continuousAt _)
theorem flow_deriv_dl (h : IsSmoothAtVia S.r C x) (φ : Fl (S.r : G → A)) : φ.D (dl S C) x = ∑ j, φ.D (DL S j C) x * eps ℝ j :=
  D_sum φ (fun _ => h.D (rc S).continuousAt _) fun j => mR (eps ℝ j)
theorem flow_deriv_dG (h : IsSmoothAtVia S.r C x) (φ : Fl (S.r : G → A)) : φ.D (dG S C) x = ∑ j, eps ℝ j * φ.D (RightBasisDerivative S j C) x :=
  D_sum φ (fun _ => h.D (rc S).continuousAt _) fun j => mL (eps ℝ j)
theorem dG_dl_comm (h : IsSmoothAtVia S.r C x) : dG S (dl S C) x = dl S (dG S C) x := by
  rw [dG, dl]
  simp only [flow_deriv_dl h, flow_deriv_dG h, D_comm h, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem ev_γ {Z B : Type} [TopologicalSpace Z] [NormedAddCommGroup B] [NormedSpace ℝ B] {ρ : Z → B} (φ : Fl ρ) {z}
    {P : Z → Prop} (h : ∀ᶠ y in 𝓝 z, P y) : ∀ᶠ t in 𝓝 0, P (φ.γ z t) := (φ.cont z).eventually (by rwa [φ.zero])
variable {T : Sec S}
theorem Sec.E.dl (h : T.E C) : T.E (dl S C) := by
  refine ⟨fun x hx => smoothAt_dl (h.sm x hx), fun x hx k hk => ?_, fun x hx k hk => ?_⟩
  · have : ∀ j, DL S j C (x * k) = Lam (S.adp k⁻¹) * DL S j C x := fun j => by
      refine HasDerivAt.deriv ((((h.sm x hx).hd (LF S (S.Y j))).const_mul _).congr_of_eventuallyEq ?_)
      filter_upwards [ev_γ (LF S (S.Y j)) (T.V_nhds hx)] with t ht
      rw [← h.R _ ht k hk]; simp [mul_assoc]
    simp only [EulerPoincareKernelHomotopy.dl, this, Finset.mul_sum, mul_assoc]
  · have : ∀ j, DL S j C (k * x) = (∑ i, S.adp k⁻¹ i j • DL S i C x) * Lam (S.adp k⁻¹) := fun j => by
      refine HasDerivAt.deriv (((hasDerivAt_conj_exp_left (h.sm x hx) hk j).mul_const _).congr_of_eventuallyEq ?_)
      filter_upwards [ev_γ (LF S (S.Y j)) (T.V_nhds (T.V_L hx hk))] with t ht
      have := h.L _ (T.V_L ht (S.K.inv_mem hk)) k hk
      rw [mul_inv_cancel_left] at this
      exact this
    have e : ∀ i, ∑ j, S.adp k⁻¹ i j • (Lam (S.adp k⁻¹) * eps ℝ j) = eps ℝ i * Lam (S.adp k⁻¹) := fun i => by
      have o : ∀ m, ∑ j, S.adp k⁻¹ i j * S.adp k⁻¹ m j = if i = m then 1 else 0 := fun m => by
        have := congrFun (congrFun (adp_mul_adp_inv (S.K.inv_mem hk)) i) m
        rwa [adjointMatrix_inv_eq_transpose (S.K.inv_mem hk), mul_apply] at this
      simp only [Lam_eps, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
      rw [Finset.sum_comm]
      simp [← Finset.sum_smul, o]
    simp only [EulerPoincareKernelHomotopy.dl, this, Finset.sum_mul, mul_assoc, ← e, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_comm
theorem Rw_dl (h : T.E C) {n} (hn : ∀ x ∈ T.V, RowsVanishFromDegree n (C x)) (hx : x ∈ T.V) : RowsVanishFromDegree n (dl S C x) := fun P Q hP => by
  have : ∀ j Q, DL S j C x P Q = 0 := fun j Q => by
    exact (D_clm _ (h.sm x hx) (ent P Q)).symm.trans (Fl.D_zero _ ((T.V_nhds hx).mono fun y hy => hn y hy P Q hP))
  simp [dl, Matrix.sum_apply, mul_apply, this]
theorem half {a : ExteriorAlgebraEndMatrix ι} (n : ℝ) (hn : n ≠ 0) (h : n • a = 0) : a = 0 := by simpa [hn] using h
theorem sum_smul_eps_eps_eps_eq_zero_of_cyclic (t : ι → ι → ι → ℝ) (h : ∀ i j m, t i j m + t j m i + t m i j = 0) :
    ∑ i, ∑ j, ∑ m, t i j m • (eps ℝ i * (eps ℝ j * eps ℝ m)) = 0 := by
  have c : ∀ i j m : ι, eps ℝ m * (eps ℝ i * eps ℝ j) = eps ℝ i * (eps ℝ j * eps ℝ m) := fun i j m => by
    rw [← mul_assoc, eps_ac m, neg_mul, mul_assoc, eps_ac m, mul_neg, neg_neg]
  have r : ∀ f : ι → ι → ι → ExteriorAlgebraEndMatrix ι, ∑ i, ∑ j, ∑ m, f i j m = ∑ i, ∑ j, ∑ m, f j m i := fun f => by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  set s := ∑ i, ∑ j, ∑ m, t i j m • (eps ℝ i * (eps ℝ j * eps ℝ m)) with hs
  have h1 : s = ∑ i, ∑ j, ∑ m, t j m i • (eps ℝ i * (eps ℝ j * eps ℝ m)) := by
    rw [hs, r]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by rw [c j m i]
  have h2 : s = ∑ i, ∑ j, ∑ m, t m i j • (eps ℝ i * (eps ℝ j * eps ℝ m)) := by
    rw [h1, r]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by rw [c j m i]
  refine half 3 (by norm_num) ?_
  have : (3 : ℝ) • s = s + s + s := by module
  rw [this]
  nth_rw 3 [h2]
  nth_rw 2 [h1]
  simp only [hs, ← Finset.sum_add_distrib, ← add_smul, h, zero_smul, Finset.sum_const_zero]
theorem dLam_anti {c : Matrix ι ι ℝ} (h : cᵀ = -c) : dLam c = ∑ l, ∑ m, c l m • ((eps ℝ l)ᵀ * eps ℝ m) := by
  have a : ∀ i j, c j i = -c i j := fun i j => congrFun (congrFun h i) j
  rw [dLam, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  have e1 : eps ℝ m * (eps ℝ l)ᵀ = (if m = l then 1 else 0) - (eps ℝ l)ᵀ * eps ℝ m := eq_sub_of_add_eq (eps_iota m l)
  rw [e1, smul_sub, a l m]
  split_ifs with e
  · have : c l l = 0 := by linarith [a l l]
    simp [e, this]
  · simp
theorem dLam_omega : ∑ a, dLam (S.c a) * ∑ i, ∑ j, S.c a i j • (eps ℝ i * eps ℝ j) = 0 := by
  have c : ∀ i j m : ι, eps ℝ m * (eps ℝ i * eps ℝ j) = eps ℝ i * (eps ℝ j * eps ℝ m) := fun i j m => by
    rw [← mul_assoc, eps_ac m, neg_mul, mul_assoc, eps_ac m, mul_neg, neg_neg]
  have : ∀ l, ∑ a, ∑ m, S.c a l m • (eps ℝ m * ∑ i, ∑ j, S.c a i j • (eps ℝ i * eps ℝ j)) = 0 := fun l => by
    rw [← sum_smul_eps_eps_eps_eq_zero_of_cyclic (fun i j m => ∑ a, S.c a i j * S.c a l m) fun i j m => bianchi i j m l]
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, Finset.sum_smul]
    simp only [mul_comm (S.c _ l _)]
    symm
    simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by rw [c i m j]
  simp only [dLam_anti (S.c_anti _), Finset.sum_mul, smul_mul_assoc, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [← mul_smul_comm _ (eps ℝ l)ᵀ, ← Finset.mul_sum _ _ (eps ℝ l)ᵀ, this, mul_zero]
theorem dl_dl_eq_zero_of_mem (h : T.E C) (hx : x ∈ T.V) : dl S (dl S C) x = 0 := by
  have s := h.sm x hx
  have hX : ∀ a, (LF S (S.X a)).D C x = C x * dLam (-S.c a) := fun a => by
    have := (hasDerivAt_Lam₂ (hasDerivAt_adp_ex_inv (S := S) a)).const_mul (C x)
    simp only [LG.ex_zero, inv_one, adjointMatrix_one₂, dL_one_eq_dLam] at this
    exact (hasDerivAt_congr_of_eq this (fun t => h.L x hx _ (S.exK a t)) rfl).deriv
  have e : dl S (dl S C) x = ∑ i, ∑ j, DL S j (DL S i C) x * (eps ℝ i * eps ℝ j) := by
    rw [dl]; simp only [flow_deriv_dl s, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  have e' : dl S (dl S C) x = ∑ i, ∑ j, -(DL S i (DL S j C) x * (eps ℝ i * eps ℝ j)) := by
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [eps_ac, mul_neg]
  refine half 2 (by norm_num) ?_
  rw [two_smul]
  nth_rw 2 [e']
  have n : ∀ a, dLam (-S.c a) = -dLam (S.c a) := fun a => by simp [dLam]
  simp only [e, ← Finset.sum_add_distrib, ← sub_eq_add_neg, ← sub_mul, DL_commutator s, hX, n]
  rw [← neg_zero, ← mul_zero (C x), ← dLam_omega (S := S)]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_smul_comm, smul_mul_assoc, mul_assoc,
    mul_neg, neg_mul, smul_neg]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open MeasureTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ]
theorem trace_twisted_conj (w : S.CoefficientSystem δ) (u k : G) : (w.I * w.W ((S.θ u)⁻¹ * k * u)).trace = (w.I * w.W k).trace := by
  have h1 : w.I * w.W ((S.θ u)⁻¹) = w.W u⁻¹ * w.I := by
    rw [← map_inv, w.I_eq, S.θθ]
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_right]
theorem arch_int (μ : Measure G) [μ.IsMulLeftInvariant] (w : S.CoefficientSystem δ) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ)
    (X y k : G) (hk : (S.θ y)⁻¹ * X * y = k) (h1 : ∫ x, S.sc Φ ((S.θ x)⁻¹ * k * x) ∂μ = 1) :
    ∫ x, w.φ Φ ((S.θ x)⁻¹ * X * x) ∂μ = (w.I * w.W k).trace := by
  have hX : X = S.θ y * k * y⁻¹ := by rw [← hk]; group
  have e : ∀ x, w.φ Φ ((S.θ x)⁻¹ * X * x) = (S.sc Φ ((S.θ (y⁻¹ * x))⁻¹ * k * (y⁻¹ * x)) : ℂ) *
      (w.I * w.W k).trace := fun x => by
    have : (S.θ x)⁻¹ * X * x = (S.θ (y⁻¹ * x))⁻¹ * k * (y⁻¹ * x) := by rw [hX, map_mul, map_inv]; group
    rw [this, Sym.CoefficientSystem.φ, trace_twisted_conj]
  simp_rw [e]
  rw [integral_mul_const, integral_complex_ofReal]
  rw [integral_mul_left_eq_self (fun x => S.sc Φ ((S.θ x)⁻¹ * k * x)) y⁻¹, h1]
  simp
end UnitaryBaseChange.UnitaryGeometricSide
end
end
