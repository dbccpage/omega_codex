import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

variable (k) in
abbrev ArchimedeanMatrix₂ (n : ℕ) : Type := Matrix (Fin n) (Fin n) (EE k)
def der (X : ArchimedeanMatrix₂ k n) (φ : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := fderiv ℝ (orb φ) 1 X
def wd (L : List (ArchimedeanMatrix₂ k n)) (φ : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := L.foldr der φ
def dl (t : EE k) : ArchimedeanMatrix₂ k (m + 1) := diagonal fun i => if i = Fin.last m then t else 1
def IsSobolevNormLe (r : ℕ) (t : EE k) (A : ℝ) (φ : AdelicBoundedContinuous k (m + 1)) : Prop := ∀ L : List (ArchimedeanMatrix₂ k (m + 1)), L.length ≤ r → (∀ X ∈ L, ‖X‖ ≤ 1) → ‖wd (L.map (dl t * ·)) φ‖ ≤ A
def Spc (V : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop := IsClosed (V : Set (AdelicBoundedContinuous k n)) ∧ ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V
def dd (m : ℕ) (D : (Ad k)ˣ) : G k (m + 1) := dg fun i => D ^ (m - i.val)
def HasAnalyticLevel (N t : (Ad k)ˣ) (φ : G k (m + 1) → ℂ) : Prop := ∀ κ g, glInfiniteComponent κ = 1 → (∀ v, gv v κ ∈ KO v (m + 1) ∧ ∀ a b,
  ‖((gv v κ).val - 1) a b‖ ≤ ‖pv v N.val‖ * if a = Fin.last m then ‖pv v t.val‖ else 1) → φ (g * κ) = φ g
def IsFixedByConjugateK1 (D t : (Ad k)ˣ) (v : Pl k) (φ : G k (m + 1) → ℂ) : Prop :=
  ∀ κ ∈ KO v (m + 1), LocalLevelBound.Row v (pv v t.val) κ.val → ∀ g, φ (g * (dd m D * finitePlaceEmbedding v κ * (dd m D)⁻¹)) = φ g
def ArchimedeanSizeProduct (l : Multiset ℂ) : ℝ := (l.map fun z => 1 + ‖z‖).prod
def IsConductorIdele (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) (t : (Ad k)ˣ) : Prop :=
  (∀ σ, sS σ (pinf t.val) = (ArchimedeanSizeProduct (l σ) : ℂ)⁻¹) ∧ ∀ v, ‖pv v t.val‖ = if v ∈ S then (q v ^ a v)⁻¹ else 1
structure IsUnipotentBump (ε : ℝ) (𝒜 : GL (Fin n) (EE k) → ℂ) : Prop where
  cont : Continuous 𝒜
  one : 𝒜 1 = 1
  eqv : ∀ u h, Uni u → 𝒜 (u * h) = psi (infiniteInclusion (sup 0 u)) * 𝒜 h
  supp : ∀ h, 𝒜 h ≠ 0 → ∃ u σ, ∃ r : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ r ∧ 𝒜 σ = r
def th (i : ℕ) (N : (Ad k)ˣ) (g : G k n) : ℝ≥0∞ := ∑' ξ : NonzeroVector k n, ENNReal.ofReal (∏ a, gz i N ((g.inv *ᵥ ra ξ.1) a))
variable [AdeleTopologyProperties k]
def Nor (D : (Ad k)ˣ) (v : Pl k) (φ : G k (m + 1) → ℂ) : Prop :=
  (∀ κ ∈ KO v m, ∀ g, φ (g * (dd m D * finitePlaceEmbedding v (up m.le_succ κ) * (dd m D)⁻¹)) = φ g) ∧ ∀ g x, gv v g = up m.le_succ x → co 1 0 φ g ≠ 0 →
    ∃ y, Uni y ∧ ∃ κ ∈ KO v m, up m.le_succ x = up m.le_succ y * gv v (dd m D) * up m.le_succ κ * (gv v (dd m D))⁻¹
structure TestSpaceConditions (D : (Ad k)ˣ) (η : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)) (α : Sys k) (φ : AdelicBoundedContinuous k (m + 1)) : Prop where
  mem : In η S α φ
  nor : ∀ v ∈ S, Nor D v φ
  lev : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ
def Dom (P : AdelicBoundedContinuous k (m + 1) → Prop) (b : ℕ) (Ω : ℝ) : Prop := ∀ φ A, P φ → IsSmoothVector₃ φ → IsSobolevNormLe b 0 A φ → ‖co 1 0 φ 1‖ ≤ Ω * A
def IsSmoothCuspidalOfLevel (N t : (Ad k)ˣ) (φ : AdelicBoundedContinuous k (m + 1)) : Prop := IsCuspidalFunction₂ φ ∧ IsSmoothVector₃ φ ∧ t.val ∈ box 1 ∧ HasAnalyticLevel N t φ
def ig (h : n ≤ m + 1) (p : ℕ) (φ : AdelicBoundedContinuous k (m + 1)) (φ' : AdelicBoundedContinuous k n) (s : ℂ) (g : G k n) : ℂ := co 1 p φ (up h g) * co (-1) p φ' g * exp (s * lnd g)

variable (k)
def St_new : Prop := ∀ m (v : Pl k) (D t : (Ad k)ˣ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] h φ₀ h₀ c, IsDif D → Eigen ⟨m + 1, h, φ₀, h₀⟩ →
  LocalZetaFunction.HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c → (∃ a : ℕ, LocalLevelBound.Ord c a) ∧
    ∀ (a : ℕ) φ, LocalLevelBound.Ord c a → ‖pv v t.val‖ ≤ (q v ^ a)⁻¹ → InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ → Nor D v φ → IsFixedByConjugateK1 D t v φ
def St_sym : Prop := ∀ (f : Form k) S a l, Eigen f → Cond f S a l → (∀ φ : AdelicBoundedContinuous k f.n, InCuspidalClass f φ → IsSmoothVector₃ φ → ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ)) ∧
  ∃ t, IsConductorIdele S a l t ∧ t.val ∈ box 1 ∧ Real.exp (-ln t) = analyticConductor S a l 0
def St_space : Prop := ∀ m (S : Finset (Pl k)) D, IsDif D → IsUnramifiedCharacterOff (1 : k) S → ∃ N, IsModulus₂ S N ∧ ∀ h φ₀ h₀ α a l t, Par ⟨m + 1, h, φ₀, h₀⟩ S α → Cond ⟨m + 1, h, φ₀, h₀⟩ S a l →
  IsConductorIdele S a l t → (∀ v ∉ S, ∀ z ∈ α v, ‖z‖ = 1) ∧ ∃ (η : _) (V : Submodule ℂ (AdelicBoundedContinuous k (m + 1))), IsChar η ∧ Spc V ∧ (∀ φ, φ ∈ V ↔ TestSpaceConditions D η S α φ) ∧
    (∃ φ ∈ V, IsSmoothVector₃ φ ∧ co 1 0 φ 1 ≠ 0) ∧ ∀ φ ∈ V, HasAnalyticLevel N t φ ∧ (∀ v ∈ S, IsFixedByConjugateK1 D t v φ) ∧ (IsSmoothVector₃ φ → ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ))

structure St_lie : Prop where
  sm : ∀ n (φ : AdelicBoundedContinuous k n), IsSmoothVector₃ φ → (∀ X, IsSmoothVector₃ (der X φ)) ∧ (∀ g, IsSmoothVector₃ (RightTranslationOperator₂ (jE g) φ)) ∧ ∀ L, ContDiffOn ℝ ∞ (fun y => wd L (orb φ y)) {y | IsUnit y}
  mem : ∀ n V (φ : AdelicBoundedContinuous k n) X, Spc V → φ ∈ V → IsSmoothVector₃ φ → der X φ ∈ V
  lin : ∀ n (φ ψ : AdelicBoundedContinuous k n) (c : ℂ), IsSmoothVector₃ φ → IsSmoothVector₃ ψ → IsSmoothVector₃ (c • φ + ψ) ∧ ∀ X, der X (c • φ + ψ) = c • der X φ + der X ψ
  map : ∀ n (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ X, (∀ y, T * RightTranslationOperator₂ (jE y) = RightTranslationOperator₂ (jE y) * T) → IsSmoothVector₃ φ → der X (T φ) = T (der X φ)
  rt : ∀ n (φ : AdelicBoundedContinuous k n) (g : GL (Fin n) (EE k)) X, IsSmoothVector₃ φ → der X (RightTranslationOperator₂ (jE g) φ) = RightTranslationOperator₂ (jE g) (der (g.inv * X * g.val) φ) ∧
    fderiv ℝ (orb φ) g.val X = RightTranslationOperator₂ (jE g) (der (g.inv * X) φ)
  br : ∀ n (φ : AdelicBoundedContinuous k n) X Y, IsSmoothVector₃ φ → der X (der Y φ) - der Y (der X φ) = der (X * Y - Y * X) φ
  int : ∀ n (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (v : Y → AdelicBoundedContinuous k n), (∀ y, IsSmoothVector₃ (v y)) → (∀ L, Integrable (fun y => wd L (v y)) μ) →
    IsSmoothVector₃ (∫ y, v y ∂μ) ∧ ∀ L, wd L (∫ y, v y ∂μ) = ∫ y, wd L (v y) ∂μ
  place : ∀ n (φ : AdelicBoundedContinuous k n) σ, IsSmoothVector₃ φ → CayleyRelation.AtS σ fun _ _ _ _ e => SmoothAt (infinitePlaceEmbedding _ e) φ ∧
    ∀ X, lie (infinitePlaceEmbedding _ e) X φ = der (X.map fun x => uS σ (ArchimedeanWhittaker.cc x)) φ
structure SobolevNormRules : Prop where
  ex : ∀ m r (φ : AdelicBoundedContinuous k (m + 1)), IsSmoothVector₃ φ → ∃ A, IsSobolevNormLe r 1 A φ
  mono : ∀ m r r' t u A A' (φ : AdelicBoundedContinuous k (m + 1)), IsSobolevNormLe r t A φ → r' ≤ r → A ≤ A' → ‖u‖ ≤ 1 → ‖φ‖ ≤ A ∧ IsSobolevNormLe r' (t * u) A' φ
  inv : ∀ m r (t : (Ad k)ˣ) A (φ : AdelicBoundedContinuous k (m + 1)), IsSmoothVector₃ φ → t.val ∈ box 1 → IsSobolevNormLe r (pinf t.val) A φ → IsSobolevNormLe r 1 (Real.exp (-ln t) ^ r * A) φ
  pn : ∀ m r, ∃ C : ℝ, ∀ A (φ : AdelicBoundedContinuous k (m + 1)), IsSmoothVector₃ φ → IsSobolevNormLe r 1 A φ → pN r φ ≤ C * A
  mv : ∀ m r t A (φ : AdelicBoundedContinuous k (m + 1)) g, IsSmoothVector₃ φ → ‖t‖ ≤ 1 → IsUnipotentFromRow m g ∨ t = 1 → IsSobolevNormLe r t A φ → IsSobolevNormLe r t (nm g ^ (2 * r) * A) (RightTranslationOperator₂ (jE g) φ)
  map : ∀ m r t A (φ : AdelicBoundedContinuous k (m + 1)) (ν : G k (m + 1) →₀ ℂ), (∀ y ∈ ν.support, glInfiniteComponent y = 1) → IsSmoothVector₃ φ → ∃ ψ : AdelicBoundedContinuous k (m + 1), ⇑ψ = act ν φ ∧ IsSmoothVector₃ ψ ∧
    (IsSobolevNormLe r t A φ → IsSobolevNormLe r t ((ν.sum fun _ c => ‖c‖) * A) ψ)
def St_bump : Prop := ∀ m j (h : j ≤ m), ∀ ε > 0, ∃ (𝒜 : GL (Fin j) (EE k) → ℂ) (ρ : ℕ → ℕ) (C : ℕ → ℝ), IsUnipotentBump ε 𝒜 ∧ ∀ V (φ : AdelicBoundedContinuous k (m + 1)), Spc V → φ ∈ V → IsSmoothVector₃ φ →
  ∃ φ' ∈ V, IsSmoothVector₃ φ' ∧ (∀ x g, glInfiniteComponent g = 1 → co 1 0 φ' (jE (up (h.trans m.le_succ) x) * g) = 𝒜 x * co 1 0 φ g) ∧ ∀ r t A, ‖t‖ ≤ 1 → IsSobolevNormLe (ρ r) t A φ → IsSobolevNormLe r t (C r * A) φ'
def St_row : Prop := ∀ m, ∃ (b : ℕ) (C : ℝ), ∀ (V : Submodule ℂ (AdelicBoundedContinuous k (m + 1))) (l : (k →+* ℂ) → Multiset ℂ) t b₀ Ω, Spc V → (∀ φ ∈ V, IsSmoothVector₃ φ → ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ)) →
  (∀ σ, sS σ t = (ArchimedeanSizeProduct (l σ) : ℂ)⁻¹) → 0 ≤ Ω → Dom (· ∈ V) b₀ Ω → ∀ φ ∈ V, ∀ (X : ArchimedeanMatrix₂ k (m + 1)) A, IsSmoothVector₃ φ → ‖X‖ ≤ 1 → IsSobolevNormLe (b₀ + b) 0 A φ → ‖co 1 0 (der (dl t * X) φ) 1‖ ≤ C * Ω * A
def St_best : Prop := ∀ m, ∃ (b : ℕ) (C : ℕ → ℝ), ∀ (V : Submodule ℂ (AdelicBoundedContinuous k (m + 1))) (l : (k →+* ℂ) → Multiset ℂ) t, Spc V → (∀ φ ∈ V, IsSmoothVector₃ φ → ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ)) →
  (∀ σ, sS σ t = (ArchimedeanSizeProduct (l σ) : ℂ)⁻¹) → ‖t‖ ≤ 1 → (∃ φ ∈ V, IsSmoothVector₃ φ ∧ co 1 0 φ 1 ≠ 0) → ∃ w ∈ V, ∃ w₁ ∈ V, IsSmoothVector₃ w ∧ IsSmoothVector₃ w₁ ∧ 1 / 2 ≤ ‖w‖ ∧
    (∀ r, IsSobolevNormLe r t (C r) w ∧ IsSobolevNormLe r t (C r) w₁) ∧ Dom (· ∈ V) b (C 0 * ‖co 1 0 w₁ 1‖)

def St_all : Prop := ∀ m (S : Finset (Pl k)) D N b₀, IsDif D → IsUnramifiedCharacterOff (1 : k) S → IsModulus₂ S N → ∃ (b : ℕ) (C : ℝ), ∀ η α t Ω A (w : AdelicBoundedContinuous k (m + 1)), (∀ v ∉ S, ∀ z ∈ α v, ‖z‖ = 1) →
  In η S α w → IsSmoothCuspidalOfLevel N t w → IsSobolevNormLe b₀ (pinf t.val) A w → 0 ≤ Ω → Dom (m := m) (TestSpaceConditions D η S α) b₀ Ω → ∀ g, ‖co 1 0 w g‖ ≤ C * Ω * A * (Real.exp (-ln t) * hh g) ^ b
structure St_count : Prop where
  sum : ∀ m, ∃ (b : ℕ) (C : ℝ), ∀ (h : G k m) (s : Finset (GL (Fin m) k)), ∑ γ ∈ s, (hh (rat γ * h) ^ b)⁻¹ ≤ C
  tor : ∀ m (c : ℝ), ∃ (b : ℕ) (C : ℝ), ∀ (τ : Fin m → (Ad k)ˣ) M B, -c ≤ lnd (dg τ) → IsModulus₂ Set.univ M → 1 ≤ B → (∀ i, (M * rt τ i).val ∈ box B) →
    hh (dg τ : G k m) ≤ C * (Real.exp (-ln M) * B) ^ b
def St_omega : Prop := ∀ m N b (C : ℕ → ℝ), IsModulus₂ Set.univ N → ∃ (b' : ℕ) (C' : ℝ), ∀ η t Ω (w : AdelicBoundedContinuous k (m + 1)), IsChar η → (∀ z g, w (blockScalarDiagonal (m + 1) z * g) = η z * w g) →
  IsSmoothCuspidalOfLevel N t w → 1 / 2 ≤ ‖w‖ → (∀ r, IsSobolevNormLe r (pinf t.val) (C r) w) → (∀ g, ‖co 1 0 w g‖ ≤ Ω * (Real.exp (-ln t) * hh g) ^ b) → 1 ≤ C' * Real.exp (-ln t) ^ b' * Ω

def St_decay : Prop := ∀ m n (h : n ≤ m) N, 0 < n → IsModulus₂ Set.univ N → ∃ N', IsModulus₂ Set.univ N' ∧ ∀ i, ∃ (r : ℕ) (C : ℝ), ∀ t A (φ : AdelicBoundedContinuous k (m + 1)), IsSmoothCuspidalOfLevel N t φ →
  IsSobolevNormLe r (pinf t.val) A φ → ∀ g, ‖co 1 n φ (up (h.trans m.le_succ) g)‖ₑ ≤ .ofReal (C * A * Real.exp ((m - n) * lnd g)) * th i N' (g * (blockScalarDiagonal n t)⁻¹)
def SlabMellinBound : Prop := ∀ m n (h : n ≤ m) N η M (φ' : AdelicBoundedContinuous k n) (R : ℝ), 0 < n → IsModulus₂ Set.univ N → IsChar η → (∀ z g, φ' (blockScalarDiagonal n z * g) = η z * φ' g) → IsCuspidalFunction₂ φ' → IsSmoothVector₃ φ' →
  Lev Set.univ M φ' → ∃ (r : ℕ) (C : ℝ), ∀ t A (φ : AdelicBoundedContinuous k (m + 1)), IsSmoothCuspidalOfLevel N t φ → IsSobolevNormLe r (pinf t.val) A φ →
    DifferentiableOn ℂ (fun s => ∫ g in {g | lnd g < 0}, ig (h.trans m.le_succ) n φ φ' s g ∂qm k n n) {s | -R < s.re} ∧ ∀ s : ℂ, |s.re| ≤ R →
      ‖∫ g in {g | lnd g < 0}, ig (h.trans m.le_succ) n φ φ' s g ∂qm k n n‖ ≤ C * A * Real.exp (-ln t) ^ (n * (|s.re| + 1))

def St_loc : Prop := ∀ m n (h : n + 1 ≤ m) (S : Finset (Pl k)) D N t' η' γ (φ' : AdelicBoundedContinuous k (n + 1)) (R : ℝ), IsDif D → IsUnramifiedCharacterOff (1 : k) S → IsModulus₂ S N → In η' S γ φ' →
  co (-1) 0 φ' 1 = 1 → (∀ v ∈ S, IsFixedByConjugateK1 D t' v φ') → ∃ ε > 0, ∀ 𝒜, IsUnipotentBump ε 𝒜 → ∃ (N' : _) (ν : G k (m + 1) →₀ ℂ) (Z Z' : ℂ → ℂ), IsModulus₂ S N' ∧ (∀ y ∈ ν.support, IsTrivialOffPlaces S y) ∧
    Differentiable ℂ Z ∧ Differentiable ℂ Z' ∧ (∀ s, ‖s‖ ≤ R → Z s ≠ 0) ∧ ∀ η α t (φ₁ φ : AdelicBoundedContinuous k (m + 1)), (∀ v ∉ S, (α v).prod ≠ 0) → TestSpaceConditions D η S α φ₁ → IsIntegralAdele₂ t.val → HasAnalyticLevel N t φ₁ →
      (∀ x g, glInfiniteComponent g = 1 → co 1 0 φ₁ (jE (up (h.trans m.le_succ) x) * g) = 𝒜 x * co 1 0 φ₁ g) → ⇑φ = act ν φ₁ → HasAnalyticLevel N' t φ ∧ co 1 0 φ 1 = co 1 0 φ₁ 1 ∧ ∀ s,
        ∫ g in {g | ∀ v ∉ S, NK v g}, ig (h.trans m.le_succ) 0 φ φ' s g ∂qm k _ 0 = co 1 0 φ 1 * Z s ∧
        ∫ g in {g | 0 ≤ lnd g}, ig (h.trans m.le_succ) 0 φ φ' s g ∂qm k _ 0 = co 1 0 φ 1 * Z' s
def UnfoldingEulerProduct : Prop := ∀ m n (h : n ≤ m) (S : Finset (Pl k)) η η' α γ M M' (φ : AdelicBoundedContinuous k (m + 1)) (φ' : AdelicBoundedContinuous k n) (s : ℂ), 0 < n → IsUnramifiedCharacterOff (1 : k) S → In η S α φ → In η' S γ φ' →
  (∀ v ∉ S, (α v).prod ≠ 0 ∧ (γ v).prod ≠ 0) → IsSmoothVector₃ φ → IsModulus₂ Set.univ M → Lev Set.univ M φ → Lev Set.univ M' φ' → co 1 0 φ 1 ≠ 0 → co (-1) 0 φ' 1 ≠ 0 → n < s.re →
  ∫ g in {g | ∀ v ∉ S, NK v g}, ig (h.trans m.le_succ) 0 φ φ' s g ∂qm k n 0 ≠ 0 →
  HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (α v) (γ v)) (qs v.1 (s + (m + 1 - n) / 2)))⁻¹)
    ((∫ g in {g | lnd g < 0}, ig (h.trans m.le_succ) n φ φ' s g ∂qm k n n + ∫ g in {g | 0 ≤ lnd g}, ig (h.trans m.le_succ) 0 φ φ' s g ∂qm k n 0) /
      ∫ g in {g | ∀ v ∉ S, NK v g}, ig (h.trans m.le_succ) 0 φ φ' s g ∂qm k n 0)
def St_disc : Prop := ForAllRanksAndPlaceSets k fun M S => ∀ (π : Form k) γ, π.n < M → Par π S γ → (∀ v ∉ S, ∀ z ∈ γ v, ‖z‖ = 1) ∧ ∃ b : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ (f : Form k) α a l, f.n = M → Par f S α →
  Cond f S a l → (∀ v ∉ S, ∀ z ∈ α v, ‖z‖ = 1) ∧ ∃ H, DifferentiableOn ℂ H (Metric.ball 0 R) ∧ ∀ s : ℂ, ‖s‖ < R → ‖H s‖ ≤ C * analyticConductor S a l 0 ^ (π.n * |s.re| + b) ∧
    (M < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (α v) (γ v)) (qs v.1 s))⁻¹) (H s))

end GeneralLinearForms.Growth
