import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology Matrix ProP.Family ProP.Family.Varieties
open ProP.Count (Mat IsInertial)
open ProP.Reduction.Fock (toReal weyl)

variable {g : ℕ} (ι : ℂ ≃+* ℂ_[2])

def HasDepth (k : ℕ) (x : Fin (g + g) → ℚ) : Prop := ∀ i, ‖(x i : ℚ_[2])‖ ≤ 2 ^ k

structure IsOddOrthogonal (U : Mat g ℚ) : Prop where
  transpose_mul : Uᵀ * U = 1
  norm_le : ∀ i j, ‖(U i j : ℚ_[2])‖ ≤ 1

def rotate (U : Mat g ℚ) (Ω : Mat g ℂ) : Mat g ℂ :=
  U.map (Rat.castHom ℂ) * Ω * (U.map (Rat.castHom ℂ))ᵀ

structure IsThetaLimit (X : ℕ → Mat g ℂ) (κ : ℕ → ℂ) (f : (Fin (g + g) → ℚ) → ℂ) : Prop where
  isPeriodMatrix : ∀ j, IsPeriodMatrix (X j)
  eventually_eq : ∀ x, ∀ᶠ j in atTop, κ j * theta (X j) (toReal x) = f x

structure IsNormalised (f : (Fin (g + g) → ℚ) → ℂ) : Prop where
  norm_le : ∀ x, ‖ι (f x)‖ ≤ 1
  exists_norm_eq : ∀ x, ∃ n : Fin (g + g) → ℤ, ‖ι (f (x + (3⁻¹ : ℚ) • (Int.cast ∘ n)))‖ = 1

structure IsOddSymplectic (M : Mat (g + g) ℤ) (D : ℕ) : Prop where
  odd : Odd D
  symplectic : Mᵀ * riemannForm ℤ g * M = D ^ 2 • riemannForm ℤ g
  congr : ∃ K : Mat (g + g) ℤ, M = D • 1 + 32 • K

def rotation (g : ℕ) (c s : ℤ) : Mat (g + g + (g + g)) ℤ :=
  reindex (prodIndex g g) (prodIndex g g) (fromBlocks (c • 1) (-s • 1) (s • 1) (c • 1))

def CubicThetaRelation₂ : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (x : Fin 3 → Fin (g + g) → ℝ), IsPeriodMatrix Ω →
    3 ^ g * ∏ j, theta Ω (x j - (2 / 3 : ℝ) • ∑ k, x k) = ∑ n : Fin (g + g) → Fin 3,
      ∏ j, weyl (riemannForm ℚ g) (toReal fun i => 2 * (n i : ℕ) / 3) (theta Ω) (x j)

def KoizumiFormula : Prop :=
  ∀ (g k : ℕ) (U : Mat g ℚ) (x : Fin (g + g) → ℚ), IsOddOrthogonal U → HasDepth k x →
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (y : J → Fin (g + g) → ℚ),
      (∀ j, ‖ι (c j)‖ ≤ 1 ∧ HasDepth k (y j)) ∧ ∀ Ω, IsPeriodMatrix Ω →
        theta (rotate U Ω) (toReal x) = ∑ j, c j * theta Ω (toReal (y j))

def MumfordIsogenyFormula₂ : Prop :=
  ∀ (g D : ℕ) (M : Mat (g + g) ℤ) (Ω' Ω : Mat g ℂ), IsOddSymplectic M D → IsPeriodMatrix Ω' →
    IsPeriodMatrix Ω → IsHom Ω' Ω M → ∃ κ ≠ (0 : ℂ), ∀ β u,
      ∑ m : Fin (g + g) → Fin D,
        thetaGerm Ω D (M *ᵥ fun i => (m i : ℕ)) β (((D : ℂ)⁻¹ • M.map (Int.cast : ℤ → ℂ)) *ᵥ u) =
          κ * thetaGerm Ω' 1 0 β u

def ThetaPoincareRecurrence₂ : Prop :=
  ∀ (g : ℕ) (U : Mat g ℚ) (Ω : Mat g ℂ) (c : ℂ) (X : ℕ → Mat g ℂ) κ f, IsOddOrthogonal U → IsPeriodMatrix Ω →
    rotate U Ω = Ω → IsNormalised ι (fun x => c * theta Ω (toReal x)) → IsThetaLimit X κ f →
    (∀ x, ‖ι (f x)‖ ≤ 1) → (∀ x, HasDepth 0 x → ‖ι (f x - c * theta Ω (toReal x))‖ < 1) →
    ∀ k, ∀ ε > (0 : ℝ), ∃ m > 0, ∀ x, HasDepth k x →
      ∀ᶠ j in atTop, ‖ι (κ j * theta (rotate (U ^ m) (X j)) (toReal x) - f x)‖ ≤ ε

def MarkingsExist : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Mat g ℂ) (τ : ℂ ≃+* ℂ), IsPeriodMatrix Ω → IsPeriodMatrix Ω' → IsInertial ι τ →
    IsConjugate τ Ω Ω' → ∃ (γ : ℕ → Mat (g + g) ℤ) (c : ℂ), (∀ j, IsOddSymplectic (γ j) 1) ∧
      (∀ N : ℕ, N ≠ 0 → ∃ j₀, ∀ j ≥ j₀, ∃ K, γ j = γ j₀ + N • K) ∧
      (∀ (l : ℕ) [Fact l.Prime] (t : Mat (g + g) ℤ_[l]), l ≠ 2 → IsTateMatrix τ Ω Ω' t → ∀ a,
        ∀ᶠ j in atTop, t.map (PadicInt.toZModPow a) = (γ j).map Int.cast) ∧
      ∀ x, HasDepth 0 x → ∀ᶠ j in atTop,
        τ (theta Ω (toReal x)) = c * theta Ω' (toReal ((γ j).map Int.cast *ᵥ x))

def TranslatesReturn : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Mat g ℂ) (τ : ℂ ≃+* ℂ), 0 < g → IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω →
    IsPeriodMatrix Ω' → IsInertial ι τ → IsConjugate τ Ω Ω' → ∀ ε > (0 : ℝ),
    ∃ (Y : _) (y : Transport ι ε (prod Ω Ω') Y) (ψ : _) (c s : ℤ), IsHom (prod Ω Ω') Y ψ ∧ c ≠ 0 ∧ s ≠ 0 ∧
      Odd (c ^ 2 + s ^ 2) ∧ ψᵀ * riemannForm ℤ _ * ψ = (c ^ 2 + s ^ 2) • riemannForm ℤ _ ∧
      ∀ (l : ℕ) [Fact l.Prime] (t : Mat (g + g) ℤ_[l]), l ≠ 2 → IsTateMatrix τ Ω Ω' t →
        ψ.map (Int.cast : ℤ → ℤ_[l]) * prodMatrix 1 t =
          y.tate l * prodMatrix 1 t * (rotation g c s).map (Int.cast : ℤ → ℤ_[l])

def JetsConverge : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ C : ℝ, ∀ β d, ∃ M : ℝ, ∀ e,
    ‖ι ((MumfordTateTateForms.tc fun S : Fin g × Fin g → ℂ => (thetaJet (Ω + of S.curry) 1 1 0 β).coeff d).coeff e)‖ ≤
      M * C ^ e.degree

def TransportsAreDetermined : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → ∃ ε > (0 : ℝ),
    ∀ (Ω' : Mat g ℂ) (t : Transport ι ε Ω Ω') (S : Mat g ℂ) (T : Mat (g + g) ℂ) (c : ℂ), S.IsSymm →
      (∀ i j, ‖ι (S i j)‖ ≤ ε) → Tᵀ * riemannForm ℂ g * T = riemannForm ℂ g →
      (∀ β d, HasTaylorSum ι (fun z => (thetaJet (Ω + z • S) 1 1 0 β).coeff d)
        (c * (thetaJet Ω' T 1 0 β).coeff d)) → T = t.deRham

def UnitaryEndomorphismsAreHorizontal : Prop :=
  ∀ (g D : ℕ) (M : Mat (g + g) ℤ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → IsOddSymplectic M D →
    IsHom Ω Ω M → ∃ ε > (0 : ℝ), ∀ (Ω' : Mat g ℂ) (t : Transport ι ε Ω Ω') M', IsOddSymplectic M' D →
      IsHom Ω' Ω' M' → (∃ K, t.label (D ^ 2) * M = M' * t.label (D ^ 2) + D ^ 2 • K) →
      t.deRham * M.map (Int.cast : ℤ → ℂ) = M'.map (Int.cast : ℤ → ℂ) * t.deRham

def HomsAreHorizontal : Prop :=
  ∀ (a b : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) φ, 0 < a → 0 < b → IsPeriodMatrix A → IsPeriodMatrix B →
    IsHom A B φ → ∃ ε > (0 : ℝ), ∀ A' B' (x : Transport ι ε A A') (y : Transport ι ε B B') φ',
      IsHom A' B' φ' → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
        y.tate l * φ.map (Int.cast : ℤ → ℤ_[l]) = φ'.map (Int.cast : ℤ → ℤ_[l]) * x.tate l) →
      y.deRham * φ.map (Int.cast : ℤ → ℂ) = φ'.map (Int.cast : ℤ → ℂ) * x.deRham

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
