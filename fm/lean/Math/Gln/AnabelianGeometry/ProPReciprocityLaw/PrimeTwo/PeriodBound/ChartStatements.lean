import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.DyadicFamilies
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Filter Topology Matrix MumfordTateTateForms.LG ProP.Family Two.Dyadic
open ProP.Count (Mat IsVarietyOver)

variable (ι : ℂ ≃+* ℂ_[2]) {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)

structure BoundsDerivatives (R : Subring (BaseFunction Φ)) (c : ℕ) : Prop where
  base : ∀ f ∈ RegK Φ K₀, ∃ k : ℕ, ∀ β, 2 ^ (k + c * β.degree) * dy Φ β f ∈ R
  frame : ∀ (β : Fin n →₀ ℕ) i j, 2 ^ (c * β.degree) * (fun τ : Φ.T => (∏ i, (β i).factorial : ℕ) *
    (Φ.ser τ fun y => (Φ.per y * (Φ.per τ)⁻¹) i j).coeff β : BaseFunction Φ) ∈ R
  jets : ∀ N : ℕ, Odd N → cst Φ (N : ℂ)⁻¹ ∈ R → ∀ m i α β,
    IsIntegral R (2 ^ (c * (1 + α.degree + β.degree)) * dy Φ β (dz Φ N m i α))

def DerivativesAreBounded : Prop :=
  ∀ K₀ n g l (Φ : Raw K₀ n g), MumfordTateTateForms.LG.Std Φ K₀ l → ∀ R : Subring (BaseFunction Φ),
    (∀ f ∈ RegK Φ K₀, ∃ k : ℕ, 2 ^ k * f ∈ R) → ∃ c, BoundsDerivatives Φ R c

def SeparatingChartExists : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (Ω : Mat g ℂ), l ≠ 2 → 0 < g → IsPeriodMatrix Ω →
    ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _), LevelRing.Std Φ Z 0 ∧ LevelRing.Bas Φ l ∧ Φ.Fam l ∧ ∃ w ∈ Φ.T,
      Z w = Ω ∧ ‖ι (Φ.a w)‖ < 1 ∧ ∀ τ ∈ LevelRing.Ovr Φ w, ‖ι (Φ.a τ)‖ ≤ 1 ∧
        ∀ τ' ∈ LevelRing.Ovr Φ w, Φ.a τ = Φ.a τ' ∨ ‖ι (Φ.a τ - Φ.a τ')‖ = 1

structure IsOverconvergent (l : ℕ) : Prop extends IsModel Φ l where
  finite : FiniteDimensional ℚ K₀
  base : ∀ f ∈ RegK Φ K₀, ∃ k : ℕ, ∀ β, cst Φ (2 ^ k / 4 ^ β.degree) * dy Φ β f ∈ RegK Φ K₀
  sheet : ∀ β, cst Φ (4 ^ β.degree)⁻¹ * dy Φ β (fun τ => Φ.a τ) ∈ RegK Φ K₀
  jets : ∀ ν m i α β,
    IsIntegral (RegK Φ K₀) (cst Φ (4 ^ β.degree)⁻¹ * dy Φ β (dz Φ (l ^ ν) m i α))

structure IsUnramifiedOrigin (l : ℕ) [Fact l.Prime] (z : Fin n → ℂ) : Prop where
  place : ∀ c ∈ IntegersAwayFrom₂ K₀ 1, ‖ι c‖ < 1 → ∃ k : ℕ, cst Φ (c ^ k / 2) ∈ RegK Φ K₀
  mem : z ∈ Φ.T
  y_eq : Φ.y z = 0
  a_mem : Φ.a z ∈ K₀
  norm_d : ‖ι (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1
  norm_a : ‖ι (Φ.a z)‖ < 1
  unramified : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K₀, σ c = c) →
    (∀ c, IsAlgebraic ℚ c → ‖ι c‖ ≤ 1 → ‖ι (σ c - c)‖ < 1) →
    Φ.Sends (fun F => σ (F z)) (fun F => F z) (1 : Mx g ℤ_[l])

def ModelsAreDyadic : Prop :=
  ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g) z, IsOverconvergent Φ l → IsUnramifiedOrigin ι Φ l z →
    IsDyadicFamily Φ l

def GoodReductionIsOpenAtTwo : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∃ δ > (0 : ℝ),
    ∀ (Ω' : Mat g ℂ) (c : ℂ), IsPeriodMatrix Ω' → (∀ β, ‖ι (c * null Ω' β - null Ω β)‖ ≤ δ) →
      GoodReduction (ι : ℂ →+* ℂ_[2]) Ω'

def ModelExists : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (Ω : Mat g ℂ), l ≠ 2 → 0 < g → IsPeriodMatrix Ω →
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _),
      LevelRing.Std (invertTwo Φ) Z 0 ∧ IsOverconvergent Φ l ∧ (∃ z, IsUnramifiedOrigin ι Φ l z) ∧ ∃ w ∈ Φ.T,
        Z w = Ω ∧ ‖ι (Φ.a w)‖ < 1 ∧
        ∀ v ∈ Φ.T, Φ.Near ι.toRingHom w (ι ∘ Φ.y v) → Φ.Good ι.toRingHom v

def nearby (w : Fin n → ℂ) : Filter (Fin n → ℂ) :=
  𝓟 Φ.T ⊓ comap (fun v => (ι ∘ Φ.y v, ι (Φ.a v))) (𝓝 (ι ∘ Φ.y w, ι (Φ.a w)))

def Converges (w : Fin n → ℂ) (r : ℝ) (F : Fn n) : Prop :=
  AnalyticAt ℂ F w ∧ ∃ M : ℝ, ∀ d, ‖ι ((Φ.ser w F).coeff d)‖ * r ^ d.degree ≤ M

structure Carries {l : ℕ} [Fact l.Prime] (w v : Fin n → ℂ) (γ : Mx g ℤ_[l]) (T : Mx g ℂ) : Prop where
  mem : v ∈ Φ.T
  point : LevelRing.C.IsTowerPoint l Φ K₀ (Φ.val ι.toRingHom w (ι ∘ Φ.y v))
  regular : ∀ G ∈ Φ.Reg, Φ.val ι.toRingHom w (ι ∘ Φ.y v) G = ι (G v)
  sends : Φ.Sends (Φ.val ι.toRingHom w (ι ∘ Φ.y v)) (fun F => ι (F v)) γ
  transport : ProP.Count.Periods.transport Φ ι w (ι ∘ Φ.y v) = Φ.per v * T
  tate_symplectic : γᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℤ_[l] g * γ = MumfordTateTateForms.StandardAlternatingMatrix₂ ℤ_[l] g
  deRham_symplectic : Tᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g * T = MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g

structure HasSmallDisc (l : ℕ) [Fact l.Prime] (w : Fin n → ℂ) : Prop where
  converges : ∃ r > 0, (∀ G ∈ Φ.Reg, Converges ι Φ w r G) ∧ (∀ i j, Converges ι Φ w r (Φ.per · i j)) ∧
    ∀ N, Odd N → ∀ m i α, Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ (dz Φ N m i α))
  tendsto : ∀ G ∈ Φ.Reg, Tendsto (ι ∘ G) (nearby ι Φ w) (𝓝 (ι (G w)))
  onto : 𝓝 (ι ∘ Φ.y w) ≤ (nearby ι Φ w).map (ι ∘ Φ.y ·)
  labels : ∀ᶠ v in nearby ι Φ w, ∀ N, Odd N → ∃ U : Mx g ℤ,
    (Uᵀ * MumfordTateTateForms.StandardAlternatingMatrix₂ ℤ g * U).map Int.cast = MumfordTateTateForms.StandardAlternatingMatrix₂ (ZMod N) g ∧ ∀ m i α,
      Φ.val ι.toRingHom w (ι ∘ Φ.y v) (MumfordTateTateForms.LG.ext Φ (dz Φ N m i α)) =
        ι (MumfordTateTateForms.LG.ext Φ (dz Φ N (U *ᵥ m) i α) v)
  carries : ∀ᶠ v in nearby ι Φ w, ∃ (γ : Mx g ℤ_[l]) (T : _), Carries ι Φ w v γ T
  cocycle : ∃ V ∈ nearby ι Φ w, ∀ v ∈ V, ∀ v' ∈ V, ∀ (γ γ' : Mx g ℤ_[l]) T T', Carries ι Φ w v γ T →
    Carries ι Φ w v' γ' T' → Carries ι Φ v v' (γ' * γ⁻¹) (T' * T⁻¹)

def SmallDiscsExist : Prop := LevelRing.AllB fun Φ _ l _ => ∀ w ∈ Φ.T, HasSmallDisc ι Φ l w

def CentresExist : Prop := LevelRing.AllB fun {_ _ g} Φ _ l _ => ∀ w ∈ Φ.T, ∃ᶠ s in nearby ι Φ w,
  LevelRing.Alg Φ s ∧ ∃ (γ : Mx g ℤ_[l]) (T : _), Carries ι Φ w s γ T ∧ ∀ φ, LevelRing.Hom Φ w w φ →
    ∃ φ', LevelRing.Hom Φ s s φ' ∧ φ'.map (Int.cast : ℤ → ℤ_[l]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[l]) ∧
      φ'.map (Int.cast : ℤ → ℂ) * T = T * φ.map (Int.cast : ℤ → ℂ)

def GermsInChart : Prop := LevelRing.AllB fun {_ n g} Φ Z _ _ => ∃ (β : Φ.ι ≃ Quarter g) (ν : Fn n),
  AnalyticOnNhd ℂ ν Φ.T ∧ ∀ v ∈ Φ.T, ν v ≠ 0 ∧ ∀ N m i u, ν v * thetaGerm (Z v) N m (β i) u =
    Complex.exp (-((Φ.η v *ᵥ u) ⬝ᵥ (Φ.P v *ᵥ u)) / 2) * Φ.Ψ i (MumfordTateTateForms.rq N (8 • m)) v (Φ.P v *ᵥ u)

def FramesInChart : Prop := LevelRing.AllB fun Φ Z _ _ => ∀ v ∈ Φ.T, IsDeRhamFrame (Z v) (Φ.per v)

def TransportsInChart : Prop :=
  ∀ K₀ n g l [Fact l.Prime] (Φ : Raw K₀ n g) Z, 0 < g → LevelRing.Std Φ Z 0 → Φ.Fam l → ∀ w ∈ Φ.T,
    ∀ V ∈ nearby ι Φ w, ∃ ε > (0 : ℝ), ∀ (Ω' : Mat g ℂ) (t : Transport ι ε (Z w) Ω'),
      ∃ v ∈ V, Z v = Ω' ∧ Carries ι Φ w v (t.tate l) t.deRham

def OneDiscBound : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (Ω : Mat g ℂ), l ≠ 2 → 0 < g → IsPeriodMatrix Ω →
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → HasSmallDiscBound ι l fun _ : Unit => Ω

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
