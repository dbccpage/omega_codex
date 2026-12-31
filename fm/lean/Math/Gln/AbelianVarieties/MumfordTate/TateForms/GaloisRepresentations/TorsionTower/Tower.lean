import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw IntermediateField
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ)
abbrev BaseFunction := Φ.T → ℂ
def ext (f : BaseFunction Φ) : Fn n := Function.extend Subtype.val f 0
def yy (i : Fin n) : BaseFunction Φ := fun τ => Φ.y τ i
def cc : ℕ := sInf {c | Φ.d.totalDegree < c ∧ ∀ μ, IsIntegral ℤ (Φ.b ^ (c - 1) * (Φ.d.coeff μ : ℂ)) ∧ IsSmallAlgebraicInteger (2 ^ (c ^ 2 - c) / (Φ.d.support.card + 1)) (Φ.b ^ c * (Φ.d.coeff μ : ℂ))}
def bd : BaseFunction Φ := fun τ => Φ.b ^ cc Φ * MvPolynomial.aeval (Φ.y τ) Φ.d
def Pol : Subring (BaseFunction Φ) := Subring.closure ({f | ∃ c ∈ IntegersAwayFrom₂ K 1, f = fun _ => c} ∪ Set.range (yy Φ))
def RegK : Subring (BaseFunction Φ) := Subring.closure (Pol Φ K ∪ {fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹})
def dy (β : Fin n →₀ ℕ) (f : BaseFunction Φ) : BaseFunction Φ := fun τ => (∏ i, (β i).factorial : ℕ) * MvPowerSeries.coeff β (Φ.ser τ (ext Φ f))
def dz (N : ℕ) (m : Fin (g + g) → ℤ) (i : Φ.ι) (α : Fin g →₀ ℕ) : BaseFunction Φ := fun τ =>
  (∏ i, (α i).factorial : ℕ) * MvPowerSeries.coeff α (tc (Φ.Ψ i (rq N (8 • m)) τ))

class Raw.InvertsTwo : Prop where
  out : 2 ∣ Φ.b
class Raw.AwayFromTwo (F : Type) [Field F] : Prop where
  out : 2 ∣ Φ.b ∨ (2 : F) ≠ 0
instance (F : Type) [Field F] [h : Φ.InvertsTwo] : Φ.AwayFromTwo F := ⟨.inl h.out⟩
instance (F : Type) [Field F] [CharZero F] : Φ.AwayFromTwo F := ⟨.inr two_ne_zero⟩
structure Tow (N : ℕ) where
  S : Subring (BaseFunction Φ)
  an : ∀ f ∈ S, AnalyticOnNhd ℂ (ext Φ f) Φ.T
  le : RegK Φ K ≤ S
  int : ∀ f ∈ S, IsIntegral (RegK Φ K) f
  baseDerivative_mem : ∀ β, ∀ f ∈ S, dy Φ β f ∈ S
  fibreDerivative_mem : ∀ m i α, dz Φ N m i α ∈ S
  rootOfUnity_mem₃ : (fun _ => ee (1 / N)) ∈ S
  G : Subgroup (S ≃+* S)
  [fin : Fintype G]
  fixed : ∀ f : S, (∀ σ ∈ G, σ f = f) ↔ f.1 ∈ RegK Φ K
  r : G →* Mx g (ZMod N)
  χ : G →* ZMod N
  r_E : ∀ σ, (r σ)ᵀ * Φ.E.map (↑) * r σ = χ σ • Φ.E.map (↑)
  character_rootOfUnity : ∀ σ : G, σ.1 ⟨_, rootOfUnity_mem₃⟩ = ⟨_, rootOfUnity_mem₃⟩ ^ (χ σ).val
  law : ∀ (σ : G) (m m' : Fin (g + g) → ℤ), (fun i => (m' i : ZMod N)) = r σ *ᵥ (fun i => (m i : ZMod N)) → ∃ e : ℕ, ∀ i α,
    σ.1 ⟨_, fibreDerivative_mem m i α⟩ = ⟨_, rootOfUnity_mem₃⟩ ^ e * ⟨_, fibreDerivative_mem m' i α⟩
  comm : ∀ (σ : G) β (f : S), (σ.1 ⟨_, baseDerivative_mem β _ f.2⟩).1 = dy Φ β (σ.1 f).1
  coeff_mem : ¬2 ∣ Φ.b → ∀ β, ∀ f ∈ S, (fun τ : Φ.T => MvPowerSeries.coeff β (Φ.ser τ (ext Φ f))) ∈ S
  free : ¬2 ∣ Φ.b → ∀ (F : Type) [Field F] (φ : S →+* F), (2 : F) = 0 → (∀ f : S, f.1 = (fun τ : Φ.T => Φ.a τ) → φ f = 0) →
    ∀ σ ∈ G, (∀ f, φ (σ f) = φ f) → σ = 1
  sep : ∀ (F : Type) [Field F] [Φ.AwayFromTwo F] (φ : S →+* F), (∀ σ ∈ G, (∀ f, φ (σ f) = φ f) → σ = 1) ∧
    (∀ φ' : S →+* F, (∀ f : S, f.1 ∈ RegK Φ K → φ' f = φ f) → ∃ σ ∈ G, ∀ f, φ' f = φ (σ f)) ∧
    ∀ m, (∃ i, φ ⟨_, fibreDerivative_mem m i 0⟩ ≠ 0) ∧ ∀ m' c, (∀ i, φ ⟨_, fibreDerivative_mem m i 0⟩ = c * φ ⟨_, fibreDerivative_mem m' i 0⟩) → ∀ s, (m s : ZMod N) = m' s
attribute [instance] Tow.fin
namespace Tow
variable {Φ K} {N : ℕ} (X : Tow Φ K N)
def y (i : Fin n) : X.S := ⟨yy Φ i, X.le (Subring.subset_closure (.inl (Subring.subset_closure (.inr ⟨i, rfl⟩))))⟩
def D (β : Fin n →₀ ℕ) (f : X.S) : X.S := ⟨_, X.baseDerivative_mem β _ f.2⟩
def HasIntegralSize (s : ℕ) (f : X.S) : Prop := ∃ h : X.S, h.1 = bd Φ ^ s * f.1 ∧ IsIntegral (Pol Φ K) h.1 ∧
  ∀ φ : X.S →+* ℂ, ‖φ h‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ ((cc Φ ^ 2 + 1) * s)
def Nice (t s : ℕ) (f : X.S) : Prop := ∀ β, X.HasIntegralSize (s + t * β.degree * Nat.log 2 (β.degree + 2)) (X.D β f)
structure Frame (t s : ℕ) where
  b : X.G → X.S
  h : X.S
  co : X.S →+ X.G → X.S
  nice : (∀ a, X.Nice t s (b a)) ∧ X.Nice t s h
  mem : ∀ f a, (co f a).1 ∈ RegK Φ K
  sum : ∀ f, h * f = ∑ a, co f a * b a
  sz : ∀ s' f a, X.HasIntegralSize s' f → X.HasIntegralSize (s' + s) (co f a)
open Classical in
def Frame.Tame {t s : ℕ} (B : X.Frame t s) {F : Type} [NormedField F] (φ : X.S →+* F) : Prop :=
  (∀ σ : X.G, ‖φ (σ.1 B.h)‖⁻¹ ≤ 2 ^ s ∧ φ (σ.1 B.h) ≠ 0) ∧
  ∃ M : Matrix X.G X.G F, M * (Matrix.of fun (σ : X.G) a => φ (σ.1 (B.b a))) = 1 ∧ ∀ a σ, ‖M a σ‖ ≤ 2 ^ s
def taylorSumAt {p : ℕ} [Fact p.Prime] (φ : X.S →+* ℂ_[p]) (x : Fin n → ℂ_[p]) (f : X.S) : ℂ_[p] :=
  ∑' β : Fin n →₀ ℕ, φ (X.D β f) / (∏ i, (β i).factorial : ℕ) * ∏ i, (x i - φ (X.y i)) ^ β i
end Tow
def AllF [Families] (P : ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}, Raw K₀ n g → ∀ (K : IntermediateField ℚ ℂ) (l : ℕ) [Fact l.Prime], Prop) : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ), Φ.Fam l → K₀ ≤ K →
    FiniteDimensional ℚ K → ee (1 / (16 * l)) ∈ K → P Φ K l
def HasFrames (l : ℕ) : Prop := ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] (A : Finset (RegK Φ K →+* ℂ))
  (B : Finset (RegK Φ K →+* ℂ_[p])) (B' : Finset (RegK Φ K →+* ℂ_[p'])), (∀ φ ∈ B, ∀ f, ‖φ f‖ ≤ 1) → (∀ φ ∈ B', ∀ f, ‖φ f‖ ≤ 1) →
  ∃ C, ∀ ν ≠ 0, ∃ (X : Tow Φ K (l ^ ν)) (b : X.Frame (C * ν) (C * ν ^ 2)), Fintype.card X.G ≤ l ^ (C * ν) ∧
    (∀ m i α, X.Nice (C * ν) (C * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩) ∧
    (∀ φ : X.S →+* ℂ, φ.comp (Subring.inclusion X.le) ∈ A → b.Tame X φ) ∧
    (∀ φ : X.S →+* ℂ_[p], φ.comp (Subring.inclusion X.le) ∈ B → b.Tame X φ) ∧
    ∀ φ : X.S →+* ℂ_[p'], φ.comp (Subring.inclusion X.le) ∈ B' → b.Tame X φ
def TowerBasePointsProperty [Families] : Prop := AllF fun {_ _ _} Φ K l _ => HasFrames Φ K l
abbrev Raw.over (b : ℕ) (d : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ b)) : Raw K₀ n g := { Φ with b := b, d := d }
structure Raw.TorsionTowerDef2 (l : ℕ) : Prop extends Φ.TorsionTowerDef1 l where
  cover : ∀ K : IntermediateField ℚ ℂ, K₀ ≤ K → FiniteDimensional ℚ K → ∀ ν, Nonempty (Tow Φ K (l ^ ν))
  frames : l.Prime → ∀ K : IntermediateField ℚ ℂ, K₀ ≤ K → FiniteDimensional ℚ K → ee (1 / (16 * l)) ∈ K → HasFrames Φ K l
  theta : ∃ b d, (Φ.over b d).ThetaFam l ∧ ∀ K : IntermediateField ℚ ℂ, K₀ ≤ K → FiniteDimensional ℚ K →
    ∀ f : BaseFunction Φ, f ∈ RegK (Φ.over b d) K → ∃ N : ℕ, N ≠ 0 ∧ (N : BaseFunction Φ) * f ∈ RegK Φ K
@[instance_reducible] def Families.wide : Families := ⟨fun Φ l => Φ.TorsionTowerDef2 l, fun h => h.toTorsionTowerDef1⟩
def SizedFunctionsAreSmallPolynomials [Families] : Prop := AllF fun {_ n _} Φ K _ _ => ∃ δ C₀ C : ℕ,
  (∀ P : Fin δ → MvPolynomial (Fin n) K, (∀ τ ∈ Φ.T, ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ) = 0) → P = 0) ∧
  ∀ N (X : Tow Φ K N) s (f : X.S), f.1 ∈ RegK Φ K → X.HasIntegralSize s f → ∃ P : Fin δ → MvPolynomial (Fin n) K,
    (∀ τ, (bd Φ ^ (s + C₀) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) ∧
    ∀ i, (P i).totalDegree ≤ C * (s + 1) ∧ ∀ μ, IsSmallAlgebraicInteger (2 ^ (C * (s + 1))) ((P i).coeff μ)
def TowerDiscProperty [Families] : Prop := AllF fun {_ n _} Φ K _ _ => ∀ N (X : Tow Φ K N) (p : ℕ) [Fact p.Prime] (φ : X.S →+* ℂ_[p]), (∀ f, ‖φ f‖ ≤ 1) →
  (∀ β f, ‖φ (X.D β f) / (∏ i, (β i).factorial : ℕ)‖ ≤ 1) ∧ ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i - φ (X.y i)‖ < 1) →
    ∃ ψ : X.S →+* ℂ_[p], (∀ f, ψ f = X.taylorSumAt φ x f ∧ ‖ψ f - φ f‖ < 1) ∧ (∀ i, ψ (X.y i) = x i) ∧
      ∀ x', (∀ i, ‖x' i - x i‖ < 1) → X.taylorSumAt ψ x' = X.taylorSumAt φ x'
def FlatFrameAtMovingPoint [Families] : Prop := AllF fun {_ n _} Φ K _ _ => ∃ C, ∀ N (X : Tow Φ K N) (β : Fin n →₀ ℕ) i j, ∃ f : X.S, f.1 ∈ RegK Φ K ∧
  X.HasIntegralSize (C * (β.degree + 1) * Nat.log 2 (β.degree + 2)) f ∧ ∀ τ, f.1 τ = (∏ i, (β i).factorial : ℕ) *
    MvPowerSeries.coeff β (Φ.ser τ fun y => (Φ.per y * (Φ.per τ)⁻¹) i j)
def CurveProperty [Families] : Prop := AllF fun {_ n _} Φ K _ _ => ∀ (p : ℕ) [Fact p.Prime] (φ₀ : RegK Φ K →+* ℂ_[p]) (x₁ : ℂ_[p]) (L : IntermediateField ℚ⟮x₁⟯ ℂ_[p]),
  Transcendental ℚ x₁ → FiniteDimensional ℚ⟮x₁⟯ L → (∀ f, φ₀ f ∈ L) → ∃ (u : Polynomial ℤ) (C : ℕ) (ω : Module.Basis (Fin (Module.finrank ℚ⟮x₁⟯ L)) ℚ⟮x₁⟯ L),
    u ≠ 0 ∧ ∀ N (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) s f (w : L), φ.comp (Subring.inclusion X.le) = φ₀ → X.HasIntegralSize s f → φ f = w → ∀ i,
      ∃ P : Polynomial ℤ, Polynomial.aeval x₁ P = Polynomial.aeval x₁ u ^ (s + 1) * ((ω.repr w i : ℚ⟮x₁⟯) : ℂ_[p]) ∧
        P.natDegree ≤ C * (s + 1) ∧ ∀ k, |P.coeff k| ≤ 2 ^ (C * (s + 1))
def GalStmt [Families] : Prop := AllF fun {_ _ g} Φ K l _ => ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x, z ∈ Φ.T → Φ.fld z ≤ K → Φ.Good io z →
  Φ.Near io z x → ∀ σ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p], ∃ γ : Mx g ℤ_[l],
    (∀ γ', Φ.Sends (fun F => σ (Φ.val io z x F)) (Φ.val io z x) γ' ↔ γ' = γ) ∧ ∀ ν (X : Tow Φ K (l ^ ν)), ∃ s : X.G,
      X.r s = γ.map (PadicInt.toZModPow ν) ∧ ∀ f : X.S, σ (Φ.val io z x (ext Φ f)) = Φ.val io z x (ext Φ (s.1 f))

end MumfordTateTateForms.LG
namespace MumfordTateTateForms.LU
attribute [scoped instance high] MumfordTateTateForms.LG.Families.wide
end MumfordTateTateForms.LU
namespace TranscendenceDegreeOne.E
attribute [scoped instance high] MumfordTateTateForms.LG.Families.wide
end TranscendenceDegreeOne.E
