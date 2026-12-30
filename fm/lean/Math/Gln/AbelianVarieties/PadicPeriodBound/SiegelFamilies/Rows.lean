import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (Φ : Raw K₀ n g)
abbrev Lin (n g : ℕ) := (Fin n → ℂ) →ₗ[ℂ] Mat ℂ g
def nul (Ω : Mat ℂ g) (β : CharacteristicVector₂ (g + g)) : ℂ := thetaConstantWithChar Ω (ch β)
structure Std (Z : Lin n g) (c : Fin g → ℕ) : Prop where
  fin : FiniteDimensional ℚ K₀
  E_eq : Φ.E = StandardAlternatingMatrix₂ ℤ g
  rng : Function.Injective Z ∧ ∀ M, M ∈ Set.range Z ↔ M.IsSymm ∧ ∀ i j, c i ≠ c j → M i j = 0
  sieg : ∀ τ ∈ Φ.T, Sieg (Z τ) ∧ ∃ A : Mat ℂ g, Φ.P τ = A * NormalizedPeriodMatrix (Z τ)
  th : ∃ β : Φ.ι ≃ CharacteristicVector₂ (g + g), ∀ τ ∈ Φ.T, ∃ ν ≠ (0 : ℂ), ∀ i x, Φ.Ψ i (rc x) τ 0 = ν * X0 (Z τ) (β i) x
  full : ∀ φ : RegK Φ K₀ →+* ℂ, (∀ (f : RegK Φ K₀) (a : ℂ), a ∈ K₀ → f.1 = (fun _ => a) → φ f = a) → ∃ τ : Φ.T, ∀ f, φ f = f.1 τ
  sat : ∀ τ ∈ Φ.T, ∀ τ' (a : ℂ), Sieg (Z τ') → nul (Z τ') = a • nul (Z τ) → τ' ∈ Φ.T
  gen : ∀ (f : RegK Φ K₀) (τ₀ : Φ.T), ∃ (e : ℕ) (F H : MvPolynomial (CharacteristicVector₂ (g + g)) K₀), F.IsHomogeneous e ∧ H.IsHomogeneous e ∧
    MvPolynomial.aeval (nul (Z τ₀)) H ≠ 0 ∧ ∀ τ : Φ.T, f.1 τ * MvPolynomial.aeval (nul (Z τ)) H = MvPolynomial.aeval (nul (Z τ)) F
def BP (io : ℂ →+* ℂ_[p]) (Ω : Mat ℂ g) : Prop :=
  ∀ β β' : CharacteristicVector₂ (g + g), ∃ δ : CharacteristicVector₂ (g + g), ‖io (nul Ω β')‖ ≤ ‖io (nul Ω (β + δ + δ))‖
def Hom (z z' : Fin n → ℂ) (φ : Mx g ℤ) : Prop := ∃ A : Mat ℂ g, Φ.P z' * φ.map (↑) = A * Φ.P z
def bil (φ : Mx g ℤ) : Mx g ℤ := (φ * StandardAlternatingMatrix₂ ℤ g)ᵀ
def Lef (z : Fin n → ℂ) (e : TensorCoordinates₂ g k ℤ) : Prop := (fun s => (e s : ℚ)) ∈ Submodule.span ℚ {w : TensorCoordinates₂ g k ℚ |
  ∃ (π : Fin k × Bool ≃ Fin (2 * k)) (φ : Fin k → Mx g ℤ), (∀ t, Hom Φ z z (φ t)) ∧
    w = fun s => ∏ t, (bil (φ t) (s (π (t, false))) (s (π (t, true))) : ℚ)}
def Alg (z : Fin n → ℂ) : Prop := z ∈ Φ.T ∧ FiniteDimensional ℚ (Φ.fld z)
variable (io : ℂ →+* ℂ_[p])
def Jm (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Mx g ℂ_[p] := of fun i j => Φ.val io z x fun y => (Φ.per y * (Φ.per z)⁻¹) i j

def AllB (P : ∀ {K₀ n g}, Raw K₀ n g → Lin n g → ∀ (l : ℕ) [Fact l.Prime], Prop) : Prop :=
  ∀ K₀ n g (Φ : Raw K₀ n g) Z c l [Fact l.Prime], Std Φ Z c → Φ.Fam l → P Φ Z l

def ChartAt (g p : ℕ) [Fact p.Prime] : Prop := ∀ (l : ℕ) (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g), l.Prime → Odd l → l ≠ p → Sieg Ω → BP io.toRingHom Ω →
  ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _) (w : _), Std Φ Z 0 ∧ Φ.Fam l ∧ w ∈ Φ.T ∧ Z w = Ω ∧ Φ.Good io.toRingHom w
def ChartLarge : Prop := ∀ g, ∃ M, ∀ p [Fact p.Prime], M < p → ChartAt g p

def ModStmt : Prop := ∀ g (x : CharacteristicVector₂ (g + g) → ℂ), (∀ (e : ℕ) (F : MvPolynomial (CharacteristicVector₂ (g + g)) Qb), F.IsHomogeneous e →
  (∀ Ω, Sieg Ω → MvPolynomial.aeval (nul Ω) F = 0) → MvPolynomial.aeval x F = 0) → (∀ β, ∃ δ, x (β + δ + δ) ≠ 0) → ∃ Ω, ∃ a : ℂ, Sieg Ω ∧ x = a • nul Ω
def TorStmt : Prop := ∀ g (Ω Ω' : Mat ℂ g) (a : ℂ), Sieg Ω → Sieg Ω' → nul Ω' = a • nul Ω →
  ∃ (U : Mx g ℤ) (A : Mat ℂ g), IsSymplecticMatrix U ∧ NormalizedPeriodMatrix Ω * U.map (↑) = A * NormalizedPeriodMatrix Ω' ∧ ∀ β x, X0 Ω' β x = a * X0 Ω β (qr (zq U) *ᵥ x)
def FrobStmt : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ k (J : Type) [Finite J] z (e : J → TensorCoordinates₂ g k ℤ), (∀ i, Alg Φ (z i) ∧ Lef Φ (z i) (e i)) →
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, Φ.Frob K' z e

end MumfordTateTateForms.LG.LevelRing

namespace MumfordTateTateForms.LG.LevelRing
open Raw
abbrev MP (σ F : Type) [CommRing F] := MvPolynomial σ F
abbrev dm (g : ℕ) := g * (g + 1) / 2

section
variable {F σ : Type} [Field F] [Fintype σ] (S : Set (MP σ F))
def Zs : Set (σ → F) := {x | x ≠ 0 ∧ ∀ f ∈ S, MvPolynomial.eval x f = 0}
def Frm (k : Set F) : Prop := ∀ f ∈ S, (∃ e, f.IsHomogeneous e) ∧ ∀ d, f.coeff d ∈ k
def Van (f : MP σ F) : Prop := ∀ x ∈ Zs S, MvPolynomial.eval x f = 0
def Irr : Prop := (Zs S).Nonempty ∧ ∀ f h, Van S (f * h) → Van S f ∨ Van S h
def Smt (r : ℕ) (x : σ → F) : Prop :=
  Module.finrank F (Submodule.span F ((fun f i => MvPolynomial.eval x (MvPolynomial.pderiv i f)) '' S)) + r + 1 = Fintype.card σ
def Dm (r : ℕ) : Prop := ∃ t : Fin r → MP σ F, (∀ i, (t i).IsHomogeneous 1) ∧ Zs (S ∪ Set.range t) = ∅
end
def IX (g : ℕ) : Set (MP (CharacteristicVector₂ (g + g)) Qb) := {F | (∃ e, F.IsHomogeneous e) ∧ ∀ Ω : Mat ℂ g, Sieg Ω → MvPolynomial.aeval (nul Ω) F = 0}
def XC (g : ℕ) : Set (MP (CharacteristicVector₂ (g + g)) ℂ) := MvPolynomial.map (algebraMap Qb ℂ) '' IX g
def rat {g : ℕ} (Ω : Mat ℂ g) : Set ℂ := {x | ∃ β β', x = nul Ω β / nul Ω β'}
section
variable {g p : ℕ} [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g)
def Fn' : Prop := FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (io '' rat Ω))
def SheetPt : Prop := ∃ (e : ℕ) (ε : ℝ) (t : Fin (dm g) → MP (CharacteristicVector₂ (g + g)) ℂ_[p]), 0 < e ∧ 0 < ε ∧
  (∀ i, (t i).IsHomogeneous e ∧ MvPolynomial.eval (io ∘ nul Ω) (t i) = 0) ∧ ∀ x ∈ Zs (XC g),
    (∀ i, ‖MvPolynomial.eval (io ∘ x) (t i)‖ < ε * ‖io ∘ x‖ ^ e) → ∀ β β', ∃ δ, ‖io (x β')‖ ≤ ‖io (x (β + δ + δ))‖
def ChartPt : Prop := ∀ l : ℕ, l.Prime → Odd l → l ≠ p →
  ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _) (w : _), Std Φ Z 0 ∧ Φ.Fam l ∧ w ∈ Φ.T ∧ Z w = Ω ∧ Φ.Good io.toRingHom w
end
def SheetL : Prop := ∀ g, ∃ M, ∀ p [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g), M < p → Sieg Ω → BP io.toRingHom Ω → SheetPt io Ω
def Mem : Prop := AllB fun {K₀ _ _} Φ Z _ _ => ∀ w ∈ Φ.T, Φ.fld w = K₀ ⊔ IntermediateField.adjoin ℚ (rat (Z w))

def DepRow : Prop := ∀ g (t : Fin (dm g + 2) → CharacteristicVector₂ (g + g)), ∃ Q : MP (Fin (dm g + 2)) Qb, Q ≠ 0 ∧ MvPolynomial.rename t Q ∈ IX g
def ParRow : Prop := ∀ (F σ : Type) [Field F] [IsAlgClosed F] [Fintype σ] (S : Set (MP σ F)) r, Frm S Set.univ → Irr S →
  (∀ t : Fin (r + 2) → σ, ∃ Q ≠ 0, Van S (MvPolynomial.rename t Q)) → Dm S (r + 1) ∧ ∀ e h, h.IsHomogeneous e → ¬Van S h → Dm (insert h S) r
def UnitRow : Prop := ∀ (σ : Type) [Fintype σ] (S : Set (MP σ Qb)) r (t : Fin r → MP σ Qb), Frm (S ∪ Set.range t) Set.univ → Zs (S ∪ Set.range t) = ∅ →
  ∃ M, ∀ p [Fact p.Prime] (j : Qb →+* ℂ_[p]) (x : σ → ℂ_[p]), M < p → ‖x‖ = 1 → (∀ f ∈ S, f.eval₂ j x = 0) →
    ‖fun i => (t i).eval₂ j x‖ = 1
def LargeJoin : Prop := DepRow → ParRow → UnitRow → SheetL
def OpnRow : Prop := ∀ g (Ω : Mat ℂ g), Sieg Ω → ∀ U ∈ nhds Ω, ∀ᶠ x in nhds (nul Ω), x ∈ Zs (XC g) → ∃ Ω' ∈ U, Sieg Ω' ∧ ∃ a : ℂ, x = a • nul Ω'
def ImmRow : Prop := ∀ g (Ω W : Mat ℂ g) (c : ℂ), Sieg Ω → W.IsSymm → (∀ β, deriv (fun t : ℂ => nul (Ω + t • W) β) 0 = c * nul Ω β) → W = 0
def SmoRow : Prop := ∀ g (Ω : Mat ℂ g), Irr (XC g) ∧ (Sieg Ω → Smt (XC g) (dm g) (nul Ω))
def SmoJoin : Prop := ModStmt → OpnRow → ImmRow → DepRow → ParRow → SmoRow
def AllV (P : ∀ {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ], Subfield ℂ_[p] → Set (MP σ ℂ_[p]) → Set (MP σ ℂ_[p]) → ℕ → (σ → ℂ_[p]) → Prop) : Prop :=
  ∀ p [Fact p.Prime] (σ : Type) [Fintype σ] (k : Subfield ℂ_[p]) (S J : Set (MP σ ℂ_[p])) r x₀, S ⊆ J → Frm J k → Irr S → ¬Dm S r →
    (∀ x ∈ Zs S \ Zs J, Smt S r x) → x₀ ∈ Zs S \ Zs J → (∀ i, x₀ i ∈ k) → P k S J r x₀
def BertRow : Prop := AllV fun {p _ σ _} k S J r x₀ => ∀ e ≥ 2, ∀ ε > (0 : ℝ), ∀ t : Fin r → MP σ ℂ_[p], Frm (Set.range t) k →
  (∀ i, (t i).IsHomogeneous e ∧ MvPolynomial.eval x₀ (t i) = 0) → ∃ t' : Fin r → MP σ ℂ_[p], Frm (Set.range t') k ∧
    (∀ i, (t' i).IsHomogeneous e ∧ MvPolynomial.eval x₀ (t' i) = 0 ∧ ∀ d, ‖(t' i - t i).coeff d‖ < ε) ∧
    ∀ x ∈ Zs (S ∪ Set.range t'), x ∉ Zs J ∧ Smt (S ∪ Set.range t') 0 x
def LawRow : Prop := ∀ g (Ω : Mat ℂ g) (c : ℂ) (σ : ℂ ≃+* ℂ) (N : ℕ), Sieg Ω → c ≠ 0 → N ≠ 0 → σ (ee (1 / 32)) = ee (1 / 32) →
  (∀ β, σ (c * nul Ω β) = c * nul Ω β) → ∃ U : Mx g ℤ, (∀ m β, σ (c * X0 Ω β (rr N m)) = c * X0 Ω β (rr N (U *ᵥ m))) ∧
    ∀ m m', σ (exp (2 * Real.pi * I * IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) (rq N m) (zc m'))) = exp (2 * Real.pi * I * IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) (rq N (U *ᵥ m)) (zc (U *ᵥ m')))
def DilRow : Prop := LawRow → ModStmt → TorStmt → SmoRow → BertRow → ∀ g p [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g), p ≠ 2 → Sieg Ω →
  BP io.toRingHom Ω → SheetPt io Ω → ChartPt io Ω

structure Dat (A : Type) [CommRing A] (n g : ℕ) (κ : Type) where
  L : Subring A
  B : Set κ → Subring A
  G : Set κ → Subring A
  u : κ → κ → A
  ph : κ → Fin g → A
  d : Fin (g + g) → Derivation ℤ A A
  D : Fin n → Derivation ℤ A A
  c : Fin n → Mx g A
  y : Fin n → A
abbrev zi {g : ℕ} (k : Fin g) : Fin (g + g) := Fin.castAdd g k
abbrev wi {g : ℕ} (k : Fin g) : Fin (g + g) := Fin.natAdd g k
section
variable {A κ : Type} [CommRing A] {n g : ℕ}
def chB (L : Subring A) (u : κ → κ → A) (s : Set κ) : Subring A := Subring.closure (L ∪ {x | ∃ i ∈ s, ∃ j, x = u i j})
def chG (B : Subring A) (ph : κ → Fin g → A) (s : Set κ) : Subring A := Subring.closure (B ∪ {x | ∃ i ∈ s, ∃ k, x = ph i k})
variable (L : Subring A) (B : Set κ → Subring A) (ph : κ → Fin g → A)
def H0 : Prop := ∀ x, (∀ i, x ∈ B {i}) → x ∈ L
def H1 : Prop := ∀ v : κ → A, (∀ i j, v i - v j ∈ B {i, j}) → ∃ (a : Fin g → L) (e : A), ∀ i, v i - e - ∑ k, a k * ph i k ∈ B {i}
def I1 : Prop := ∀ (a : Fin g → L) (e : A), (∀ i, e + ∑ k, a k * ph i k ∈ B {i}) → a = 0
def I2 : Prop := ∀ (N : Mat L g) (v : κ → A), Nᵀ = -N → (∀ i j, v i - v j + ∑ k, ∑ l, N k l * ph i k * (ph i l - ph j l) ∈ B {i, j}) → N = 0
def Coh : Prop := H0 L B ∧ H1 L B ph ∧ I1 L B ph ∧ I2 L B ph
namespace Dat
variable (X : Dat A n g κ)
def Gen : Prop := (∀ s, X.B s = chB X.L X.u s ∧ X.G s = chG (X.B s) X.ph s) ∧ X.G Set.univ = ⊤
structure Rules : Prop where
  coc : Nonempty κ ∧ (∀ i, X.u i i = 1) ∧ ∀ i j k, X.u i j * X.u j k = X.u i k
  com : (∀ s t x, X.d s (X.d t x) = X.d t (X.d s x)) ∧ (∀ s t x, X.D s (X.D t x) = X.D t (X.D s x)) ∧
    ∀ ν s x, X.D ν (X.d s x) = X.d s (X.D ν x) - ∑ t, X.c ν t s * X.d t x
  base : (∀ s, ∀ x ∈ X.L, X.d s x = 0) ∧ ∀ ν, (∀ x ∈ X.L, X.D ν x ∈ X.L) ∧ (∀ s t, X.c ν s t ∈ X.L) ∧ X.y ν ∈ X.L ∧ ∀ μ, X.D ν (X.y μ) = if ν = μ then 1 else 0
  du : ∀ i j k, X.d (wi k) (X.u i j) = 0 ∧ X.d (zi k) (X.u i j) = X.u i j * (X.ph j k - X.ph i k) ∧ X.d (zi k) (X.u i j) ∈ X.B {i}
  dph : ∀ i k l, X.d (wi k) (X.ph i l) = (if k = l then -1 else 0) ∧ X.d (zi k) (X.ph i l) = X.d (zi l) (X.ph i k) ∧ X.d (zi k) (X.ph i l) ∈ X.B {i}
  hor : ∀ ν i, (∀ k, X.D ν (X.ph i k) ∈ X.G {i}) ∧ ∀ j, X.D ν (X.u i j) + ∑ k, ∑ l, X.c ν (zi k) (wi l) * X.ph i l * X.d (zi k) (X.u i j) ∈ X.B {i}
def Om [Fintype κ] (q : ℕ) : Prop := ∀ i, ∃ b : Fin g → κ → X.B {i}, (∀ k l, ∑ j, b l j * X.d (zi k) (X.u i j) = if k = l then 1 else 0) ∧
  ∀ (M : Type) [CommRing M] (f : X.B {i} →+* M) (δ : X.B {i} →+ M), (q : M) = 0 → (∀ x x', δ (x * x') = f x * δ x' + f x' * δ x) →
    (∀ x, x.1 ∈ X.L → δ x = 0) → ∃ a : Fin g → M, ∀ (x : X.B {i}) (x' : Fin g → X.B {i}), (∀ k, (x' k).1 = X.d (zi k) x) → δ x = ∑ k, a k * f (x' k)
def Smo [Fintype κ] : Prop := X.Om 0 ∧ ∀ i (h : X.L ≤ X.B {i}), (Subring.inclusion h).Smooth
def Tf (q : ℕ) : Prop := (∀ x : A, q * x = 0 → x = 0) ∧ (∀ x : A, q * x ∈ X.L → x ∈ X.L) ∧ (∀ s (x : A), s.Nonempty → q * x ∈ X.B s → x ∈ X.B s) ∧
  let π := Ideal.Quotient.mk (Ideal.span {(q : A)}); Coh (X.L.map π) (fun s => (X.B s).map π) fun i k => π (X.ph i k)
end Dat
def cob {N r : ℕ} {W : Type} [AddCommGroup W] (f : (Fin r ↪o Fin N) → W) : (Fin (r + 1) ↪o Fin N) → W :=
  fun t => ∑ j : Fin (r + 1), (-1 : ℤ) ^ (j : ℕ) • f ((Fin.succAboveOrderEmb j).trans t)
end
def Ser (free : Prop) (N r : ℕ) : Prop := ∀ (A W : Type) [CommRing A] [AddCommGroup W] [Module A W] (L : Subring A) [IsNoetherianRing L]
  (x : Fin (N + 1) → Aˣ) (m : ℕ) (w : Fin m → W) (e : Fin m → ℤ), (free → AlgebraicIndependent L (fun i => (x i : A)) ∧ LinearIndependent A w) →
  let M := fun s : Set (Fin (N + 1)) => Submodule.span (chB L (fun i j => ((x j / x i : Aˣ) : A)) s) {v | ∃ i ∈ s, ∃ a, v = (x i ^ e a) • w a}
  ∃ (k : ℕ) (z : Fin k → (Fin (r + 1) ↪o Fin (N + 1)) → W), (∀ a, cob (z a) = 0 ∧ ∀ t : Fin (r + 1) ↪o Fin (N + 1), z a t ∈ M (Set.range t)) ∧
    ∀ f : (Fin (r + 1) ↪o Fin (N + 1)) → W, cob f = 0 → (∀ t : Fin (r + 1) ↪o Fin (N + 1), f t ∈ M (Set.range t)) → ∃ (a : Fin k → L) (h : (Fin r ↪o Fin (N + 1)) → W), (∀ t : Fin r ↪o Fin (N + 1), h t ∈ M (Set.range t)) ∧ f = ∑ i, a i • z i + cob h
def SerFree : Prop := ∀ N r, Ser True N r
def SerStep : Prop := ∀ N r, Ser True N r → Ser False N (r + 1) → Ser False N r
def SerRow : Prop := ∀ N r, Ser False N r

section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)
abbrev Tot (S : Set (Fin n → ℂ)) := {w : (Fin n → ℂ) × (Fin (g + g) → ℂ) // w.1 ∈ S ∧ ∀ i, Φ.Ψ i w.2 w.1 0 ≠ 0}
def tot {S} (f : Tot Φ S → ℂ) : (Fin n → ℂ) × (Fin (g + g) → ℂ) → ℂ := Function.extend Subtype.val f 0
structure Model (S : Set (Fin n → ℂ)) (O : Set ℂ) {n' : ℕ} (r : Fin n' → Fin n) (A : Subring (Tot Φ S → ℂ)) (X : Dat A n' g Φ.ι) : Prop where
  gen : X.Gen
  L_eq : X.L.map A.subtype = Subring.closure ({f | ∃ c ∈ O, f = fun _ => c} ∪ {f | ∃ h ∈ Φ.Reg, f = fun w => h w.1.1})
  val : ∀ w : Tot Φ S, (∀ i j, (X.u i j).1 w = Φ.Ψ j w.1.2 w.1.1 0 / Φ.Ψ i w.1.2 w.1.1 0) ∧
    (∀ i k, (X.ph i k).1 w = pd k (Φ.Ψ i w.1.2 w.1.1) 0 / Φ.Ψ i w.1.2 w.1.1 0) ∧ (∀ ν, (X.y ν).1 w = Φ.y w.1.1 (r ν)) ∧
    (∀ s f, (X.d s f).1 w = deriv (fun t : ℂ => tot Φ f.1 (w.1.1, w.1.2 + (t / (2 * Real.pi * I)) • (Φ.per w.1.1)⁻¹ *ᵥ Pi.single s 1)) 0) ∧
    ∀ ν, (∀ f, (X.D ν f).1 w = partialDerivAt (r ν) (fun ξ => tot Φ f.1 (Φ.sec w.1.1 ξ, w.1.2)) 0) ∧
      ∀ i j, partialDerivAt (r ν) (fun ξ => Φ.per (Φ.sec w.1.1 ξ) i j) 0 = ∑ s, (X.c ν i s).1 w * Φ.per w.1.1 s j
def Th (z : Fin n → ℂ) (e : ℕ) : Set ((Fin g → ℂ) → ℂ) := {f | Differentiable ℂ f ∧ ∀ (m : Fin (g + g) → ℤ) v,
  f (v + Φ.P z *ᵥ zc (4 • m)) = exp (e * ((Φ.η z *ᵥ zc (4 • m)) ⬝ᵥ (v + Φ.P z *ᵥ zc (2 • m)))) * f v}
def frm (z : Fin n → ℂ) (F : MP Φ.ι ℂ) : (Fin g → ℂ) → ℂ := fun v => MvPolynomial.eval (fun i => Φ.θ i z v) F
def dRm (z : Fin n → ℂ) (φ : Mx g ℤ) : Mx g ℂ := Φ.per z * φ.map ((↑) : ℤ → ℂ) * (Φ.per z)⁻¹
def Tup (z : Fin n → ℂ) (a : Mat ℂ g) (O : Set ℂ) : Prop := ∃ (e s : ℕ) (H : Fin s → Φ.ι → MP Φ.ι ℂ),
  (∀ t i, (H t i).IsHomogeneous e ∧ (∀ d, (H t i).coeff d ∈ O) ∧ ∀ j v, frm Φ z (H t i) v * Φ.θ j z (a *ᵥ v) = frm Φ z (H t j) v * Φ.θ i z (a *ᵥ v)) ∧
  ∀ v, ∃ t i, frm Φ z (H t i) v ≠ 0
abbrev PD (g : ℕ) (κ : Type) := ∀ {A : Type} [CommRing A] {n' : ℕ}, Dat A n' g κ → Prop
def Fa (O : Set ℂ) (P : PD g Φ.ι) : Prop := ∀ A X, Model Φ Φ.T O id A X → P X
def Fi (z : Fin n → ℂ) (O : Set ℂ) (P : PD g Φ.ι) : Prop := ∀ A X, Model Φ {z} O Fin.elim0 A X → P X
def Both (O : IntermediateField ℚ ℂ → ℕ → Set ℂ) (P : ℕ → PD g Φ.ι) : Prop := ∀ K ≥ K₀, FiniteDimensional ℚ K →
  (∃ M ≠ 0, ∀ M' ≠ 0, M ∣ M' → Fa Φ (O K M') (P M')) ∧ ∀ z ∈ Φ.T, Φ.fld z ≤ K → ∃ M ≠ 0, ∀ M' ≠ 0, M ∣ M' → Fi Φ z (O K M') (P M')
end
def HeatRow : Prop := AllB fun {_ n g} Φ _ _ _ => (∀ z ∈ Φ.T, ∀ i, Φ.θ i z ∈ Th Φ z 1) ∧ ∀ ν, ∃ (α : Fin g × Fin g → Φ.Reg) (c : Fn n), ∀ y ∈ Φ.T, ∀ i x,
  partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 = c y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0
def DerRow : Prop := AllB fun Φ _ _ _ => ∀ O, (∃ A X, Model Φ Φ.T O id A X) ∧ Fa Φ O (fun X => X.Rules) ∧
  ∀ z ∈ Φ.T, (∃ A X, Model Φ {z} O Fin.elim0 A X) ∧ Fi Φ z O fun X => X.Rules
def DimRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ z ∈ Φ.T, ∀ e ≠ 0, Module.finrank ℂ (Submodule.span ℂ (Th Φ z e)) = (16 * e) ^ g
def SpanRow : Prop := AllB fun Φ _ _ _ => ∀ z ∈ Φ.T, ∀ r, Th Φ z (2 ^ r) = frm Φ z '' {F | F.IsHomogeneous (2 ^ r)}
def RelRow : Prop := AllB fun Φ _ _ _ => ∀ z ∈ Φ.T, ∀ r F, F.IsHomogeneous (2 ^ r) → frm Φ z F = 0 → F ∈ Submodule.span ℂ
  {F' | ∃ H : _ → MP Φ.ι ℂ, F' = H z ∧ (∀ d, (fun y => (H y).coeff d) ∈ Φ.Reg) ∧ ∀ y ∈ Φ.T, (H y).IsHomogeneous (2 ^ r) ∧ frm Φ y (H y) = 0}
def FlRow : Prop := AllB fun Φ _ _ _ => Both Φ (fun K _ => K) fun _ _ _ _ X => ∀ s (h : X.L ≤ X.B s), (Subring.inclusion h).Flat
def ChowRow : Prop := AllB fun Φ _ _ _ => ∀ z ∈ Φ.T, ∀ x ∈ Zs {F | (∃ e, F.IsHomogeneous e) ∧ frm Φ z F = 0}, ∃ v, ∃ a : ℂ, ∀ i, x i = a * Φ.θ i z v
def JacRow : Prop := ∀ (K B : Type) [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B] (r : ℕ)
  (δ : Fin r → Derivation K B B), Algebra.trdeg K B = r → (∀ J : Ideal B, (∀ i, ∀ x ∈ J, δ i x ∈ J) → J = ⊥ ∨ J = ⊤) →
  Submodule.span B (Set.range fun x i => δ i x) = ⊤ → Algebra.Smooth K B ∧ Submodule.span B (Set.range δ) = ⊤
def SiegelFamiliesDef4 : Prop := AllB fun Φ _ _ _ => Both Φ (fun K _ => K) fun _ _ _ _ X => X.Smo
def SiegelFamiliesDef5 : Prop := AllB fun Φ _ _ _ => Both Φ (fun K M => IntegersAwayFrom₂ K M) fun _ _ _ _ X => X.Smo
def dbar {g : ℕ} (k : Fin g) (f : (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) : ℂ := (fderiv ℝ f v (Pi.single k 1) + I * fderiv ℝ f v (Pi.single k I)) / 2
def DbarRow : Prop := ∀ g (P : Matrix (Fin g) (Fin (g + g)) ℂ), (∀ v, ∃ x, P *ᵥ rc x = v) →
  let Q := fun f : (Fin g → ℂ) → ℂ => ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ m v, f (v + P *ᵥ zc m) = f v
  ∀ f : Fin g → (Fin g → ℂ) → ℂ, (∀ k, Q (f k)) → (∀ a, (∀ v, ∑ k, dbar k (f k) v = a) → a = 0) ∧
    ((∀ k l, dbar k (f l) = dbar l (f k)) → ∃ (a : Fin g → ℂ) (h : _), Q h ∧ ∀ k v, f k v = a k + dbar k h v)
def SiegelFamiliesDef1 : Prop := AllB fun Φ _ _ _ => ∀ z ∈ Φ.T, Fi Φ z Set.univ fun X => H0 X.L X.B ∧ H1 X.L X.B X.ph
def SiegelFamiliesDef2 : Prop := AllB fun Φ _ _ _ => ∀ z ∈ Φ.T, Fi Φ z Set.univ fun X => I1 X.L X.B X.ph ∧ I2 X.L X.B X.ph
def SiegelFamiliesDef3 : Prop := AllB fun Φ _ _ _ => Both Φ (fun K _ => K) fun _ _ _ _ X => Coh X.L X.B X.ph
def TfRow : Prop := AllB fun Φ _ _ _ => Both Φ (fun K M => IntegersAwayFrom₂ K M) fun M _ _ _ X => ∀ q : ℕ, q.Prime → ¬q ∣ M → X.Tf q
def TupRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ z ∈ Φ.T, ∀ (φ : Mx g ℤ) a, Φ.P z * φ.map (↑) = a * Φ.P z → Tup Φ z a Set.univ
def FldRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ z, Alg Φ z → ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
  ∀ (φ : Mx g ℤ) a, Φ.P z * φ.map (↑) = a * Φ.P z → Tup Φ z a K ∧ ∀ s t, dRm Φ z φ s t ∈ K

structure Amb (q : ℕ) [Fact q.Prime] (n g : ℕ) (κ : Type) : Type 1 where
  A : Type
  [nr : NormedCommRing A]
  [na : NormedAlgebra ℚ_[q] A]
  [cs : CompleteSpace A]
  [um : IsUltrametricDist A]
  X : Dat A n g κ
attribute [instance] Amb.nr Amb.na Amb.cs Amb.um
def mon {M : Type} {r : ℕ} (d : Fin r → M → M) (a : Fin r → ℕ) (x : M) : M := (List.finRange r).foldr (fun s => (d s)^[a s]) x
namespace Amb
variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] (Y : Amb q n g κ) (Y' : Amb q n' g κ)
def Sat (S : Subring Y.A) : Prop := IsClosed (S : Set Y.A) ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧ ∀ x : Y.A, ‖x‖ ≤ 1 → q * x ∈ S → x ∈ S
structure Ok : Prop where
  odd : q ≠ 2 ∧ ‖(1 : Y.A)‖ = 1 ∧ ∀ x : Y.A, ‖x‖ < 1 → ‖x‖ ≤ (q : ℝ)⁻¹
  rules : Y.X.Rules ∧ Y.X.Om q ∧ Coh Y.X.L Y.X.B Y.X.ph
  gen : ∀ s, Y.X.B s = (chB Y.X.L Y.X.u s).topologicalClosure ∧ Y.X.G s = (chG (Y.X.B s) Y.X.ph s).topologicalClosure
  sat : Y.Sat Y.X.L ∧ ∀ s, s.Nonempty → Y.Sat (Y.X.B s) ∧ Y.Sat (Y.X.G s) ∧ ∀ x ∈ Y.X.G s, (∀ k, Y.X.d (wi k) x = 0) → x ∈ Y.X.B s
  tf : ∀ (a : Fin g → Y.X.L) (e : Y.A), ‖e‖ ≤ 1 → (∀ i, ∃ b ∈ Y.X.B {i}, ‖e + ∑ k, a k * Y.X.ph i k - b‖ < 1) → (∀ k, ‖(a k).1‖ < 1) ∧ ∃ c ∈ Y.X.L, ‖e - c‖ < 1
  bd : ∀ x, (∀ s, ‖Y.X.d s x‖ ≤ ‖x‖) ∧ ∀ ν, ‖Y.X.D ν x‖ ≤ ‖x‖
  top : ∀ x, ‖x‖ ≤ 1 → x ∈ (Subring.closure (Y.X.G Set.univ ∪ {v | ‖v‖ ≤ 1 ∧ ∃ w ∈ Y.X.B Set.univ, v * w = 1})).topologicalClosure
abbrev Hm := Y.A →+* Y'.A
def dp {r : ℕ} (t : Fin r → Y.A) (a : Fin r → ℕ) : Y.A := ((∏ s, (a s).factorial : ℕ) : ℚ_[q])⁻¹ • ∏ s, t s ^ a s
variable {Y Y'}
def Jac (F : Hm Y Y') (M : Mx g Y'.A) : Prop := ∀ x t, Y'.X.d t (F x) = ∑ s, F (Y.X.d s x) * M s t
def Mp (F : Hm Y Y') : Prop := (∀ x, ‖F x‖ ≤ ‖x‖) ∧ ∀ x ∈ Y.X.L, F x ∈ Y'.X.L
def Cg (F F' : Hm Y Y') : Prop := (∀ x ∈ Y.X.L, F x = F' x) ∧ ∀ i j, ‖F (Y.X.u i j) - F' (Y.X.u i j)‖ < 1
def Sml (t : Fin (g + g) → Y'.A) : Prop := ‖t‖ ≤ 1 ∧ ∀ k, ‖t (zi k)‖ < 1
def Sh (F F' : Hm Y Y') (t : Fin (g + g) → Y'.A) : Prop := Sml t ∧ ∀ x, HasSum (fun a => Y'.dp t a * F (mon (fun s => Y.X.d s) a x)) (F' x)
def dM (h : Fin (g + g) → Y'.A) : Mx g Y'.A := of fun s t => Y'.X.d t (h s)
section
variable {α : Type} (i : α → κ) (V : α → Subring Y'.A) (F : α → Hm Y Y')
def Cov : Prop := Nonempty α ∧ (∀ a, Y'.Sat (V a)) ∧ ∀ x, (∀ a, x ∈ V a) → ∀ j, x ∈ Y'.X.G {j}
def Sys : Prop := ∀ a, Mp (F a) ∧ (∀ x ∈ Y.X.G {i a}, F a x ∈ V a) ∧ ∀ b, Cg (F a) (F b)
def Wit (T : Mx g Y'.A) (h : α → Fin (g + g) → Y'.A) : Prop :=
  (∀ s t, T s t ∈ Y'.X.L) ∧ ∀ a, (∀ s, h a s ∈ V a) ∧ Jac (F a) (T + dM (h a)) ∧ ∀ b, Sh (F a) (F b) (h b - h a)
end
def Has (F : κ → Hm Y Y) (T : Mx g Y.A) : Prop := Sys id (fun i => Y.X.G {i}) F ∧ ∃ h, Wit (fun i => Y.X.G {i}) F T h
def Fr (F : κ → Hm Y Y) : Prop := Sys id (fun i => Y.X.G {i}) F ∧ ∀ i, (∀ k, F i (Y.X.ph i k) = 0) ∧ (∀ x ∈ Y.X.B {i}, F i x ∈ Y.X.B {i}) ∧
  ∀ x ∈ Y.X.B Set.univ, ‖F i x - x ^ q‖ < 1
def Nor (F : κ → Hm Y Y) (T : Mx g Y.A) (h : κ → Fin (g + g) → Y.A) : Prop := Wit (fun i => Y.X.G {i}) F T h ∧
  (∀ k l, ‖T (zi k) (wi l)‖ < 1) ∧ ∀ i, Sml (h i) ∧ ∀ s, h i s - ∑ k, T s (wi k) * Y.X.ph i k ∈ Y.X.B {i}
variable (Y)
def P0 (s : Set κ) (ρ : ℝ) : Set Y.A := {x | ∀ i ∈ s, ∃ b : (Fin g → ℕ) → Y.X.B s, ‖(b 0).1‖ ≤ ρ ∧ HasSum (fun a => b a * Y.dp (fun k => q * Y.X.ph i k) a) x}
def PQ (s : Set κ) : Set Y.A := {x | ∃ N : ℕ, q ^ N * x ∈ Y.P0 s 1}
def Jt (F : Hm Y Y) (t : Fin n → Y.A) : Mx g Y.A := of fun i j =>
  ∑' a, Y.dp t a * F (mon (fun ν (N : Mx g Y.A) => N.map (Y.X.D ν) + N * Y.X.c ν) a 1 i j)
def Lv {v : Type} (γ : v → Y.A) (m D : ℕ) (s : Set κ) (x : Y.A) : Prop := ∃ P : MP (s × κ) (MP v ℤ), (∀ d, (P.coeff d).totalDegree ≤ D) ∧
  ‖x - P.eval₂ (MvPolynomial.aeval γ).toRingHom fun t => Y.X.u t.1 t.2‖ ≤ ((q : ℝ) ^ m)⁻¹
structure Hat {A Λ : Type} [CommRing A] [CommRing Λ] (X : Dat A n g κ) (H : A) (ρ : X.L →+* Λ) (π : A →+* Y.A) (e : Λ ≃+* Y.X.L) : Prop where
  ok : Y.Ok
  map : (∀ x : X.L, π x = e (ρ x)) ∧ (∀ i j, π (X.u i j) = Y.X.u i j) ∧ (∀ i k, π (X.ph i k) = Y.X.ph i k) ∧ (∀ s x, π (X.d s x) = Y.X.d s (π x)) ∧
    (∃ v, ‖v‖ ≤ 1 ∧ v * π H = 1) ∧ ∀ ν, (∀ x, π (X.D ν x) = Y.X.D ν (π x)) ∧ (X.c ν).map π = Y.X.c ν ∧ π (X.y ν) = Y.X.y ν
  univ : ∀ n' (Z : Amb q n' g κ) (f : A →+* Z.A) (f' : Λ →+* Z.A), (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖f' x‖ ≤ 1) → (∀ x : X.L, f x = f' (ρ x)) →
    (∃ v, ‖v‖ ≤ 1 ∧ v * f H = 1) → ∃ F : Hm Y Z, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ F.comp π = f ∧ ∀ x, F (e x) = f' x
  chart : ∀ i m (M : Type) [CommRing M] (f : X.B {i} →+* M) (f' : Λ →+* M), (q : M) ^ m = 0 → (∀ (x : X.L) h, f ⟨x, h⟩ = f' (ρ x)) →
    ∃ F : Y.X.B {i} →+* M, (∀ (x : X.B {i}) h, F ⟨π x, h⟩ = f x) ∧ ∀ x h, F ⟨e x, h⟩ = f' x
end Amb
def All2 (P : ∀ {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ], Amb q n g κ → Amb q n' g κ → Prop) : Prop :=
  ∀ q n n' g [Fact q.Prime] (κ : Type) [Fintype κ] (Y : Amb q n g κ) (Y' : Amb q n' g κ), Y.Ok → Y'.Ok → P Y Y'
def ExpRow : Prop := All2 fun Y Y' => ∀ F : Amb.Hm Y Y', Amb.Mp F → ∀ t, Amb.Sml t → ∃ F', Amb.Mp F' ∧ Amb.Cg F F' ∧ Amb.Sh F F' t
def AddRow : Prop := All2 fun Y Y' => ∀ (F F' : Amb.Hm Y Y') t, Amb.Mp F → Amb.Sh F F' t → (∀ F'' t', Amb.Sh F' F'' t' → Amb.Sh F F'' (t + t')) ∧
  (∀ t', Amb.Sh F F' t' → t' = t) ∧ ∀ M, Amb.Jac F M → Amb.Jac F' (M + Amb.dM t)
def TayRow : Prop := All2 fun Y Y' => ∀ (F F' : Amb.Hm Y Y') i (V : Subring Y'.A), Amb.Mp F → Amb.Mp F' → Y'.Sat V → (∀ x ∈ Y.X.G {i}, F x ∈ V ∧ F' x ∈ V) →
  (Amb.Cg F F' → ∃ t, Amb.Sh F F' t ∧ ∀ s, t s ∈ V) ∧ (∃! M, Amb.Jac F M) ∧ ∀ M, Amb.Jac F M → (∀ s, ∀ x ∈ V, Y'.X.d s x ∈ V) → ∀ s t, M s t ∈ V
def UniRow : Prop := All2 fun {_ _ _ _ _ κ _} Y Y' => ∀ (α : Type) (i : α → κ) V (F F' : α → Amb.Hm Y Y') T T' h h', Amb.Cov V → Amb.Sys i V F → Amb.Sys i V F' →
  (∀ a, Amb.Cg (F a) (F' a)) → Amb.Wit V F T h → Amb.Wit V F' T' h' → T = T'
def ExRow : Prop := All2 fun {_ _ _ _ _ κ _} Y _ => ∀ F : κ → Amb.Hm Y Y, Amb.Fr F → ∃ T h, Amb.Nor F T h
def HorRow : Prop := All2 fun {_ _ _ _ _ κ _} Y _ => ∀ (F : κ → Amb.Hm Y Y) T i ν, Amb.Has F T →
  (∀ x ∈ Y.X.L, Y.X.D ν (F i x) = ∑ μ, Y.X.D ν (F i (Y.X.y μ)) * F i (Y.X.D μ x)) →
  T.map (Y.X.D ν) + T * Y.X.c ν = ∑ μ, Y.X.D ν (F i (Y.X.y μ)) • ((Y.X.c μ).map (F i) * T)
def MovRow : Prop := All2 fun {_ n _ _ _ κ _} Y _ => ∀ (F : κ → Amb.Hm Y Y) T (t : Fin n → Y.A), Amb.Has F T → ‖t‖ < 1 → (∀ ν, t ν ∈ Y.X.L) →
  ∃ F' : κ → Amb.Hm Y Y, ∀ i, (∀ x, HasSum (fun a => Y.dp t a * F i (mon (fun ν => Y.X.D ν) a x)) (F' i x)) ∧ Amb.Has F' (Y.Jt (F i) t * T)
def NatRow : Prop := All2 fun {_ _ _ _ _ κ _} Y Y' => ∀ (α : Type) (i j : α → κ) (V : α → Subring Y'.A) (φ : Amb.Hm Y Y') N (F : κ → Amb.Hm Y Y) (F' : κ → Amb.Hm Y' Y') T T', Amb.Cov V → Amb.Mp φ → Amb.Jac φ N →
  (∀ s t, N s t ∈ Y'.X.L) → (∀ k l, N (zi k) (wi l) = 0) → Amb.Has F T → Amb.Has F' T' → (∀ a, Y'.X.G {j a} ≤ V a ∧ (∀ x ∈ V a, F' (j a) x ∈ V a) ∧
    (∀ x ∈ Y.X.G {i a}, φ x ∈ V a) ∧ Amb.Cg (φ.comp (F (i a))) ((F' (j a)).comp φ)) → ∀ k, N.map (F' k) * T' = T.map φ * N
def PdRow : Prop := All2 fun {q _ _ g _ _ _} Y _ => ∀ s, s.Nonempty → (∃ S : Subring Y.A, (S : Set _) = Y.P0 s 1 ∧ IsClosed (S : Set Y.A) ∧ Y.X.B s ≤ S ∧
  ∀ t, ∀ x ∈ S, Y.X.d t x ∈ S) ∧ (∀ s' ⊇ s, ∀ ρ ≥ (q : ℝ)⁻¹, Y.P0 s ρ ⊆ Y.P0 s' ρ) ∧ ∀ f : Fin g → Y.A, (∀ k, f k ∈ Y.PQ s) →
    (∀ k l, Y.X.d (wi k) (f l) = Y.X.d (wi l) (f k)) → ∃ x ∈ Y.PQ s, ∀ k, Y.X.d (wi k) x = f k
def GluRow : Prop := All2 fun {q _ _ _ _ κ _} Y _ => ∀ (F : κ → Amb.Hm Y Y) T h, Amb.Fr F → Amb.Nor F T h → ∃ E : Amb.Hm Y Y, Amb.Mp E ∧ Amb.Jac E T ∧
  ∀ i, (∀ k, E (Y.X.ph i k) ∈ Y.PQ {i}) ∧ ∀ j, E (Y.X.u i j) * Y.X.u j i ^ q - 1 ∈ Y.P0 {i, j} (q : ℝ)⁻¹
def LogRow : Prop := All2 fun {q _ _ _ _ κ _} Y _ => ∀ w : κ → κ → Y.A, (∀ i j, w i j - 1 ∈ Y.P0 {i, j} (q : ℝ)⁻¹) → (∀ i j k, w i j * w j k = w i k) →
  ∃ v : κ → Y.A, ∀ i j, v i - v j ∈ Y.PQ {i, j} ∧ ∀ s, w i j * Y.X.d s (v i - v j) = Y.X.d s (w i j)
def CupRow : Prop := All2 fun {_ _ _ g _ κ _} Y _ => ∀ (N : Mx g Y.A) (f : κ → Fin (g + g) → Y.A) (v : κ → Y.A), (∀ s t, N s t ∈ Y.X.L) →
  (∀ i s, f i s ∈ Y.PQ {i} ∧ (∀ t, Y.X.d s (f i t) - Y.X.d t (f i s) = N s t) ∧ ∀ j, v i - v j ∈ Y.PQ {i, j} ∧ f i s - f j s = Y.X.d s (v i - v j)) → N = 0
def MulRow : Prop := All2 fun {q _ _ g _ κ _} Y _ => ∀ (F : κ → Amb.Hm Y Y) T, Amb.Fr F → Amb.Has F T → Tᵀ * StandardAlternatingMatrix₂ Y.A g * T = q • StandardAlternatingMatrix₂ Y.A g
def AllD (P : ∀ (q : ℕ) [Fact q.Prime] {n g : ℕ} {κ A Λ : Type} [Fintype κ] [CommRing A] [CommRing Λ] (X : Dat A n g κ), A → (X.L →+* Λ) → Prop) : Prop :=
  ∀ q [Fact q.Prime] n g (κ A Λ : Type) [Fintype κ] [CommRing A] [CommRing Λ] (X : Dat A n g κ) H (ρ : X.L →+* Λ), q ≠ 2 → X.Gen → X.Rules → X.Smo → X.Tf q →
    H ∈ X.B Set.univ → (∀ x, (q : A) ∣ H * x → (q : A) ∣ x) → ρ.Flat → IsAdicComplete (Ideal.span {(q : Λ)}) Λ → Nontrivial Λ → P q X H ρ
def HatRow : Prop := AllD fun q _ {n g κ _ Λ _ _ _} X H ρ => ∀ D : Fin n → Derivation ℤ Λ Λ, (∀ ν (x : X.L) h, D ν (ρ x) = ρ ⟨X.D ν x, h⟩) →
  (∀ ν μ x, D ν (D μ x) = D μ (D ν x)) → ∃ (Y : Amb q n g κ) (π : _) (e : Λ ≃+* Y.X.L), Y.Hat X H ρ π e ∧ ∀ ν x, Y.X.D ν (e x) = e (D ν x)
def LiftRow : Prop := AllD fun q _ {n g κ _ Λ _ _ _} X H ρ => ∀ (Y : Amb q n g κ) π (e : Λ ≃+* Y.X.L) (σ : Λ →+* Λ), Y.Hat X H ρ π e → (∀ x, (q : Λ) ∣ σ x - x ^ q) →
  ∃ F : κ → Amb.Hm Y Y, Amb.Fr F ∧ ∀ i x, F i (e x) = e (σ x)
def AllH (P : ∀ {q n g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] (Y : Amb q n g κ), (Fin n ⊕ Bool → Y.A) → ℕ → ℕ → Prop) : Prop :=
  AllB fun {K₀ n g} Φ _ _ _ => ∀ M ≠ 0, ∀ (A : Subring (Tot Φ Φ.T → ℂ)) (X : Dat A n g Φ.ι) (a : Bool → A), Model Φ Φ.T (IntegersAwayFrom₂ K₀ M) id A X → X.Smo →
    (∀ w, (a true).1 w = Φ.a w.1.1 ∧ (a false).1 w = (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) → ∀ m, ∃ C, ∀ q [Fact q.Prime] (j : ℂ →+* ℂ_[q])
    (Λ : Type) [CommRing Λ] (ρ : X.L →+* Λ) (Y : Amb q n g Φ.ι) (π : A →+* Y.A) e, C ≤ q → (∀ c ∈ K₀, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) → Y.Hat X 1 ρ π e →
    (∀ N : ℕ, (∀ x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧ ∀ x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ Ideal.span {x' : X.L | ∃ c, ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹ ∧ x'.1.1 = fun _ => c}) →
    P Y (Sum.elim Y.X.y (π ∘ a)) m C
def NewRow : Prop := AllH fun {q _ _ _ κ _} Y γ m C => ∃ F : κ → Amb.Hm Y Y, Amb.Fr F ∧ ∀ i, (∀ ν, F i (Y.X.y ν) = Y.X.y ν ^ q) ∧
  (∀ v, Y.Lv γ m (C * q) {i} (F i (γ v))) ∧ ∀ j, Y.Lv γ m (C * q) {i} (F i (Y.X.u i j))
def UnvRow : Prop := AllH fun {_ _ _ _ κ _} Y γ m C => ∀ (F : κ → Amb.Hm Y Y) D, Amb.Fr F → (∀ i, (∀ v, Y.Lv γ m D {i} (F i (γ v))) ∧ ∀ j, Y.Lv γ m D {i} (F i (Y.X.u i j))) →
  ∀ i, (∀ M, Amb.Jac (F i) M → ∀ s t, Y.Lv γ m (C * (D + 1)) {i} (M s t)) ∧ ∀ j t, Amb.Sh (F i) (F j) t → ∀ s, Y.Lv γ m (C * (D + 1)) {i, j} (t s)
def StarRow : Prop := AllH fun {_ _ g _ κ _} Y γ m C => ∀ D, (∀ x, (∀ i, Y.Lv γ m D {i} x) → Y.Lv γ m (D + C) ∅ x) ∧
  (∀ i k x, Y.Lv γ m D {i} x → Y.Lv γ m (D + C) {i} (Y.X.d (zi k) x)) ∧ ∀ v : κ → Y.A, (∀ i j, Y.Lv γ m D {i, j} (v i - v j)) →
    ∃ (a : Fin g → Y.A) (e : Y.A), (∀ k, Y.Lv γ m (D + C) ∅ (a k)) ∧ ∀ i, Y.Lv γ m (D + C) {i} (v i - e - ∑ k, a k * Y.X.ph i k)
def DegRow : Prop := AllH fun {q _ _ _ κ _} Y γ m C => ∃ (F : κ → Amb.Hm Y Y) (T : _), Amb.Fr F ∧ Amb.Has F T ∧ (∀ i ν, F i (Y.X.y ν) = Y.X.y ν ^ q) ∧
  ∀ s t, Y.Lv γ m (C * q) ∅ (T s t)
def EndRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ z (K : IntermediateField ℚ ℂ) M (A : Subring (Tot Φ {z} → ℂ)) (X : Dat A 0 g Φ.ι) (φ : Mx g ℤ) (a : Mat ℂ g), Alg Φ z → FiniteDimensional ℚ K → Φ.fld z ≤ K → M ≠ 0 →
  Model Φ {z} (IntegersAwayFrom₂ K M) Fin.elim0 A X → φ.det ≠ 0 → Φ.P z * φ.map (↑) = a * Φ.P z → Tup Φ z a K → (∀ s t, dRm Φ z φ s t ∈ K) → ∃ C, ∀ q [Fact q.Prime]
    (j : ℂ →+* ℂ_[q]) (ρ : X.L →+* ℤ_[q]) (Y : Amb q 0 g Φ.ι) π (e : ℤ_[q] ≃+* Y.X.L) (F : Φ.ι → Amb.Hm Y Y) (T : Mx g ℤ_[q]), C ≤ q → (∀ (x : X.L) w, algebraMap ℚ_[q] ℂ_[q] (ρ x) = j (x.1.1 w)) →
    Y.Hat X 1 ρ π e → Amb.Fr F → Amb.Has F (T.map fun x => (e x).1) → Commute ((dRm Φ z φ).map j) (T.map fun x => algebraMap ℚ_[q] ℂ_[q] x)
section
variable {n g q : ℕ} [Fact q.Prime]
abbrev PS (n q : ℕ) [Fact q.Prime] := MvPowerSeries (Fin n) ℂ_[q]
def Dsc (J : Mx g (PS n q)) : Prop := ∃ (T J' : Mx g (PS n q)) (s : ℂ_[q] →+* ℂ_[q]), (∀ x, ‖s x‖ = ‖x‖) ∧ (∀ i j d, ‖MvPowerSeries.coeff d (T i j)‖ ≤ 1 ∧
  MvPowerSeries.coeff (q • d) (J' i j) = s (MvPowerSeries.coeff d (J i j)) ∧ ((∀ d', d ≠ q • d') → MvPowerSeries.coeff d (J' i j) = 0) ∧
  (d.degree < q → ‖MvPowerSeries.coeff d (J i j)‖ ≤ 1)) ∧ Tᵀ * StandardAlternatingMatrix₂ _ g * T = q • StandardAlternatingMatrix₂ _ g ∧
  T * J = J' * T.map fun f => MvPowerSeries.C (MvPowerSeries.coeff 0 f)
end
def DscRow : Prop := AllB fun Φ _ _ _ => ∀ z, Alg Φ z → ∃ C, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q →
  Dsc (of fun s t => MvPowerSeries.map j (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) s t))
def CntRow : Prop := ∀ n g q [Fact q.Prime] (J : Mx g (PS n q)), Dsc J → ∀ i j d, ‖MvPowerSeries.coeff d (J i j)‖ ≤ (d.degree + 2) ^ 2
def Slow2 : Prop := AllB fun Φ _ _ _ => ∀ z, Alg Φ z → ∃ C, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → Φ.Good j z ∧ Φ.Slow j 2 z
def CoreRow : Prop := AllB fun {_ n g} Φ _ _ _ => ∀ (J : Type) [Finite J] (z : J → Fin n → ℂ), (∀ i, Alg Φ (z i)) → ∃ K : IntermediateField ℚ ℂ,
  FiniteDimensional ℚ K ∧ ∀ m : ℕ, ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q → (∀ c ∈ K, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) →
  ∃ (φ : Mx g (MP (Option (Fin n)) ℤ)) (δ : MP (Option (Fin n)) ℤ), δ.totalDegree ≤ C * q ∧ (∀ s t, (φ s t).totalDegree ≤ C * q) ∧ ∀ i,
    ∃ T₀ : Mx g ℂ_[q], T₀ᵀ * StandardAlternatingMatrix₂ _ g * T₀ = q • StandardAlternatingMatrix₂ _ g ∧ (∀ ψ, Hom Φ (z i) (z i) ψ → Commute ((dRm Φ (z i) ψ).map j) T₀) ∧ ∀ x, Φ.Near j (z i) x →
      let ev := MvPolynomial.aeval (R := ℤ) fun s : Option (Fin n) => s.elim (Φ.val j (z i) x Φ.a) x
      ‖ev δ‖ = 1 ∧ ∃ T : Mx g ℂ_[q], Tᵀ * StandardAlternatingMatrix₂ _ g * T = q • StandardAlternatingMatrix₂ _ g ∧ T * Jm Φ j (z i) x = Jm Φ j (z i) (x ^ q) * T₀ ∧
        ∀ s t, ‖T s t‖ ≤ 1 ∧ ‖(ev δ)⁻¹ * ev (φ s t) - T s t‖ ≤ ((q : ℝ) ^ m)⁻¹
def SlowJoin : Prop := DscRow → CntRow → Slow2
def FrobJoin : Prop := CoreRow → Slow2 → FrobStmt


section
variable {g : ℕ}
abbrev Vr (g : ℕ) := Fin (g + g) → ℝ
def hd (x : Fin 4 → Vr g) : Fin 4 → Vr g :=
  fun k => (1 / 2 : ℝ) • ![x 0 + x 1 + x 2 + x 3, x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3] k
def iz {N : ℕ} (h : Fin (g + g) → Fin N) : Fin (g + g) → ℤ := fun i => (h i : ℕ)
def Xv (Ω : Mat ℂ g) (x : Vr g) : CharacteristicVector₂ (g + g) → ℂ := fun β => X0 Ω β x
def It (Ω : Mat ℂ g) : Set (MP (CharacteristicVector₂ (g + g)) ℂ) := {F | (∃ e, F.IsHomogeneous e) ∧ ∀ x, MvPolynomial.eval (Xv Ω x) F = 0}
end
def AllS (P : ∀ {g : ℕ}, Mat ℂ g → Prop) : Prop := ∀ g (Ω : Mat ℂ g), Sieg Ω → P Ω
def RieRow : Prop := AllS fun {g} Ω => ∀ x : Fin 4 → Vr g, 2 ^ g * ∏ k, thetaConstantWithChar Ω (x k) =
  ∑ h : Fin (g + g) → Fin 2, (-1 : ℂ) ^ (fs (iz h) ⬝ᵥ sn (iz h)) * ∏ k, tr (rr 2 (iz h)) (thetaConstantWithChar Ω) (hd x k)
def SupRow : Prop := AllS fun Ω => ∀ x, (∀ β, ∃ δ, Xv Ω x (β + δ + δ) ≠ 0) ∧ ∀ y, (∃ a : ℂ, Xv Ω x = a • Xv Ω y) ↔ ∃ m, x - y = zr (4 • m)
def TrnRow : Prop := ∀ g (U : Mx g ℤ), IsSymplecticMatrix U → ∃ (π : Equiv.Perm (CharacteristicVector₂ (g + g))) (ζ : CharacteristicVector₂ (g + g) → ℂ), (∀ β, ζ β ^ 32 = 1 ∧ ∀ δ, ∃ δ', π (β + δ + δ) = π β + δ' + δ') ∧
  ∀ Ω u A, AH.Act U Ω u A → ∃ κ : ℂ, AH.sup Ω = ‖κ‖ * AH.sup u ∧ ∀ β, nul Ω β = κ * ζ β * nul u (π β)
def HalfRow : Prop := AllS fun {g} Ω => ∀ x (y : CharacteristicVector₂ (g + g) → ℂ) (t : ℂ), t ≠ 0 → (∀ i j k m, (∃ δ : CharacteristicVector₂ (g + g), i + j + k + m = δ + δ) →
  y i * y j * y k * y m = t * (Xv Ω x i * Xv Ω x j * Xv Ω x k * Xv Ω x m)) → ∃ (m : Fin (g + g) → ℤ) (a : ℂ), y = a • Xv Ω (x + zr (2 • m))
def FixRow : Prop := ∀ g (U : Mx g ℤ) Ω u A (a : ℂ), IsSymplecticMatrix U → AH.Act U Ω u A → (∀ x, Xv u x = a • Xv Ω (qr (zq U) *ᵥ x)) →
  ∀ Ω' u' A', AH.Act U Ω' u' A' → ∃ a' : ℂ, nul u' = a' • nul Ω'
def EndsRow : Prop := ∀ g, ∃ s : ∀ g', Finset ((CharacteristicVector₂ (g' + g') → ℂ) →ₗ[ℂ] CharacteristicVector₂ (g + g) → ℂ), (∀ g', ∀ L ∈ s g', Function.Injective L) ∧
  ∀ (Ω : ℕ → Mat ℂ g) (a : ℕ → ℂ) (x : CharacteristicVector₂ (g + g) → ℂ), (∀ k, Sieg (Ω k)) → x ≠ 0 → Filter.Tendsto (fun k => a k • nul (Ω k)) Filter.atTop (nhds x) →
    (∃ (φ : ℕ → ℕ) (u : ℕ → Mat ℂ g) (u' : _), StrictMono φ ∧ Sieg u' ∧ Filter.Tendsto u Filter.atTop (nhds u') ∧ ∀ k, Sieg (u k) ∧ ∃ b : ℂ, nul (Ω (φ k)) = b • nul (u k)) ∨
    (∃ β, ∀ δ : CharacteristicVector₂ (g + g), x (β + δ + δ) = 0) ∧ ∃ g' < g, ∃ L ∈ s g', x ∈ L '' Zs (XC g')
def TorusRow : Prop := AllS fun {g} Ω => Dm (It Ω) (g + 1) ∧ (∀ y ∈ Zs (It Ω), Smt (It Ω) g y ∧ ∃ (x : _) (a : ℂ), y = a • Xv Ω x) ∧
  ∀ (σ : ℂ ≃+* ℂ) Ω' (a : ℂ), Sieg Ω' → σ (ee (1 / 8)) = ee (1 / 8) → σ ∘ nul Ω = a • nul Ω' → MvPolynomial.map σ.toRingHom '' It Ω = It Ω'
def DimX : Prop := ∀ g, ¬Dm (XC g) (dm g)

def GRow : Prop := ∀ (F σ τ J : Type) [Field F] [IsAlgClosed F] [Fintype σ] [Finite J] (f : J → MP σ (MP τ F)) (s₀ : τ → F), (∀ j, ∃ e, (f j).IsHomogeneous e) →
  let Z := fun s : τ → F => Zs (Set.range fun j => MvPolynomial.map (MvPolynomial.eval s) (f j))
  Z s₀ = ∅ → ∃ h : MP τ F, MvPolynomial.eval s₀ h ≠ 0 ∧ ∀ s, MvPolynomial.eval s h ≠ 0 → Z s = ∅
def FinRow : Prop := ∀ (P A : Type) [CommRing P] [IsDomain P] [CharZero P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A] [Algebra P A] [Module.Finite P A]
  [FaithfulSMul P A] (a : A), (∀ (L : Type) [Field L] [IsAlgClosed L] (η : P →+* L) t, (minpoly P a).eval₂ η t = 0 ↔ ∃ x : A →+* L, x.comp (algebraMap P A) = η ∧ x a = t) ∧
    ((minpoly P a).natDegree = Module.finrank P A → ∀ z, Polynomial.aeval a (minpoly P a).derivative * z ∈ Algebra.adjoin P {a})
def DnsRow : Prop := ∀ (σ : Type) [Fintype σ] (S : Set (MP σ ℂ)) h, Frm S Set.univ → Irr S → ¬Van S h → Zs S ⊆ closure {x ∈ Zs S | MvPolynomial.eval x h ≠ 0}
def ShtRow : Prop := ∀ (σ : Type) [Fintype σ] r (M : Set (Fin r → ℂ)) (ν : (Fin r → ℂ) → σ → ℂ) e (h : MP σ ℂ), IsOpen M → Convex ℝ M → AnalyticOnNhd ℂ ν M →
  (∀ m ∈ M, ν m ≠ 0 ∧ ∀ v (c : ℂ), fderiv ℂ ν m v = c • ν m → v = 0) →
  let S : Set (MP σ ℂ) := {F | (∃ e, F.IsHomogeneous e) ∧ ∀ m ∈ M, MvPolynomial.eval (ν m) F = 0}
  let N := fun U : Set (Fin r → ℂ) => {x | ∃ m ∈ U ∩ M, ∃ a : ℂ, x = a • ν m}
  (∀ t : Fin (r + 2) → σ, ∃ Q : MP (Fin (r + 2)) ℂ, Q ≠ 0 ∧ MvPolynomial.rename t Q ∈ S) → h.IsHomogeneous e → h ∉ S → (∀ x ∈ closure (N M) \ N M, MvPolynomial.eval x h = 0) →
  ¬Dm S r ∧ Zs S ⊆ closure (N M) ∧ ∀ m ∈ M, (∀ U ∈ nhds m, ∀ᶠ x in nhds (ν m), x ∈ Zs S → x ∈ N U) → Smt S r (ν m)
def RhoRow : Prop := ∀ (V M : Type) [AddCommGroup V] [CommGroup M] (Λ : AddSubgroup V) (ρ : V → M), ρ 0 = 1 → (∀ x, ∀ m ∈ Λ, ρ (x + m) = ρ x) →
  (∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2) → ∀ (y : V) (c ν : ℕ), ν • y ∈ Λ → (ν ^ 2).gcd (2 * ν) ∣ c ^ 2 → ρ (c • y) = 1
def LawJoin : Prop := RieRow → SupRow → TorusRow → RhoRow → LawRow

section
variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] (Φ : Raw K₀ n g)
structure Bas (l : ℕ) : Prop where
  b_dvd : Odd l ∧ Φ.b ≠ 0 ∧ 2 * l ∣ Φ.b ∧ ee (1 / (32 * l)) ∈ K₀
  dom : IsOpen Φ.T ∧ IsConnected Φ.T ∧ ∀ y ∈ Φ.T, MvPolynomial.aeval (Φ.y y) Φ.d ≠ 0 ∧ AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per y)
  chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ
  an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ)
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0
def Rel (R : Set (Fn n)) : Prop := (∃ c r : Φ.ι → R, ∀ y ∈ Φ.T, (∀ i, Φ.θ i y 0 = (c i).1 y) ∧ ∑ i, (r i).1 y * (c i).1 y = 1) ∧
  (∀ i, ∃ c : Φ.ι → R, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z ^ 4 = ∑ s, (c s).1 y * Φ.θ s y (z + z)) ∧
  ∀ i j, ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → R, ∀ y ∈ Φ.T, ∀ z w, Φ.θ i y (z + w) * Φ.θ j y (z - w) =
    ∑ s, (c s).1 y * (Φ.θ s.1 y z * Φ.θ s.2.1 y z * (Φ.θ s.2.2.1 y w * Φ.θ s.2.2.2 y w))
def Ovr (w : Fin n → ℂ) : Set (Fin n → ℂ) := {τ ∈ Φ.T | Φ.y τ = Φ.y w}
def Shp (io : ℂ ≃+* ℂ_[p]) (w : Fin n → ℂ) : Prop := Rel Φ {f | f ∈ Φ.Reg ∧ ∀ τ ∈ Ovr Φ w, ‖io (f τ)‖ ≤ 1} ∧
  ∀ τ ∈ Ovr Φ w, ‖io (Φ.a τ)‖ ≤ 1 ∧ ∀ τ' ∈ Ovr Φ w, Φ.a τ = Φ.a τ' ∨ ‖io (Φ.a τ - Φ.a τ')‖ = 1
def Nrm : Prop := (∃ (r : Option (Fin g) → Φ.ι → K₀) (v : Φ.Reg), ∀ y ∈ Φ.T, let f := fun j z => ∑ i, (r j i : ℂ) * Φ.θ i y z
    v.1 y * f none 0 = 1 ∧ AH.ThetaFrameMatrixD f = 1 ∧ AH.ThetaFrameMatrixQ (f none) = 0 ∧ ∀ z, f none (-z) = f none z ∧ ∀ j, f (some j) (-z) = -f (some j) z) ∧
  ∀ i k k', ∃ c c' : Φ.Reg, ∀ y ∈ Φ.T, pd k (Φ.θ i y) 0 = c.1 y ∧ pd k (pd k' (Φ.θ i y)) 0 = c'.1 y
def Kl : Prop := ∀ y ∈ Φ.T, ∃ Θ : Klein (Φ.fld y) (g + g) g Φ.ι fun _ _ _ => True,
  Θ.o = Φ.o ∧ Θ.E = Φ.E ∧ Θ.P = Φ.P y ∧ Θ.η = Φ.η y ∧ Θ.θ = fun i => Φ.θ i y
def Ap (l : ℕ) : Prop := ∀ m, (¬∀ s, (l : ℤ) ∣ m s) → ∃ r : Φ.ι × Φ.ι → Fn n, (∀ s, r s ∈ Algebra.adjoin Φ.Reg {f | ∃ m i, f = Φ.Y l m i}) ∧
  ∀ y ∈ Φ.T, ∑ s, r s y * (Φ.Y l m s.1 y * Φ.θ s.2 y 0 - Φ.Y l m s.2 y * Φ.θ s.1 y 0) = 1
abbrev PR (g : ℕ) := ∀ {K₀ n}, Raw K₀ n g → Prop
def At (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g) (l : ℕ) (P : PR g) : Prop :=
  ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _) (w : _), Std Φ Z 0 ∧ Bas Φ l ∧ w ∈ Φ.T ∧ Z w = Ω ∧ Shp Φ io w ∧ P Φ
end
def AllP (P : ∀ {g p : ℕ} [Fact p.Prime], (ℂ ≃+* ℂ_[p]) → Mat ℂ g → ℕ → Prop) : Prop :=
  ∀ g p [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g) (l : ℕ), p ≠ 2 → l.Prime → Odd l → l ≠ p → P io Ω l
def AllQ (P : ∀ {K₀ n g}, Raw K₀ n g → ℕ → Prop) : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) Z c l, Std Φ Z c → Bas Φ l → Rel Φ Φ.Reg → P Φ l
def ProjRow : Prop := AllP fun io Ω l => Sieg Ω → SheetPt io Ω → At io Ω l fun _ => True
def RegRow : Prop := AllQ fun {K₀ n _} Φ _ => ∀ (f h : Fn n), ∀ w ∈ Φ.T, AnalyticOnNhd ℂ f Φ.T → AnalyticOnNhd ℂ h Φ.T → (∀ τ ∈ Ovr Φ w, h τ ≠ 0) →
  (∀ (σ : ℂ ≃ₐ[K₀] ℂ) (τ τ' : Φ.T), (∀ r : RegK Φ K₀, σ (r.1 τ) = r.1 τ' ∧ (r.1 τ = 0 → r = 0)) → h τ ≠ 0 → h τ' ≠ 0 → σ (f τ / h τ) = f τ' / h τ') →
  ∃ (e : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) (r : Φ.Reg), MvPolynomial.aeval (Φ.y w) e ≠ 0 ∧ ∀ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) e * f τ = r.1 τ * h τ
def FrameRow : Prop := AllP fun io Ω l => (At io Ω l fun _ => True) → At io Ω l fun Φ => Nrm Φ
def ConnRow : Prop := AllP fun io Ω l => (At io Ω l fun Φ => Nrm Φ) → At io Ω l fun Φ => Kl Φ → Ap Φ l → Φ.Fam l
def KleinRow : Prop := LawRow → AllQ fun Φ _ => Kl Φ
def ApartRow : Prop := AllQ fun Φ l => Ap Φ l
def ScaleRow : Prop := AllP fun {g _ _} io Ω l => (At io Ω l fun Φ => Φ.Fam l) →
  ∃ (K₀ : _) (n : _) (Φ : Raw K₀ n g) (Z : _) (w : _), Std Φ Z 0 ∧ Φ.Fam l ∧ w ∈ Φ.T ∧ Z w = Ω ∧ Φ.Good io.toRingHom w
def OneMem : Prop := ∀ g ≥ 1, ∀ M, ∃ (p : ℕ) (_ : Fact p.Prime) (io : ℂ ≃+* ℂ_[p]) (Ω : Mat ℂ g), M < p ∧ Sieg Ω ∧ BP io.toRingHom Ω ∧ Fn' io Ω ∧
  Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (rat Ω)) = 1
def AlgMem : Prop := AllB fun Φ _ _ _ => ∃ z, Alg Φ z

theorem Rel.mono {K₀ n g} {Φ : Raw K₀ n g} {R R' : Set (Fn n)} (h : R ⊆ R') (H : Rel Φ R) : Rel Φ R' := by
  obtain ⟨⟨c, r, a⟩, b, d⟩ := H
  refine ⟨⟨fun i => ⟨_, h (c i).2⟩, fun i => ⟨_, h (r i).2⟩, a⟩, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨c, a⟩ := b i
    exact ⟨fun s => ⟨_, h (c s).2⟩, a⟩
  · obtain ⟨c, a⟩ := d i j
    exact ⟨fun s => ⟨_, h (c s).2⟩, a⟩
theorem dil_of (a : ProjRow) (b : FrameRow) (c : ConnRow) (k : KleinRow) (t : ApartRow) (s : ScaleRow) : DilRow := by
  intro r _ _ _ _ g p _ io Ω h0 h1 _ h2 l l1 l2 l3
  obtain ⟨K, n, Φ, Z, w, x1, x2, x3, x4, x5, x6⟩ := c g p io Ω l h0 l1 l2 l3 (b g p io Ω l h0 l1 l2 l3 (a g p io Ω l h0 l1 l2 l3 h1 h2))
  have R : Rel Φ Φ.Reg := x5.1.mono fun _ h => h.1
  exact s g p io Ω l h0 l1 l2 l3 ⟨K, n, Φ, Z, w, x1, x2, x3, x4, x5, x6 (k r K n g Φ Z 0 l x1 x2 R) (t K n g Φ Z 0 l x1 x2 R)⟩

def ShA : Prop := AllS fun {g} Ω => ∀ β (x : Vr g) m, X0 Ω β ((8 : ℝ) • (x + zr m)) = ee (32 * RealAlternatingForm x (zr m)) * X0 Ω β ((8 : ℝ) • x)

def Head1 : Prop := ChartLarge ∧ Mem ∧ OneMem
def Head2 : Prop := Head1 ∧ AlgMem ∧ Slow2 ∧ FrobStmt
theorem head1_of (r : LawRow) (m : ModStmt) (t : TorStmt) (s : SheetL) (x : SmoRow) (y : BertRow) (d : DilRow) (u : Mem) (o : OneMem) : Head1 := by
  refine ⟨fun g => ?_, u, o⟩
  obtain ⟨M, hM⟩ := s g
  exact ⟨M + 2, fun p _ hp l io Ω h1 h2 h3 h4 h5 => d r m t x y g p io Ω (by omega) h4 h5 (hM p io Ω (by omega) h4 h5) l h1 h2 h3⟩
theorem head2_of (H : Head1) (a : AlgMem) (k : CoreRow) (d : DscRow) (c : CntRow) (s : SlowJoin) (f : FrobJoin) : Head2 := ⟨H, a, s d c, f k (s d c)⟩

end MumfordTateTateForms.LG.LevelRing
