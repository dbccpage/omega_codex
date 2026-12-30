import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Matrix Module
open MvPowerSeries (X C)
open ProPGrothendieck.NumberFieldCase₂ (pp)
section
variable (p : ℕ) [Fact p.Prime] (n : ℕ)
abbrev MvPowerSeriesOverPadicSeries : Type := MvPowerSeries (Fin n) (PowerSeries ℚ_[p])
abbrev MM : Type := FractionRing (MvPowerSeriesOverPadicSeries p n)
def Bd : Set (MvPowerSeriesOverPadicSeries p n) := {g | ∀ k, ∃ c, ∀ α, ‖PowerSeries.coeff k (MvPowerSeries.coeff α g)‖ ≤ c}
abbrev DerivationFamily₂ : Type := (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] Derivation ℚ_[p] (MM p n) (MM p n)
variable {p n} {r : ℕ} (a : Fin r → Fin n → ℚ_[p]) (v b : Fin n → ℚ_[p]) (W : Submodule ℚ_[p] (Fin n → ℚ_[p])) (D : DerivationFamily₂ p n)
abbrev am : MvPowerSeriesOverPadicSeries p n →+* MM p n := algebraMap _ _
def ss : MvPowerSeriesOverPadicSeries p n := C PowerSeries.X
def lf : MvPowerSeriesOverPadicSeries p n := ∑ i, v i • X i
def th (k : ℚ_[p]) : MvPowerSeriesOverPadicSeries p n := C (PowerSeries.rescale k (PowerSeries.exp ℚ_[p])) * (PowerSeries.exp ℚ_[p]).subst (lf v)
def sb (g : MvPowerSeriesOverPadicSeries p r) : MvPowerSeriesOverPadicSeries p n := g.subst fun i => th (a i) 0 - 1
def LatticeMeasureRing : Subring (MvPowerSeriesOverPadicSeries p n) := Subring.closure (sb a '' Bd p r)
def SubspaceMeasureRing : Subring (MvPowerSeriesOverPadicSeries p n) := ⨆ (r) (a : Fin r → Fin n → ℚ_[p]) (_ : ∀ i, a i ∈ W), LatticeMeasureRing a
def SubspaceMeasureFractionField : Subfield (MM p n) := Subfield.closure (am '' (SubspaceMeasureRing W : Set (MvPowerSeriesOverPadicSeries p n)))
def LogarithmPolynomialRing : Subring (MM p n) := Subring.closure (SubspaceMeasureFractionField W ∪ (fun v => am (lf v)) '' (W : Set _))
def dS (f : MvPowerSeriesOverPadicSeries p n) : MvPowerSeriesOverPadicSeries p n := ∑ i, b i • CompatibilityTheory.MvPowerSeries.pderiv _ i f
def ExtendsSeriesDerivation : Prop := ∀ b f, D b (am f) = am (dS b f)
def DerivationConstants₂ : Set (MM p n) := {x | ∀ b ∈ pp W, D b x = 0}
def ls (γ : Matrix (Fin n) (Fin n) ℚ_[p]) (f : MvPowerSeriesOverPadicSeries p n) : MvPowerSeriesOverPadicSeries p n := f.subst fun i => lf (γᵀ i)
def la : Submodule ℤ_[p] (Fin n → ℚ_[p]) := Submodule.span _ (Set.range a)
def c0 : MvPowerSeriesOverPadicSeries p n →+* ℚ_[p] := PowerSeries.constantCoeff.comp MvPowerSeries.constantCoeff
def IsDistinguishedPolynomial₂ (P : Polynomial (MvPowerSeriesOverPadicSeries p n)) : Prop := P.Monic ∧ ∀ i < P.natDegree, ∃ g ∈ Bd p r, P.coeff i = sb a g ∧ ‖c0 g‖ < 1 ∧ ∀ α, ‖PowerSeries.constantCoeff (MvPowerSeries.coeff α g)‖ ≤ 1
def IsClosedFormOnSubspace (ω : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] MM p n) : Prop := pp W ≤ LinearMap.ker ω ∧ ∀ b, ω b ∈ SubspaceMeasureFractionField W ∧ ∀ c, D b (ω c) = D c (ω b)
variable {I Y : Type} [Fintype Y] [DecidableEq Y] (pl : Y → I) (d : Y → MvPowerSeriesOverPadicSeries p n) (Z : Set (Y → MvPowerSeriesOverPadicSeries p n))
def LL : Submodule (MM p n) (Y → MM p n) := Submodule.span _ ((am ∘ ·) '' Z)
def SpansPartWithAnnihilator (i : I) (f : MvPowerSeriesOverPadicSeries p n) : Prop := ∃ k, ∀ x x', pl x = i → pl x' = i → ∃ z z' : Y → MvPowerSeriesOverPadicSeries p n, am ∘ z ∈ LL Z ∧ (∀ u ∈ Z, z' ⬝ᵥ u = 0) ∧ ∀ y, z y ∈ SubspaceMeasureRing ⊤ ∧ z' y ∈ SubspaceMeasureRing ⊤ ∧
  (pl y = i → z y = (if y = x then f ^ k else 0) ∧ z' y = f ^ k * ((if y = x' then d x else 0) - if y = x then d x' else 0))
end
def ForallOddPrimesAndRanks (T : ∀ (p : ℕ) [Fact p.Prime], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), p ≠ 2 → T p n
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), DerivationFamily₂ p n → Prop) : Prop := ForallOddPrimesAndRanks fun p _ n => ∀ D, ExtendsSeriesDerivation D → T p n D
def ForAllSubspaceFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Type) [Fintype I], DerivationFamily₂ p n → (I → Submodule ℚ_[p] (Fin n → ℚ_[p])) → Prop) : Prop :=
  AV fun p _ n D => ∀ (I : Type) [Fintype I] (W : I → _), Pairwise (Function.onFun Disjoint W) → T p n I D W
def ForallIndependentPadicFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ), (Fin r → Fin n → ℚ_[p]) → Prop) : Prop := ForallOddPrimesAndRanks fun p _ n => ∀ r a, LinearIndependent ℚ_[p] a → T p n r a
def K1 : Prop := ForallOddPrimesAndRanks fun p _ n => (∃ D : DerivationFamily₂ p n, ExtendsSeriesDerivation D) ∧ (∀ D : DerivationFamily₂ p n, ExtendsSeriesDerivation D → ∀ b x, (∀ c, D b (D c x) = D c (D b x)) ∧ ∀ W, x ∈ SubspaceMeasureFractionField W → D b x ∈ SubspaceMeasureFractionField W ∧ x ∈ DerivationConstants₂ W D) ∧
  (∀ (v v' : Fin n → ℚ_[p]) k k', th (v + v') (k + k') = th v k * th v' k' ∧ dS v' (th v k) = (v' ⬝ᵥ v) • th v k ∧ ∀ γ, ls γ (th v k) = th (γ *ᵥ v) k) ∧
  (∀ r (a : Fin r → Fin n → ℚ_[p]), (LatticeMeasureRing a : Set (MvPowerSeriesOverPadicSeries p n)) = sb a '' Bd p r ∧ (LinearIndependent ℚ_[p] a → Function.Injective (sb a)) ∧ (∀ v ∈ la a, ∀ k, th v k ∈ LatticeMeasureRing a) ∧ (∀ f ∈ LatticeMeasureRing a, ∀ b, dS b f ∈ LatticeMeasureRing a) ∧
    (∀ γ g, ls γ (sb a g) = sb (γ *ᵥ a ·) g) ∧ ∀ r' (a' : Fin r' → _), la a ≤ la a' → LatticeMeasureRing a ≤ LatticeMeasureRing a') ∧
  ∀ r (a : Fin r → Fin n → ℚ_[p]), ∀ f ∈ SubspaceMeasureRing (Submodule.span _ (Set.range a)), ∀ᶠ k : ℕ in Filter.atTop, f ∈ LatticeMeasureRing (((p : ℚ_[p]) ^ k)⁻¹ • a)
def WeierstrassPreparationAndDivision : Prop := ForallOddPrimesAndRanks fun p _ n => ∀ r (a : Fin (r + 1) → Fin n → ℚ_[p]), LinearIndependent ℚ_[p] a → (∀ f ∈ LatticeMeasureRing a, f ≠ 0 → ∃ a' : Fin (r + 1) → _, la a' = la a ∧ ∀ g : LatticeMeasureRing a, ∀ h ∈ LatticeMeasureRing a, f = g * h →
    ∃ (k : ℕ) (u : (LatticeMeasureRing a)ˣ) (P : _), IsDistinguishedPolynomial₂ (Fin.tail a') P ∧ g.1 = ss ^ k * u.1.1 * P.eval (th (a' 0) 0 - 1)) ∧
  ∀ P, IsDistinguishedPolynomial₂ (Fin.tail a) P → ∀ f ∈ LatticeMeasureRing a, ∃! ρ : Polynomial (MvPowerSeriesOverPadicSeries p n), ρ.degree < P.degree ∧ (∀ i, ρ.coeff i ∈ LatticeMeasureRing (Fin.tail a)) ∧ ∃ g ∈ LatticeMeasureRing a, f = g * P.eval (th (a 0) 0 - 1) + ρ.eval (th (a 0) 0 - 1)
def MeasureRingUniqueFactorisation : Prop := ForallIndependentPadicFamilies fun _ _ _ _ a => IsNoetherianRing (LatticeMeasureRing a) ∧ UniqueFactorizationMonoid (LatticeMeasureRing a) ∧ ∀ P f : LatticeMeasureRing a, Prime P → c0 P.1 = 0 → P.1 ∣ f.1 → P ∣ f
def K3 : Prop := AV fun p _ n D => DerivationConstants₂ ⊥ D = SubspaceMeasureFractionField (p := p) (n := n) ⊥ ∧ (∀ W, (SubspaceMeasureFractionField (p := p) (n := n) ⊤ : Set (MM p n)) ∩ DerivationConstants₂ W D = SubspaceMeasureFractionField W) ∧ ∀ r (a : Fin r → Fin n → ℚ_[p]), LinearIndependent ℚ_[p] a →
  (∀ r' (e : Fin r' ↪ Fin r), LatticeMeasureRing a ⊓ SubspaceMeasureRing (Submodule.span _ (Set.range (a ∘ e))) = LatticeMeasureRing (a ∘ e) ∧ ∀ (P : LatticeMeasureRing (a ∘ e)) (P' : LatticeMeasureRing a), P.1 = P'.1 → Prime P → Prime P') ∧
  ∀ W W' (P f f' : LatticeMeasureRing a), Disjoint W W' → Prime P → f ≠ 0 → f' ≠ 0 → f.1 ∈ SubspaceMeasureRing W → f'.1 ∈ SubspaceMeasureRing W' → P ∣ f → P ∣ f' → ss ∣ P.1
def SL : Prop := ForallIndependentPadicFamilies fun p _ n _ a => ∀ W (π : Matrix (Fin n) (Fin n) ℚ_[p]) (f : LatticeMeasureRing a), (∀ v, π *ᵥ v ∈ W) → (∀ v ∈ W, π *ᵥ v = v) → f ≠ 0 → ∃ ρ : LatticeMeasureRing a →+* MvPowerSeriesOverPadicSeries p n, ρ f ≠ 0 ∧
  ∀ g, ρ g ∈ SubspaceMeasureRing W ∧ (g.1 ∈ SubspaceMeasureRing W → ρ g = g) ∧ ∀ b g', g'.1 = dS (b ᵥ* π) g → ρ g' = dS b (ρ g)
def DerivationExtensionStatement : Prop := ∀ (k I J : Type) [Field k] [CharZero k] [Fintype J] (δ : I → Derivation ℤ k k) (η : I → J → k) (Δ : I → Derivation ℤ (MvPolynomial J k) (MvPolynomial J k)) (A : Ideal (MvPolynomial J k)),
  (∀ i, (∀ c, Δ i (.C c) = .C (δ i c)) ∧ (∀ j, Δ i (.X j) = .C (η i j)) ∧ ∀ f ∈ A, Δ i f ∈ A) → A ≠ ⊥ → A ≠ ⊤ → ∃ c ≠ 0, ∃ r, ∀ i, (∀ j, δ i (c j) = 0) ∧ c ⬝ᵥ η i = δ i r
def Q2 : Prop := AV fun p _ n D => (∀ g ∈ SubspaceMeasureFractionField ⊤, (∀ b, D b g ∈ SubspaceMeasureFractionField ⊥) → ∀ b, D b g = 0) ∧ ∀ η : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] MM p n, (∀ b, η b ∈ SubspaceMeasureFractionField ⊤) → (∀ b c, D b (η c) - D c (η b) ∈ SubspaceMeasureFractionField ⊥) → IsClosedFormOnSubspace ⊤ D η
def VariablesAlgebraicallyIndependent : Prop := AV fun p _ n D => AlgebraicIndependent (SubspaceMeasureFractionField (⊤ : Submodule ℚ_[p] (Fin n → ℚ_[p]))) (fun i => am (X i : MvPowerSeriesOverPadicSeries p n)) ∧ ∀ W, (LogarithmPolynomialRing (p := p) (n := n) ⊤ : Set (MM p n)) ∩ DerivationConstants₂ W D = LogarithmPolynomialRing W
def Q1 : Prop := ForAllSubspaceFamilies fun p _ n I _ D W => ∀ ω : I → _ →ₗ[ℚ_[p]] MM p n, (∀ i, IsClosedFormOnSubspace (W i) D (ω i)) → ∀ g ∈ SubspaceMeasureFractionField ⊤, (∀ b, ∑ i, ω i b - D b g ∈ SubspaceMeasureFractionField ⊥) → ∀ i, ∃ φ ∈ SubspaceMeasureFractionField (W i), ∀ b, ω i b - D b φ ∈ SubspaceMeasureFractionField ⊥
def FlatForTwoSubspaces : Prop := AV fun p _ n D => ∀ W W' (F : Subfield (MM p n)) (S : Type) [AddCommGroup S] [Module F S] [Module.Finite F S] [Nontrivial S] (N : (Fin n → ℚ_[p]) →+ S →+ S), F = SubspaceMeasureFractionField ⊤ → Disjoint W W' →
  (∀ b v, (∀ c, N b (N c v) = N c (N b v)) ∧ ∀ f f' : F, f'.1 = D b f → N b (f • v) = f' • v + f • N b v) → (∀ U ∈ ({W, W'} : Set _), Submodule.span F {v | ∀ b ∈ pp U, N b v = 0} = ⊤) → ∃ v ≠ 0, ∀ b, N b v = 0
def ForAllSubspacesAndElements (T : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), DerivationFamily₂ p n → Submodule ℚ_[p] (Fin n → ℚ_[p]) → MM p n → Prop) : Prop := ForAllSubspaceFamilies fun p _ n I _ D W => ∀ E : I → Set (MM p n),
  (∀ i, (E i).Finite ∧ E i ⊆ DerivationConstants₂ (W i) D ∧ E i ⊆ Submodule.span (SubspaceMeasureFractionField (⊤ : Submodule ℚ_[p] (Fin n → ℚ_[p]))) ((LogarithmPolynomialRing (p := p) (n := n) ⊤ : Set (MM p n)) ∪ ⋃ j ≠ i, E j)) → ∀ i, ∀ f ∈ E i, T p n D (W i) f
def D1 : Prop := ForAllSubspacesAndElements fun p _ n D W f => ∃ N : Submodule (SubspaceMeasureFractionField W) (MM p n), N.FG ∧ f ∈ N ∧ ∀ g ∈ N, g ∈ DerivationConstants₂ W D ∧ ∀ b, D b g ∈ N
def D3 : Prop := ForAllSubspaceFamilies fun p _ n I _ D W => ∀ g : I → MM p n, (∀ i, g i ∈ DerivationConstants₂ (W i) D ∧ ∀ b, D b (g i) ∈ LogarithmPolynomialRing (W i)) → ∑ i, g i ∈ LogarithmPolynomialRing ⊤ → ∀ i, g i ∈ LogarithmPolynomialRing (W i)
def DD : Prop := ForAllSubspacesAndElements fun _ _ _ _ W f => f ∈ LogarithmPolynomialRing W
def LogarithmRelationGivesLine : Prop := ForallIndependentPadicFamilies fun p _ n r a => ∀ (P : LatticeMeasureRing a) (G : MvPolynomial (Fin r) (LatticeMeasureRing a)), Prime P → c0 P.1 = 0 → (∃ m, ¬ P ∣ G.coeff m) → P.1 ∣ G.eval₂ (LatticeMeasureRing a).subtype (fun i => lf (a i)) → ¬ ss ∣ P.1 ∧
  ∃ v ∈ la a, v ≠ 0 ∧ ∀ γ : Matrix (Fin n) (Fin n) ℚ_[p], la (γ *ᵥ a ·) = la a → P.1 ∣ ls γ P → ∃ c : ℚ_[p], γ *ᵥ v = c • v
open Classical in
def SubspaceFamilyCoreStatement : Prop := ForAllSubspaceFamilies fun p _ n I _ _ W => ∀ (Y : Type) [Fintype Y] (pl : Y → I) (κ : Y → ℚ_[p]) (α : Y → Fin n → ℚ_[p]) (d : Y → MvPowerSeriesOverPadicSeries p n) (Z : Set (Y → MvPowerSeriesOverPadicSeries p n)) (ν γ : Matrix (Fin n) (Fin n) ℚ_[p])
  (B : Matrix Y Y (MvPowerSeriesOverPadicSeries p n)) (c : I → ℚ_[p]) (v : I → Fin n → ℚ_[p]) (q : ℕ) (N : (Y → MvPowerSeriesOverPadicSeries p n) → Y → MvPowerSeriesOverPadicSeries p n), (∀ y, d y = th (α y) (κ y) - 1) → (∀ z y, N z y = ∑ j, X j * dS (ν j) (z y) + (B *ᵥ z) y) → N d = 0 →
  (∀ x y, (pl x ≠ pl y → B x y = 0) ∧ ∀ b ∈ pp (W (pl x)), dS b (B x y) = 0) → (∀ z ∈ Z, (∀ y, z y ∈ SubspaceMeasureRing ⊤) ∧ (fun y => am (N z y + (c (pl y) • ss + lf (v (pl y))) * z y)) ∈ LL Z) → γ ^ q = 1 →
  (∀ i, 2 ≤ finrank ℚ_[p] (W i) ∧ Submodule.span ℚ_[p] ((fun y => (κ y, α y)) '' (pl ⁻¹' {i})) = Submodule.prod ⊤ (W i) ∧ (fun y => if pl y = i then d y else 0) ∈ Z ∧
    (∀ u ∈ W i, γ *ᵥ u ∈ W i ∧ ∀ j (e : ℚ_[p]), 0 < j → j < q → (γ ^ j) *ᵥ u = e • u → u = 0) ∧
    ∃ f ∈ SubspaceMeasureRing ⊤, (MvPowerSeries.constantCoeff f).order < q ∧ ∀ j, SpansPartWithAnnihilator pl d Z i (ls (γ ^ j) f)) → ∀ i, ∀ u ∈ W i, ν *ᵥ u = 0
def OfS : Prop := (K1 → WeierstrassPreparationAndDivision ∧ SL ∧ Q2) ∧ (K1 → WeierstrassPreparationAndDivision → MeasureRingUniqueFactorisation) ∧ (K1 → WeierstrassPreparationAndDivision → MeasureRingUniqueFactorisation → K3) ∧ (K1 → K3 → SL → DerivationExtensionStatement → Q2 → VariablesAlgebraicallyIndependent) ∧ (K1 → WeierstrassPreparationAndDivision → MeasureRingUniqueFactorisation → K3 → SL → Q1) ∧ (K1 → K3 → SL → FlatForTwoSubspaces) ∧ (K1 → K3 → D1) ∧
  (K1 → K3 → VariablesAlgebraicallyIndependent → Q1 → Q2 → D3) ∧ (K1 → K3 → VariablesAlgebraicallyIndependent → FlatForTwoSubspaces → D1 → D3 → DD) ∧ (K1 → WeierstrassPreparationAndDivision → MeasureRingUniqueFactorisation → DerivationExtensionStatement → VariablesAlgebraicallyIndependent → LogarithmRelationGivesLine) ∧ (K1 → MeasureRingUniqueFactorisation → K3 → VariablesAlgebraicallyIndependent → DD → LogarithmRelationGivesLine → SubspaceFamilyCoreStatement)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
