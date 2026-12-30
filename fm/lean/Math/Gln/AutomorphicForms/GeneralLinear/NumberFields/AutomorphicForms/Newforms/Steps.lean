import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

def ind (H : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ H then 1 else 0
def refl (Q : ℝ) (X : ℂ) : ℂ := conj (1 / (Q * X))
def rowReplacementMatrix {F : Type} [Field F] (π : F) (i : Fin n) (b : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  (1 : Matrix (Fin n) (Fin n) F).updateRow i fun h => if h = i then π else b h
def J (v : Pl k) (t : kv v) (i : ℕ) (x : Mx (m + 1) (kv v)) : ℂ :=
  if ∀ b : Fin (m + 1) → kv v, ‖b‖ = 1 → (∀ h, h.val < i → b h = 0) → ‖b ᵥ* of x‖ = 1 then IR v t x else 0
def Psi (v : Pl k) (t : kv v) (r : Fin (m + 1) → kv v) (x : Mx (m + 1) (kv v)) : ℂ := if ‖x‖ ≤ 1 ∧ ‖x (Fin.last m) - r‖ ≤ ‖t‖ then 1 else 0

def CuspEigenformOfRank.Simple (F : CuspEigenformOfRank k m) (v : Pl k) (E : Submodule ℂ (G k (m + 1) → ℂ)) : Prop :=
  ∃ φ M, InCuspidalClass F.f φ ∧ ‖pv v M.val‖ ≤ 1 ∧ IsSimpleVector v M φ ∧ E = spn {v} φ

variable [AdeleTopologyProperties k]
structure Loc (F : CuspEigenformOfRank k m) (v : Pl k) where
  μ : Measure (kv v)
  haar : μ.IsAddHaarMeasure
  ϖ : (kv v)ˣ
  unif : Unif v ϖ
  c : k
  un : IsUnramifiedCharacterOff c {v}ᶜ
  d : ℕ
  δ : (kv v)ˣ
  dif : ‖δ.val‖ = q v ^ d ∧ LocalZetaFunction.Chr (fun x : kv v => psi (ev v x)) ‖δ.val‖
  β : Multiset ℂ
  a : ℤ
  C : ℂ
  ne : C ≠ 0
  roots : β.card ≤ m + 1 ∧ ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v
  eq : ∃ (g : ℤ → ℂ) (P Q : ℂ[X]), HasScalarZetaCoefficients v μ F.f g ∧ Rep v (m + 1) g P Q ∧
    ∀ X : ℂ, X ≠ 0 → P.eval X * eulerFactorPolynomial β X = C * X ^ (-a - (m + 1) * d) * Q.eval X * conj (eulerFactorPolynomial β (refl (q v) X))

namespace Loc
variable {F : CuspEigenformOfRank k m} {v : Pl k} (L : Loc F v)
def T (Ψ : Mx (m + 1) (kv v) → ℂ) (r : ℤ) (φ : G k (m + 1) → ℂ) := LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation r Ψ) φ
def Y (Ψ : Mx (m + 1) (kv v) → ℂ) (X : ℂ) (φ : G k (m + 1) → ℂ) : G k (m + 1) → ℂ := ∑ᶠ r : ℤ, ((√(q v) : ℂ) ^ (m + 2) * X) ^ r • TA v L.μ L.β Ψ r φ
def LevelIndicator₂ (l : ℕ) : Mx (m + 1) (kv v) → ℂ := IR v (L.ϖ.val ^ l)
def vol (l : ℕ) : ℂ := L.T (L.LevelIndicator₂ l) 0 1 1
def e (l : ℕ) (φ : G k (m + 1) → ℂ) := (L.vol l)⁻¹ • L.T (L.LevelIndicator₂ l) 0 φ
def NormalizedLevelZetaSeries (l : ℕ) (X : ℂ) (φ : G k (m + 1) → ℂ) := (L.vol l)⁻¹ • L.Y (L.LevelIndicator₂ l) X φ
def S (l : ℕ) (φ : G k (m + 1) → ℂ) (y : G k (m + 1)) (x : Fin (m + 1) → ℤ) : ℂ :=
  if l = 0 ∨ x (Fin.last m) = 0 then (√(q v) : ℂ) ^ twoRhoPairing x * co L.c 0 φ (y * finitePlaceEmbedding v (dg fun i => L.ϖ ^ x i)) else 0
def g₀ (l : ℕ) : GL (Fin (m + 1)) (kv v) := dg fun i => if i = Fin.last m then L.δ / L.ϖ ^ l else L.δ
def raise (γ : Fin m → ℕ) (φ : G k (m + 1) → ℂ) := (List.finRange m).foldr (fun i ψ => (EigenvectorFromZeros.ep v L.ϖ (i.val + 1))^[γ i] ψ) φ
def New (φ : G k (m + 1) → ℂ) : Prop := F.V φ ∧ Fix v L.a.toNat φ
def gauss (s : kv v) (φ : G k (m + 1) → ℂ) := L.T (fun x => if ‖x‖ ≤ 1 then psi (ev v (s * L.δ.val * x (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat)) else 0) 0 (R v (L.g₀ L.a.toNat) φ)

structure Base : Prop where
  q1 : 1 < q v
  pow : ∀ l : ℕ, ‖L.ϖ.val ^ l‖ = (q v ^ l)⁻¹
  dif : ∀ D, IsDif D → ‖pv v D.val‖ = ‖L.δ.val‖
  ne : ∃ φ, φ ≠ 0 ∧ F.V φ
  sub : ∃ U, F.Stable v U ∧ ∀ φ, φ ∈ U ↔ F.V φ
  au : ∃ ω : (Ad k)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ φ, F.V φ → LocalZetaFunction.Au ω φ
  lev : ∀ φ, F.V φ → ∀ᶠ l : ℕ in atTop, HasLevelAlong v (finitePlaceEmbedding v) (L.ϖ.val ^ l) φ
  mem : ∀ φ ψ : G k (m + 1) → ℂ, ψ ∈ spn {v} φ ↔ ∃ ν, ψ = aJ v ν φ
  local_span_stable : ∀ φ, F.V φ → φ ∈ spn {v} φ ∧ F.Stable v (spn {v} φ)
  spanLeOfStable : ∀ U, F.Stable v U → ∀ φ ∈ U, spn {v} φ ≤ U
  existsWhittakerLinearMap : ∀ c : k, ∃ W : (G k (m + 1) → ℂ) →ₗ[ℂ] G k (m + 1) → ℂ, ∀ φ, F.V φ → W φ = co c 0 φ
  eq_zero_of_whittaker_eq_zero : ∀ c ≠ (0 : k), ∀ φ, F.V φ → co c 0 φ = 0 → φ = 0
  whittaker_translate : ∀ (c : k) x φ, co c 0 (R v x φ) = R v x (co c 0 φ : G k (m + 1) → ℂ)
  inner : ∃ B : (G k (m + 1) → ℂ) →ₗ[ℂ] (G k (m + 1) → ℂ) →ₗ⋆[ℂ] ℂ, ∀ φ φ', F.V φ → F.V φ' → B φ φ' = TranslatedInnerProduct φ φ' 1
  herm : ∀ φ φ', F.V φ → F.V φ' → conj (TranslatedInnerProduct φ φ' 1) = TranslatedInnerProduct φ' φ 1 ∧ ∀ x, TranslatedInnerProduct (R v x φ) (R v x φ') 1 = TranslatedInnerProduct φ φ' 1
  pos : ∀ φ, F.V φ → φ ≠ 0 → ∃ r > (0 : ℝ), TranslatedInnerProduct φ φ 1 = r
  grp : ∀ l : ℕ, ∃ H : Subgroup (GL (Fin (m + 1)) (kv v)), ∀ κ, κ ∈ H ↔ κ ∈ KO v (m + 1) ∧ Row v (L.ϖ.val ^ l) κ.val
  fix : ∀ l (φ : G k (m + 1) → ℂ), Fix v l φ ↔ IsFixedByLastRowCongruence v (L.ϖ.val ^ l) (finitePlaceEmbedding v) φ
  fix_sub : ∀ l, ∃ U : Submodule ℂ (G k (m + 1) → ℂ), ∀ φ, φ ∈ U ↔ Fix v l φ
  fix_mono : ∀ l l' (φ : G k (m + 1) → ℂ), l ≤ l' → Fix v l φ → Fix v l' φ
  fix_lev : ∀ l (φ : G k (m + 1) → ℂ), Fix v l φ → HasLevelAlong v (finitePlaceEmbedding v) (L.ϖ.val ^ l) φ ∧ EigenvectorFromZeros.IsSmallerCompactInvariant v φ ∧
    ∀ M : (Ad k)ˣ, ‖pv v M.val‖ ≤ ‖L.ϖ.val ^ l‖ → EigenvectorFromZeros.K1F v M φ
  simple : ∀ E, F.Simple v E → E ≠ ⊥ ∧ F.Stable v E ∧ (∀ ψ ∈ E, ψ ≠ 0 → spn {v} ψ = E) ∧
    ∀ l, FiniteDimensional ℂ (Submodule.span ℂ {ψ | ψ ∈ E ∧ Fix v l ψ})
structure Ops : Prop where
  lin : ∀ Ψ ∈ TsF (kv v) (m + 1), ∀ Ψ' ∈ TsF (kv v) (m + 1), ∀ φ φ' r (b : ℂ), F.V φ → F.V φ' → L.T Ψ r φ ∈ spn {v} φ ∧
    L.T (b • Ψ + Ψ') r φ = b • L.T Ψ r φ + L.T Ψ' r φ ∧ L.T Ψ r (b • φ + φ') = b • L.T Ψ r φ + L.T Ψ r φ'
  fin : ∀ Ψ ∈ TsF (kv v) (m + 1), ∀ φ, F.V φ → ∀ᶠ r in cofinite, TA v L.μ L.β Ψ r φ = 0
  move : ∀ Ψ φ r (g : GL (Fin (m + 1)) (kv v)),
    L.T (fun x => Ψ (of.symm (g⁻¹.val * of x))) r φ = (‖g.val.det‖ ^ (m + 1) : ℝ) • R v g (L.T Ψ (r - od g.val.det) φ) ∧
    L.T (fun x => Ψ (of.symm (of x * g⁻¹.val))) r φ = (‖g.val.det‖ ^ (m + 1) : ℝ) • L.T Ψ (r - od g.val.det) (R v g φ)
  ft : ∀ l, L.LevelIndicator₂ l ∈ TsF (kv v) (m + 1) ∧ LocalLevelBound.TruncatedCornerCharacter v (L.ϖ.val ^ l) ‖L.δ.val‖ ∈ TsF (kv v) (m + 1) ∧
    (∃ r > (0 : ℝ), ConjTransposeFourierTransform v L.μ (LocalLevelBound.TruncatedCornerCharacter v (L.ϖ.val ^ l) ‖L.δ.val‖) = r • L.LevelIndicator₂ l) ∧ ∃ r > (0 : ℝ), L.vol l = r
  mean : ∀ l (t : kv v), t ≠ 0 → ∃ ν : GL (Fin (m + 1)) (kv v) →₀ ℂ, (∀ κ ∈ ν.support, κ ∈ KO v (m + 1) ∧ Row v (L.ϖ.val ^ l) κ.val) ∧
    (ν.sum fun _ b => b) = 1 ∧ ∀ φ, HasLevelAlong v (finitePlaceEmbedding v) t φ → L.e l φ = aJ v ν φ
  right : ∀ l, ∀ Ψ ∈ TsF (kv v) (m + 1), (∀ κ ∈ KO v (m + 1), Row v (L.ϖ.val ^ l) κ.val → ∀ x, Ψ (of.symm (of x * κ.val)) = Ψ x) →
    ∀ r φ, F.V φ → L.T Ψ r φ = L.T Ψ r (L.e l φ)
  fix : ∀ l r φ, Fix v l (L.T (L.LevelIndicator₂ l) r φ) ∧ (r < 0 → L.T (L.LevelIndicator₂ l) r φ = 0)
  proj : ∀ l φ, Fix v l (L.e l φ) ∧ (Fix v l φ → L.e l φ = φ)
  neg : ∀ Ψ r φ, (∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) → r < 0 → L.T Ψ r φ = 0
  linY : ∀ Ψ ∈ TsF (kv v) (m + 1), ∀ Ψ' ∈ TsF (kv v) (m + 1), ∀ φ φ' X (b : ℂ), F.V φ → F.V φ' → L.Y Ψ X φ ∈ spn {v} φ ∧
    L.Y (b • Ψ + Ψ') X φ = b • L.Y Ψ X φ + L.Y Ψ' X φ ∧ L.Y Ψ X (b • φ + φ') = b • L.Y Ψ X φ + L.Y Ψ X φ'
  moveY : ∀ Ψ ∈ TsF (kv v) (m + 1), ∀ φ, F.V φ → ∀ X ≠ (0 : ℂ), ∀ g : GL (Fin (m + 1)) (kv v),
    ((fun x => Ψ (of.symm (g⁻¹.val * of x))) ∈ TsF (kv v) (m + 1) ∧ (fun x => Ψ (of.symm (of x * g⁻¹.val))) ∈ TsF (kv v) (m + 1)) ∧
    L.Y (fun x => Ψ (of.symm (g⁻¹.val * of x))) X φ = (X / (√(q v) : ℂ) ^ m) ^ od g.val.det • R v g (L.Y Ψ X φ) ∧
    L.Y (fun x => Ψ (of.symm (of x * g⁻¹.val))) X φ = (X / (√(q v) : ℂ) ^ m) ^ od g.val.det • L.Y Ψ X (R v g φ)
  poly : ∀ l φ, F.V φ → (∀ r, TA v L.μ L.β (L.LevelIndicator₂ l) r φ ∈ spn {v} φ ∧ Fix v l (TA v L.μ L.β (L.LevelIndicator₂ l) r φ)) ∧ TA v L.μ L.β (L.LevelIndicator₂ l) 0 φ = L.vol l • L.e l φ ∧
    ∀ N : ℕ, (∀ r > (N : ℤ), TA v L.μ L.β (L.LevelIndicator₂ l) r φ = 0) → ∀ X, L.NormalizedLevelZetaSeries l X φ =
      ∑ i ∈ Finset.range (N + 1), X ^ i • ((L.vol l)⁻¹ * (√(q v) : ℂ) ^ ((m + 2) * i)) • TA v L.μ L.β (L.LevelIndicator₂ l) i φ
def Simples : Prop := (∀ U, F.Stable v U → ∀ φ ∈ U, φ ∈ Submodule.span ℂ {ψ | ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E}) ∧ ∀ E, F.Simple v E →
  (∃ (y₀ : G k (m + 1)) (b : G k (m + 1) → ℂ), gv v y₀ = 1 ∧ ∀ φ ∈ E, ∀ y x, gv v y = 1 → co L.c 0 φ (y * finitePlaceEmbedding v x) = b y * co L.c 0 φ (y₀ * finitePlaceEmbedding v x)) ∧
  ∃ l, ∃ φ ∈ E, φ ≠ 0 ∧ Fix v l φ
def SimplesFix : Prop := ∀ U, F.Stable v U → ∀ l, ∀ φ ∈ U, Fix v l φ → φ ∈ Submodule.span ℂ {ψ | Fix v l ψ ∧ ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E}
def Rows : Prop := ∀ l, (∀ i, J v (L.ϖ.val ^ l) i ∈ TsF (kv v) (m + 1)) ∧ J v (L.ϖ.val ^ l) (m + 1) = L.LevelIndicator₂ l ∧ J v (L.ϖ.val ^ l) 0 = restrictToDetValuation 0 (L.LevelIndicator₂ l) ∧
  ∀ i : Fin (m + 1), ∃ B : Finset (Fin (m + 1) → kv v), (B.card : ℝ) = (if 0 < l ∧ i = Fin.last m then 0 else q v ^ (m - i.val)) ∧ (∀ b ∈ B, ‖b‖ ≤ 1 ∧ ∀ h ≤ i, b h = 0) ∧
    ∀ x, J v (L.ϖ.val ^ l) (i.val + 1) x - J v (L.ϖ.val ^ l) i.val x = ∑ b ∈ B, J v (L.ϖ.val ^ l) (i.val + 1) (of.symm ((rowReplacementMatrix L.ϖ.val i b)⁻¹ * of x))
def TamagawaFormula : Prop := ∀ l φ X, F.V φ → Fix v l φ → (L.NormalizedLevelZetaSeries l X φ = 0 → eulerFactorPolynomial L.β X • φ = 0) ∧ ∀ y x, gv v y = 1 → (¬ Antitone x → L.S l φ y x = 0) ∧
  (Antitone x → 0 ≤ x → eulerFactorPolynomial L.β X * L.S l φ y x = ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * L.S l (L.NormalizedLevelZetaSeries l X φ) y (x + ind H))
def LocalFunctionalEquation₃ : Prop := ∀ E l, F.Simple v E → ∀ Ψ ∈ TsF (kv v) (m + 1), ∃ r > (0 : ℝ), ∀ φ ∈ E, ∀ φ' ∈ E, Fix v l φ → Fix v l φ' → ∀ X ≠ 0,
  TranslatedInnerProduct (L.Y Ψ X φ) φ' 1 = r * L.C * X ^ (-L.a - (m + 1) * L.d) * TranslatedInnerProduct φ (L.Y (ConjTransposeFourierTransform v L.μ Ψ) (refl (q v) X) φ') 1
def Deg : Prop := ∀ l : ℕ, (∀ φ, F.V φ → Fix v l φ → ∀ r > l - L.a, TA v L.μ L.β (L.LevelIndicator₂ l) r φ = 0) ∧
  ∀ E, F.Simple v E → ∃ ν : (Fin (m + 1) → kv v) →₀ ℂ, (∀ r ∈ ν.support, ‖r‖ ≤ 1) ∧ ∀ φ ∈ E, ∀ φ' ∈ E, Fix v l φ → Fix v l φ' → ∀ X ≠ (0 : ℂ),
    X ^ (l - L.a) * TranslatedInnerProduct φ (L.NormalizedLevelZetaSeries l (refl (q v) X) φ') 1 = ν.sum fun r b => b * TranslatedInnerProduct (L.Y (Psi v (L.ϖ.val ^ l) r) X (R v (L.g₀ l) φ)) φ' 1
def Least : Prop := 0 ≤ L.a ∧ ∀ U, F.Stable v U → U ≠ ⊥ → ∀ l : ℕ, (∃ φ ∈ U, φ ≠ 0 ∧ Fix v l φ) ↔ L.a ≤ l
open GeneralLinearForms.EigenvectorFromZeros (ep ElementaryShiftOnSequences) in
def Raise : Prop := ∀ l φ, F.V φ → Fix v l φ → ∀ i ≤ m, ep v L.ϖ i φ ∈ spn {v} φ ∧ Fix v (l + 1) (ep v L.ϖ i φ) ∧
  ∀ y, gv v y = 1 → IwahoriForms.NormalizedWhittakerSequence v L.c L.ϖ (ep v L.ϖ i φ) y = ElementaryShiftOnSequences i (IwahoriForms.NormalizedWhittakerSequence v L.c L.ϖ φ y)
def Values : Prop := (∀ (j : ℕ) φ, F.V φ → Fix v (L.a.toNat + j) φ → (∀ y (x : Fin m → ℤ), gv v y = 1 → Antitone x → 0 ≤ x → (∀ i, x i ≤ j) → IwahoriForms.NormalizedWhittakerSequence v L.c L.ϖ φ y x = 0) → φ = 0) ∧
  ∀ φ, L.New φ → φ ≠ 0 → (∀ y x, gv v y = 1 → x (Fin.last m) = 0 → L.S 0 φ y x = schur L.β x * co L.c 0 φ y) ∧ (L.a = 0 → Sat v φ L.β) ∧
    (0 < L.a → L.β.card ≤ m ∧ ∀ i ≤ m, IwahoriForms.IwahoriHeckeOperator₇ v L.ϖ i φ = (EigenvectorFromZeros.nt v m i * L.β.esymm i) • φ)
def OldformBijection : Prop := ∀ j U, F.Stable v U → Set.BijOn (fun φ : Mon m j → G k (m + 1) → ℂ => ∑ γ : Mon m j, L.raise γ (φ γ))
  {φ | ∀ γ, φ γ ∈ U ∧ L.New (φ γ)} {φ | φ ∈ U ∧ Fix v (L.a.toNat + j) φ} ∧
  (F.Simple v U → Set.finrank ℂ {φ | φ ∈ U ∧ Fix v (L.a.toNat + j) φ} = (m + j).choose m)
def Gauss : Prop := ∀ φ, L.New φ → φ ≠ 0 → F.Simple v (spn {v} φ) ∧ ∃ r > (0 : ℝ), L.gauss 1 φ = (r * L.C) • φ
end Loc

def All (P : ∀ {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k}, Loc F v → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m) (v : Pl k) (L : Loc F v), P L
def St_space : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m), (∀ v, Nonempty (Loc F v)) ∧
  ∃ U : Submodule ℂ (G k (m + 1) → ℂ), U ≠ ⊥ ∧ (∀ v, F.Stable v U) ∧ ∀ φ, φ ∈ U ↔ F.V φ
def St_base : Prop := All fun L => L.Base
def St_ops : Prop := All fun L => L.Ops
def St_simple : Prop := All fun {_ _ _ _ _ F v} L => L.Simples ∧ Loc.SimplesFix (F := F) (v := v)
def St_rows : Prop := All fun L => L.Rows
def TamagawaFormulaForAll : Prop := All fun L => L.TamagawaFormula
def NewformFunctionalEquationForAll₂ : Prop := All fun L => L.LocalFunctionalEquation₃
def St_deg : Prop := All fun L => L.Deg
def St_det : Prop := ∀ (Q : ℝ) (N j : ℕ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ[X]) (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ), 0 < Q →
  (∀ X : ℂ, Q * ‖X‖ ^ 2 ≤ 1 → M.det.eval X ≠ 0) → (∀ X ≠ (0 : ℂ), X ^ j • (M.map (·.eval (refl Q X)))ᴴ = M.map (·.eval X) * B) → j = 0
def St_least : Prop := All fun L => L.Least
def St_raise : Prop := All fun L => L.Raise
def St_box : Prop := ∀ (m j : ℕ) (β : Multiset ℂ) (S : (Fin (m + 1) → ℤ) → ℂ) (g : Fin (j + 1) → (Fin (m + 1) → ℤ) → ℂ), β.card ≤ m + 1 →
  (∀ x, ¬ Antitone x → S x = 0 ∧ ∀ i, g i x = 0) →
  (∀ x X, Antitone x → 0 ≤ x → eulerFactorPolynomial β X * S x = ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * g i (x + ind H)) →
  ((∀ x : Fin (m + 1) → ℤ, 0 ≤ x → (∀ i, x i ≤ j) → S x = 0) → ∀ x, 0 ≤ x → S x = 0) ∧ (j = 0 → ∀ x, 0 ≤ x → S x = S 0 * schur β x)
def St_new : Prop := All fun L => L.Values
def OldformDimensionCount : Prop := (∀ m j, (Mon m j).card = (m + j).choose m) ∧ All fun L => L.OldformBijection
def St_gauss : Prop := All fun L => L.Gauss
def HoldsForAllEigenforms (P : ∀ {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}, CuspEigenformOfRank k m → (Pl k →₀ ℕ) → (Pl k → Multiset ℂ) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m) (L : ∀ v, Loc F v) (𝔠 : Pl k →₀ ℕ), (∀ v, 𝔠 v = (L v).a) → P F 𝔠 fun v => (L v).β
def St_gFin : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m) (L : ∀ v, Loc F v), ∃ 𝔠 : Pl k →₀ ℕ, ∀ v, 𝔠 v = (L v).a
def St_gLeast : Prop := HoldsForAllEigenforms fun F 𝔠 _ => LeastLevel F 𝔠
def GlobalOldformsTheorem : Prop := HoldsForAllEigenforms fun F 𝔠 _ => OldformsFromTranslates F 𝔠
def GlobalNewformWhittakerFormula : Prop := HoldsForAllEigenforms fun {k _ _ _ m} F 𝔠 β => Whittaker F 𝔠 β ∧ ∀ (φ : G k (m + 1) → ℂ) D, InCuspidalClass F.f φ → Level 𝔠 φ → IsDif D → ∀ x : G k (m + 1), glInfiniteComponent x = 1 →
  ∃ b : ℂ, ∀ g, co 1 0 φ (jE g * x) = b * co 1 0 φ (jE g * dg fun i => D ^ (m - i.val))
def St_gOne : Prop := HoldsForAllEigenforms fun F 𝔠 _ => Dimension F 𝔠
end GeneralLinearForms.Newforms
