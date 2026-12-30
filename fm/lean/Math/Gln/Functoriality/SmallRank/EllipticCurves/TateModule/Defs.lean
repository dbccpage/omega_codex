import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.LocalHypotheses
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
structure IsEllipticCurveOver (k : Fld) (W : WeierstrassCurve Qb) : Prop where
  fd : FiniteDimensional ℚ k
  a₁ : W.a₁ ∈ k
  a₂ : W.a₂ ∈ k
  a₃ : W.a₃ ∈ k
  a₄ : W.a₄ ∈ k
  a₆ : W.a₆ ∈ k
  ne : W.Δ ≠ 0
def act (W : WeierstrassCurve Qb) (g : G) : Pt W → Pt W := pm W W g
def tf (k : Fld) (W : WeierstrassCurve Qb) (n : ℕ) : Fld :=
  k ⊔ IntermediateField.adjoin ℚ {z | ∃ x y h, n • (.some x y h : Pt W) = 0 ∧ (z = x ∨ z = y)}
def IsValuationRingOf (O : ValuationSubring Qb) (P : Ideal Zb) : Prop :=
  ∀ x : Zb, (x : Qb) ∈ O ∧ (x ∈ P ↔ O.valuation x < 1)
def rs (O : ValuationSubring Qb) (x : Qb) : IsLocalRing.ResidueField O :=
  if h : x ∈ O then IsLocalRing.residue O ⟨x, h⟩ else 0
def normOfPlaceUnder (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
def GoodAt (k : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (a : ℤ) : Prop :=
  ∃ (O : ValuationSubring Qb) (C : VariableChange Qb) (W' : WeierstrassCurve (IsLocalRing.ResidueField O)),
    IsValuationRingOf O P ∧ ((C.u : Qb) ∈ k ∧ C.r ∈ k ∧ C.s ∈ k ∧ C.t ∈ k) ∧ Gd O.valuation (rs O) (C • W) W' ∧
    a = T.trF W' (normOfPlaceUnder k P)
variable {l : ℕ} [Fact l.Prime]
def Tate (k : Fld) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → Pt W) (ρ : Rep 2 ℤ_[l]) : Prop :=
  Bas l e ∧ ∀ g ∈ Gal k, Mx l e (act W g) (ρ g).val
def zO (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ol l :=
  ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict (Ol l).toSubring fun x => by
    show ‖algebraMap ℚ_[l] (Ql l) x‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_algebraMap']; exact x.2
def du (ρ : Rep 2 ℤ_[l]) : Rep 2 (Ol l) := fun g => Matrix.GeneralLinearGroup.map (zO l)
  ⟨((ρ g)⁻¹.val)ᵀ, (ρ g).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
def md (ρ : Rep 2 ℤ_[l]) : Rep 2 (ZMod l) := fun g => Matrix.GeneralLinearGroup.map PadicInt.toZMod (ρ g)
def IsDihedralCurve (k : Fld) (W : WeierstrassCurve Qb) : Prop := ∃ K : Fld, k ≤ K ∧ k.relfinrank K = 2 ∧
  ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → GoodAt k W P 0
def SplC (p : ℕ) (N : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal N
def Full (k : Fld) (ρ : Rep 2 ℤ_[l]) : Prop :=
  ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k ⊓ Gal (cyc l), md ρ g = s

namespace T
def N2s : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p f q : ℕ) [CharP K p] (W : WeierstrassCurve K)
  (F : K →+* K) (m : ℤ), p.Prime → 0 < f → q = p ^ f → (∀ x, F x = x ^ q) → W.map F = W → W.Δ ≠ 0 →
  2 * m = trF W q → m ^ 2 = q → ∀ P, pm W W F P = m • P
def TateModuleExistence : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), IsEllipticCurveOver k W →
  (∀ g ∈ Gal k, ∀ P Q, act W g (P + Q) = act W g P + act W g Q) ∧
  (∀ g ∈ Gal k, ∀ h ∈ Gal k, ∀ P, act W (g * h) P = act W g (act W h P)) ∧ (∀ P, act W 1 P = P) ∧
  (∀ n, n ≠ 0 → FiniteDimensional ℚ (tf k W n) ∧ GalOver k (tf k W n) ∧
    ∀ g, g ∈ Gal (tf k W n) ↔ g ∈ Gal k ∧ ∀ P, n • P = 0 → act W g P = P) ∧
  ∀ (l : ℕ) [Fact l.Prime], (∃ (e : ℕ → Fin 2 → Pt W) (ρ : Rep 2 ℤ_[l]), Tate k W e ρ) ∧
    ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → IsHom (Gal k) ρ ∧ IsRep (Gal k) (du ρ) ∧
      (∀ n, ∀ g ∈ Gal k, g ∈ Gal (tf k W (l ^ n)) ↔ ∀ i j, (l : ℤ_[l]) ^ n ∣ ((ρ g).val - 1) i j) ∧
      ∀ e' ρ', Tate k W e' ρ' → Iso (Gal k) ρ ρ'
def GoodReductionBasics : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), IsEllipticCurveOver k W →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a) ∧
  ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → GoodAt k W P a → (∀ a', GoodAt k W P a' → a = a') ∧
    (∀ g ∈ Gal k, GoodAt k W (g • P) a) ∧ a ^ 2 ≤ 4 * normOfPlaceUnder k P ∧
    ∀ k', k ≤ k' → FiniteDimensional ℚ k' → (∃ a', GoodAt k' W P a') ∧ (loc k P ≤ Gal k' → GoodAt k' W P a)
def TateModuleGoodReduction : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (P : Ideal Zb) (a : ℤ), IsEllipticCurveOver k W → Tate k W e ρ → P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P →
  Unram k P ρ ∧ ∀ φ, IsFrob k P φ → (ρ φ).val.trace = a ∧ (ρ φ).val.det = normOfPlaceUnder k P ∧
    ∀ m : ℤ, 2 * m = a → m ^ 2 = normOfPlaceUnder k P → (ρ φ).val = (m : ℤ_[l]) • 1
def TateDeterminantCyclotomic : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]),
  IsEllipticCurveOver k W → Tate k W e ρ → ∀ g ∈ Gal k, (ρ g).val.det = (cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ)
def OrdinaryUnramifiedQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (P : Ideal Zb) (a : ℤ), IsEllipticCurveOver k W → Tate k W e ρ → P.IsMaximal → GoodAt k W P a → (l : Zb) ∈ P → ¬ (l : ℤ) ∣ a →
  ∃ X : GL (Fin 2) ℤ_[l], (∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0) ∧
    (∀ g ∈ Ine P ⊓ Gal k, (X * ρ g * X⁻¹).val 1 1 = 1) ∧
    ∀ φ, IsFrob k P φ → (X * ρ φ * X⁻¹).val 1 1 ^ 2 - a * (X * ρ φ * X⁻¹).val 1 1 + normOfPlaceUnder k P = 0
def FiveTorsionSplitOrdinary : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb) (p : ℕ) (P : Ideal Zb) (a : ℤ), IsEllipticCurveOver k W → p.Prime → 5 < p →
  SplC p (tf k W 5) → P.IsMaximal → (p : Zb) ∈ P → GoodAt k W P a → normOfPlaceUnder k P = p ∧ ¬ (p : ℤ) ∣ a ∧ a ^ 2 < 4 * p
def EllipticBigImage₃ : Prop := ∀ (k N : Fld) (W : WeierstrassCurve Qb) (b : ℕ), TR k → IsEllipticCurveOver k W → ¬ IsDihedralCurve k W →
  FiniteDimensional ℚ N → ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l N ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a) ∧
    ∀ e (ρ : Rep 2 ℤ_[l]), Tate k W e ρ → Full k ρ
end T
end EllipticTateModule
