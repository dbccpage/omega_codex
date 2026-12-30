import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {K : Type} [Field K]

open Classical in
def IsRingFamilyCalculus (p l : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb) (Fm : PlaceCalculusFamily K)
    (RR : (r : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K r → UnitsGroupRing₂)) : Prop :=
  (∀ r m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RR r m b,
    (∀ i, (fun x => groupRingLambdaCoeff i (e x)) ∈ RR r m b) ∧
    (∀ x ∈ Dat Fm p r m b, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ x ∈ Dat Fm p r m b, ∀ j, 1 ≤ j → e (x.1, x.2.1 * j, x.2.2) = groupRingPowerMap j (e x)) ∧
    ∃ N, 1 ≤ N ∧ ∀ x ∈ Dat Fm p r m b, groupRingSumHom (e x) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}) ∧
  (∀ r m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RR r m b, ∀ σ ∈ Fm.Gla m b, ∀ x ∈ Dat Fm p r m b,
    e (HE.act σ x.1, x.2.1, fun j => σ (x.2.2 j)) = e x) ∧
  (∀ m b, 1 ≤ m → 1 ≤ b →
    (∀ z : Qbˣ, (∃ N, 1 ≤ N ∧ z ^ N = 1) →
      (fun x : PlaceDegreeTuple K 0 => MonoidAlgebra.single (z ^ (x.2.1 / ab p l b)) (1 : ℤ)) ∈ RR 0 m b) ∧
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) →
      (∀ r, ∃ e ∈ RR (r + 1) m b, ∀ x ∈ Dat Fm p (r + 1) m b, ∀ i : ℕ,
        normPowerResidueSymbol p l b x.2.1 (x.2.2 (Fin.last r)) = Fm.ze b x.1 ^ i → e x = MonoidAlgebra.single (om ^ i) 1) ∧
      ∀ i0 : Fin Fm.n, ∃ e ∈ RR 0 m b, ∀ x ∈ Dat Fm p 0 m b, ∀ c, Fm.a x.1 i0 = some c → c ≠ 0 →
        ∀ i : ℕ, normPowerResidueSymbol p l b x.2.1 c = Fm.ze b x.1 ^ i → e x = MonoidAlgebra.single (om ^ i) 1) ∧
  (∀ r m b, ∀ e ∈ RR r m b, (fun x : PlaceDegreeTuple K (r + 1) => e (x.1, x.2.1, Fin.init x.2.2)) ∈ RR (r + 1) m b) ∧
  (∀ r m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RR (r + 1) m b, ∃ e' ∈ RR r m b, ∀ x ∈ Dat Fm p r m b,
    groupRingSumHom (e' x) = ∑ᶠ y ∈ {y : HE.Cl K | y ^ (p ^ x.2.1) = y ∧ (¬ ∃ i, Fm.a x.1 i = some y) ∧
      y ∉ Set.range x.2.2}, groupRingSumHom (e (x.1, x.2.1, Fin.snoc x.2.2 y))) ∧
  (∀ r m b j, 1 ≤ m → 1 ≤ b → m ≤ j → b ≤ j → ∀ y ∈ Dat Fm p r m b, ∃ e ∈ RR r m b,
    ∀ x ∈ Dat Fm p r m b, uMap PP (e x) = if Fm.same m b j r x y then 1 else 0) ∧
  ∀ m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RR 0 m b,
    ∃ (N : Type) (_ : Field N) (_ : Algebra ℚ_[l] N) (_ : FiniteDimensional ℚ_[l] N)
      (_ : TopologicalSpace N) (_ : IsModuleTopology ℚ_[l] N) (ι : Qb →+* AlgebraicClosure N)
      (d₁ d₂ : ℕ) (R₁ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin d₁) N)
      (R₂ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin d₂) N),
      (∀ i j, Continuous fun g => (R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j) ∧
      (∀ i j, Continuous fun g => (R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j) ∧
      (∀ g i j, IsIntegralOverPadicInt l ((R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j)) ∧
      (∀ g i j, IsIntegralOverPadicInt l ((R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j)) ∧
      (∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ →
        HE.below s ∉ S → ∀ g : Fm.Gla m b, HE.InertAt (g : HE.GK K) s → R₁ g = 1 ∧ R₂ g = 1) ∧
      ∀ x ∈ Dat Fm p 0 m b, ∀ g : Fm.Gla m b, HE.Fr p (g : HE.GK K) x.1 x.2.1 →
        ∃ A₁ A₂ : Multiset Qbˣ, e x = ofUnitsMultiset A₁ - ofUnitsMultiset A₂ ∧
          ((R₁ g⁻¹ : Matrix (Fin d₁) (Fin d₁) N).charpoly.map (algebraMap N (AlgebraicClosure N)) =
            (A₁.map fun a => Polynomial.X - Polynomial.C (ι a)).prod) ∧
          ((R₂ g⁻¹ : Matrix (Fin d₂) (Fin d₂) N).charpoly.map (algebraMap N (AlgebraicClosure N)) =
            (A₂.map fun a => Polynomial.X - Polynomial.C (ι a)).prod)


theorem calc_iff_isRingFamilyCalculus (p l : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb) (Fm : PlaceCalculusFamily K) :
    Calc p l PP Fm ↔ ∃ RR, IsRingFamilyCalculus p l PP Fm RR := Iff.rfl

def LevelDataWithPoints (Fm : PlaceCalculusFamily K) (p N m b : ℕ) : Set (PlaceDegreeTuple K N) :=
  {x | (x.1, x.2.1, (Fin.elim0 : Fin 0 → HE.Cl K)) ∈ Dat Fm p 0 m b ∧ ∀ j, x.2.2 j ^ (p ^ x.2.1) = x.2.2 j}

def evalAtPlacePoint {M N : ℕ} (ta : Fin M → ValuationSubring (HE.Cl K) → HE.Cl K) (x : PlaceDegreeTuple K N)
    (P : MvPolynomial (Fin M ⊕ Fin N) ℤ) : HE.Cl K :=
  MvPolynomial.eval₂ (Int.castRingHom _) (Sum.elim (fun i => ta i x.1) x.2.2) P

open Classical in
def PolynomialZeroIndicatorDefinable (p l : ℕ) (PP : ValuationSubring Qb) (Fm : PlaceCalculusFamily K)
    (RR : (r : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K r → UnitsGroupRing₂))
    (DF : ℕ → ℕ → Subring (ValuationSubring (HE.Cl K) → HE.Cl K)) : Prop :=
  ∀ r m b, 1 ≤ m → 1 ≤ b → ∀ (M : ℕ) (ta : Fin M → ValuationSubring (HE.Cl K) → HE.Cl K),
    (∀ i, ta i ∈ DF m b) → ∀ P : MvPolynomial (Fin M ⊕ Fin r) ℤ,
      ∃ e ∈ RR r m b, ∀ x ∈ Dat Fm p r m b, uMap PP (e x) = if evalAtPlacePoint ta x P = 0 then 1 else 0

def ContainsCuspFunctions (Fm : PlaceCalculusFamily K) (DF : ℕ → ℕ → Subring (ValuationSubring (HE.Cl K) → HE.Cl K)) : Prop :=
  ∀ m b, 1 ≤ m → 1 ≤ b → (∀ i, (fun s => (Fm.a s i).getD 0) ∈ DF m b) ∧ Fm.ze b ∈ DF m b

open Classical in
def IsExtendedRingCalculus (p l : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb) (Fm : PlaceCalculusFamily K)
    (RR : (r : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K r → UnitsGroupRing₂))
    (DF : ℕ → ℕ → Subring (ValuationSubring (HE.Cl K) → HE.Cl K))
    (RP : (N : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K N → UnitsGroupRing₂)) : Prop :=
  (∀ N m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RP N m b,
    (∀ i, (fun x => groupRingLambdaCoeff i (e x)) ∈ RP N m b) ∧
    (∀ x ∈ LevelDataWithPoints Fm p N m b, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ x ∈ LevelDataWithPoints Fm p N m b, ∀ j, 1 ≤ j → e (x.1, x.2.1 * j, x.2.2) = groupRingPowerMap j (e x)) ∧
    ∃ N', 1 ≤ N' ∧ ∀ x ∈ LevelDataWithPoints Fm p N m b, groupRingSumHom (e x) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N' = 1}) ∧
  (∀ N m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RP N m b, ∀ σ ∈ Fm.Gla m b, ∀ x ∈ LevelDataWithPoints Fm p N m b,
    e (HE.act σ x.1, x.2.1, fun j => σ (x.2.2 j)) = e x) ∧
  (∀ m b, 1 ≤ m → 1 ≤ b →
    (∀ z : Qbˣ, (∃ N', 1 ≤ N' ∧ z ^ N' = 1) →
      (fun x : PlaceDegreeTuple K 0 => MonoidAlgebra.single (z ^ (x.2.1 / ab p l b)) (1 : ℤ)) ∈ RP 0 m b) ∧
    ∀ om : Qbˣ, IsPrimitiveRoot om (l ^ b) → ∀ N (i : Fin N), ∃ e ∈ RP N m b,
      ∀ x ∈ LevelDataWithPoints Fm p N m b, x.2.2 i ≠ 0 → ∀ j : ℕ,
        normPowerResidueSymbol p l b x.2.1 (x.2.2 i) = Fm.ze b x.1 ^ j → e x = MonoidAlgebra.single (om ^ j) 1) ∧
  (∀ N m b, ∀ e ∈ RP N m b, (fun x : PlaceDegreeTuple K (N + 1) => e (x.1, x.2.1, Fin.init x.2.2)) ∈ RP (N + 1) m b) ∧
  (∀ N m b, 1 ≤ m → 1 ≤ b → ∀ e ∈ RP (N + 1) m b, ∃ e' ∈ RP N m b, ∀ x ∈ LevelDataWithPoints Fm p N m b,
    groupRingSumHom (e' x) = ∑ᶠ y ∈ {y : HE.Cl K | y ^ (p ^ x.2.1) = y},
      groupRingSumHom (e (x.1, x.2.1, Fin.snoc x.2.2 y))) ∧
  (∀ N m b, 1 ≤ m → 1 ≤ b → ∀ (M : ℕ) (ta : Fin M → ValuationSubring (HE.Cl K) → HE.Cl K),
    (∀ i, ta i ∈ DF m b) → ∀ P : MvPolynomial (Fin M ⊕ Fin N) ℤ,
      ∃ e ∈ RP N m b, ∀ x ∈ LevelDataWithPoints Fm p N m b, uMap PP (e x) = if evalAtPlacePoint ta x P = 0 then 1 else 0) ∧
  ∀ m b, RP 0 m b = RR 0 m b

def FamSh (Fm : PlaceCalculusFamily K) (p : ℕ) : Prop :=
  (∀ s ∈ Fm.PL, Function.Injective (Fm.a s)) ∧
  (∀ s ∈ Fm.PL, ∀ s' ∈ Fm.PL, ∀ i, (Fm.a s i).isSome = (Fm.a s' i).isSome) ∧
  (∀ m b, ∀ σ ∈ Fm.Gla m b, ∀ s ∈ Fm.PL, HE.act σ s ∈ Fm.PL ∧
    ∀ i, Fm.a (HE.act σ s) i = Option.map σ (Fm.a s i)) ∧
  (∀ m b, ∀ x ∈ Dat Fm p 0 m b, ∀ i c, Fm.a x.1 i = some c → c ^ (p ^ x.2.1) = c)

def RefinedPlaceCalculusImplication : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb) (K : Type) [Field K] (Fm : PlaceCalculusFamily K)
    (RR : (r : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K r → UnitsGroupRing₂))
    (DF : ℕ → ℕ → Subring (ValuationSubring (HE.Cl K) → HE.Cl K)),
    p.Prime → FamSh Fm p → IsRingFamilyCalculus p l PP Fm RR → PolynomialZeroIndicatorDefinable p l PP Fm RR DF → ContainsCuspFunctions Fm DF → ∃ RP, IsExtendedRingCalculus p l PP Fm RR DF RP

end HR
end G
end PadicSections
