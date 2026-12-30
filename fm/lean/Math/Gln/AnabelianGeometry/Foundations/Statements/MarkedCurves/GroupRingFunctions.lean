import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

abbrev Qb : Type := AlgebraicClosure ℚ

abbrev UnitsGroupRing₂ : Type := MonoidAlgebra ℤ Qbˣ

def groupRingPowerMap (j : ℕ) : UnitsGroupRing₂ →+* UnitsGroupRing₂ := MonoidAlgebra.mapDomainRingHom ℤ (powMonoidHom j : Qbˣ →* Qbˣ)

def groupRingSumHom : UnitsGroupRing₂ →+* Qb := (MonoidAlgebra.lift ℤ Qb Qbˣ (Units.coeHom Qb)).toRingHom

def oneAdd (x : Qbˣ) : (PowerSeries UnitsGroupRing₂)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + PowerSeries.C (MonoidAlgebra.single x (1 : ℤ)) * PowerSeries.X)).unit

def laT (e : UnitsGroupRing₂) : PowerSeries UnitsGroupRing₂ := ((Finsupp.prod e.coeff fun x n => oneAdd x ^ n : (PowerSeries UnitsGroupRing₂)ˣ) : PowerSeries UnitsGroupRing₂)

def groupRingLambdaCoeff (i : ℕ) (e : UnitsGroupRing₂) : UnitsGroupRing₂ := PowerSeries.coeff i (laT e)


def unitResidue₂ (PP : ValuationSubring Qb) (x : Qbˣ) (h : PP.valuation (x : Qb) = 1) :
    (IsLocalRing.ResidueField PP)ˣ :=
  Units.map (IsLocalRing.residue PP).toMonoidHom (PP.unitGroupMulEquiv ⟨x, (PP.mem_unitGroup_iff x).2 h⟩)

open Classical in
def uMap (PP : ValuationSubring Qb) (e : UnitsGroupRing₂) : MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ :=
  e.coeff.sum fun x n => if h : PP.valuation (x : Qb) = 1 then MonoidAlgebra.single (unitResidue₂ PP x h) n else 0

abbrev PlaceDegreeTuple (K : Type) [Field K] (r : ℕ) : Type := ValuationSubring (HE.Cl K) × ℕ × (Fin r → HE.Cl K)

structure PlaceCalculusFamily (K : Type) [Field K] where
  n : ℕ
  PL : Set (ValuationSubring (HE.Cl K))
  a : ValuationSubring (HE.Cl K) → Fin n → Option (HE.Cl K)
  Gla : ℕ → ℕ → Subgroup (HE.GK K)
  ze : ℕ → ValuationSubring (HE.Cl K) → HE.Cl K
  same : ℕ → ℕ → ℕ → (r : ℕ) → PlaceDegreeTuple K r → PlaceDegreeTuple K r → Prop

variable {K : Type} [Field K]

def Dat (Fm : PlaceCalculusFamily K) (p r m b : ℕ) : Set (PlaceDegreeTuple K r) :=
  {x | x.1 ∈ Fm.PL ∧ (∃ g ∈ Fm.Gla m b, HE.Fr p g x.1 x.2.1) ∧ Function.Injective x.2.2 ∧
    ∀ j, x.2.2 j ^ (p ^ x.2.1) = x.2.2 j ∧ ¬ ∃ i, Fm.a x.1 i = some (x.2.2 j)}

def ab (p l b : ℕ) : ℕ := orderOf ((p : ZMod (l ^ b)))

def normPowerResidueSymbol (p l b d : ℕ) (y : HE.Cl K) : HE.Cl K :=
  (y ^ ((p ^ d - 1) / (p ^ ab p l b - 1))) ^ ((p ^ ab p l b - 1) / l ^ b)


def IsIntegralOverPadicInt (l : ℕ) [Fact l.Prime] {N : Type} [Field N] [Algebra ℚ_[l] N] (x : N) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧ (f.map ((algebraMap ℚ_[l] N).comp PadicInt.Coe.ringHom)).eval x = 0

def ofUnitsMultiset (A : Multiset Qbˣ) : UnitsGroupRing₂ := (A.map fun a => MonoidAlgebra.single a (1 : ℤ)).sum

open Classical in
def Calc (p l : ℕ) [Fact l.Prime] (PP : ValuationSubring Qb) (Fm : PlaceCalculusFamily K) : Prop :=
  ∃ RR : (r : ℕ) → ℕ → ℕ → Subring (PlaceDegreeTuple K r → UnitsGroupRing₂),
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

end HR
end G
end PadicSections
