import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable (ka K) in
def Ide : Subgroup (B.HPlace ka K → Kˣ) where
  carrier := {x | {v : B.HPlace ka K | v.1.valuation (x v : K) ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => (ha.union hb).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (by simp [Pi.mul_apply, h.1, h.2])
  inv_mem' := fun {a} ha => ha.subset fun v hv h => hv (by simp [Pi.inv_apply, h])

def IsHecke {R : Type} [CommMonoid R] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) ∧
    (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧
    ∀ x : Ide ka K, (∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1) →
      (∀ v ∈ M, v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) - 1) < 1) → ch x = 1

def IsLocU (v : B.HPlace ka K) (x : Ide ka K) : Prop :=
  (∀ w, w ≠ v → (x : B.HPlace ka K → Kˣ) w = 1) ∧
    v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1

def HeckeConductorPlaces {R : Type} [CommMonoid R] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) :
    Finset (B.HPlace ka K) :=
  M.filter fun v => ∃ x : Ide ka K, IsLocU v x ∧ ch x ≠ 1

def TrivAt {R : Type} [CommMonoid R] (x0 : B.HPlace ka K) (ch : Ide ka K →* Rˣ) : Prop :=
  ∀ x : Ide ka K, (∀ w, w ≠ x0 → (x : B.HPlace ka K → Kˣ) w = 1) → ch x = 1

def piE (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) : Ide ka K :=
  ⟨fun v => pi v ^ E v, E.finite_support.subset fun v hv => by
    by_contra h
    simp only [Function.mem_support, not_not] at h
    exact hv (by simp [h])⟩

def fD (f : Finset (B.HPlace ka K)) : B.HDiv ka K := ∑ v ∈ f, Finsupp.single v 1

variable (ka K) in
abbrev PlaceResidueField (v : B.HPlace ka K) : Type := IsLocalRing.ResidueField v.1

def resLift (v : B.HPlace ka K) (r : PlaceResidueField ka K v) : K :=
  ((IsLocalRing.residue_surjective r).choose : v.1)

theorem resLift_ne_zero (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) :
    resLift v (r : PlaceResidueField ka K v) ≠ 0 := by
  intro h
  have hs := (IsLocalRing.residue_surjective (r : PlaceResidueField ka K v)).choose_spec
  have h0 : (IsLocalRing.residue_surjective (r : PlaceResidueField ka K v)).choose = 0 := by
    apply Subtype.ext; simpa [resLift] using h
  rw [h0, map_zero] at hs
  exact r.ne_zero hs.symm

def residueLiftIdele (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) : Ide ka K :=
  ⟨fun w => if h : w ∈ f then Units.mk0 (resLift w ((u ⟨w, h⟩ : PlaceResidueField ka K w))) (resLift_ne_zero _ _)
    else 1, f.finite_toSet.subset fun w hw => by
      by_contra h
      simp only [Finset.mem_coe] at h
      exact hw (by simp [h])⟩

def onF (f : Finset (B.HPlace ka K)) (a : Ide ka K) : B.HPlace ka K → K :=
  fun w => if w ∈ f then ((a : B.HPlace ka K → Kˣ) w : K) else 0

def HeckeGaussSum₂ {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (PadicAlgCl l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (f : Finset (B.HPlace ka K)) : PadicAlgCl l :=
  ∑ᶠ u : (∀ w : f, (PlaceResidueField ka K w.1)ˣ),
    (ch (piE pi (-K0 - fD f) * residueLiftIdele f u) : PadicAlgCl l) * ψ (om (onF f (piE pi (-K0 - fD f) * residueLiftIdele f u)))

def cf {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → R)
    (ch : Ide ka K →* Rˣ) (f : Finset (B.HPlace ka K)) (j : ℤ) : R :=
  ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ f, E v = 0), la E * (ch (piE pi E) : R)

variable (ka K) in
def WeilDifferentialData (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) : Prop :=
  B.IsGenus ka K g ∧ K0.deg = 2 * g - 2 ∧ (∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) ∧
    (∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D) ∧
    (∀ f : K, om (PadicSections.K.PrincipalRepartition ka f) = 0) ∧
    (∀ D : B.HDiv ka K, (∀ a ∈ PadicSections.K.RrA D, om a = 0) ↔ D ≤ K0) ∧
    (∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K,
      (∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA D) ↔ ∀ a ∈ B.LSp (K0 - D), om (a • ξ) = 0) ∧
    ∀ D : B.HDiv ka K, (Module.finrank ka (B.LSp D) : ℤ) - Module.finrank ka (B.LSp (K0 - D)) =
      D.deg + 1 - g

def WeilDifferentialExists : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∃ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om

variable (ka K) in
def DivisorPlaceFiniteness : Prop :=
  (∀ n : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite) ∧
    (∀ n : ℤ, ∃ S : Finset (B.HDiv ka K), ∀ D : B.HDiv ka K, D.deg = n →
      ∃ D' ∈ S, D - D' ∈ B.Prin ka K) ∧
    ∃ C : ℕ, ∀ n : ℕ, {v : B.HPlace ka K | v.deg = n}.Finite ∧
      {v : B.HPlace ka K | v.deg = n}.ncard ≤ C * Nat.card ka ^ n

def FunctionFieldDivisorFiniteness : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K → DivisorPlaceFiniteness ka K

def hC {R : Type} [CommRing R] (A : Multiset R) (k : ℕ) : R :=
  PowerSeries.coeff k ((A.map fun a => PowerSeries.mk fun n => a ^ n).prod)

def Eul : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) (dg : X → ℕ), (∀ x, 1 ≤ dg x) →
    (∀ n, {x | dg x = n}.Finite) → ∀ A : X → Multiset R,
      PowerSeries.X * PowerSeries.derivative (R := R) (PowerSeries.mk fun n =>
          ∑ᶠ (E : X →₀ ℕ) (_ : (E.sum fun x k => k * dg x) = n), E.prod fun x k => hC (A x) k) =
        (PowerSeries.mk fun n => ∑ᶠ (E : X →₀ ℕ) (_ : (E.sum fun x k => k * dg x) = n),
            E.prod fun x k => hC (A x) k) *
          PowerSeries.mk fun m => if m = 0 then 0 else
            ∑ᶠ (x : X) (_ : dg x ∣ m), (dg x : R) * ((A x).map fun a => a ^ (m / dg x)).sum

def IsHeckeMultiplicative {R : Type} [CommRing R] (la : B.HDiv ka K → R) : Prop :=
  la 0 = 1 ∧ (∀ E E' : B.HDiv ka K, Disjoint E.support E'.support → la (E + E') = la E * la E') ∧
    ∀ (x : B.HPlace ka K) (n : ℕ), la (Finsupp.single x ((n : ℤ) + 2)) =
      la (Finsupp.single x 1) * la (Finsupp.single x ((n : ℤ) + 1)) -
        ((Nat.card ka ^ x.deg : ℕ) : R) * la (Finsupp.single x (n : ℤ))

def HeckeTwistFunctionalEquation {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (x0 : B.HPlace ka K)
    (la : B.HDiv ka K → PadicAlgCl l) : Prop :=
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), x0 ∉ M → IsHecke M ch →
    TrivAt x0 ch → ∀ j : ℤ,
      HeckeGaussSum₂ ψ om pi K0 ch (HeckeConductorPlaces M ch) * (Nat.card ka : PadicAlgCl l) ^ (-j) *
                      cf pi la ch (HeckeConductorPlaces M ch) j =
        HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) *
                        (Nat.card ka : PadicAlgCl l) ^ (-(2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)) *
          cf pi la ch⁻¹ (HeckeConductorPlaces M ch) (2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)

def OrdinaryAtAlmostAllPlaces : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (PadicAlgCl l) NNReal,
    v (p : PadicAlgCl l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om →
  ∀ ψ : AddChar ka (PadicAlgCl l), ψ ≠ 1 →
  ∀ pi : B.HPlace ka K → Kˣ, (∀ V, B.IsUnif V (pi V : K)) →
  ∀ x0 : B.HPlace ka K, x0.deg = 1 → ∀ la : B.HDiv ka K → PadicAlgCl l, IsHeckeMultiplicative la →
    HeckeTwistFunctionalEquation g K0 om ψ pi x0 la →
    (v (la (Finsupp.single x0 1)) = 1 →
      {x : B.HPlace ka K | v (la (Finsupp.single x 1)) ≠ 1}.Finite) ∧
    ∃ x : B.HPlace ka K, v (la (Finsupp.single x 1)) ≠ 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
