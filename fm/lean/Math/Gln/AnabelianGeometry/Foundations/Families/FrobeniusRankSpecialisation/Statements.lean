import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.AbstractModelGenerators
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.Statements

namespace PadicSections
namespace G
namespace HR

open B
open Classical

noncomputable def evalPolyAtPlaceValues (M : FilteredFunctionFieldFamily) {r Mn : ℕ} (Y : Fin Mn → M.AA) (Fq : MvPolynomial (Fin r × Fin Mn) M.DX)
    (o : M.O) (x : Fin r → HPlace M.k (M.L o)) : M.k :=
  MvPolynomial.eval₂ (evalDefinableValue M o) (fun ia => valAt (x ia.1) (evalDefinableFunction M o (Y ia.2))) Fq

def CurveMonicEquationData {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L] (ρ : R →+* L) (c : HPlace k L)
    (g q : ℕ) (f f' : L) (Ph Ph' : Polynomial (Polynomial R))
    (y : Fin (2 * g + 1) → L) (n : Fin (2 * g + 1) → ℤ) (y' : Fin (2 * g + 2) → L) (n' : Fin (2 * g + 2) → ℤ)
    (P : Fin (2 * g + 1) → Fin (2 * g + 1) → Fin (2 * g + 1) → Polynomial R)
    (P' : Fin (2 * g + 2) → Fin (2 * g + 2) → Fin (2 * g + 2) → Polynomial R) : Prop :=
  PoleEx c (2 * g + 1) f ∧ PoleEx c (2 * g + 2) f' ∧
  Algebra.IsSeparable (IntermediateField.adjoin k {f}) L ∧ Algebra.IsSeparable (IntermediateField.adjoin k {f'}) L ∧
  Ph.eval₂ (Polynomial.eval₂RingHom ρ f) f' = 0 ∧ Ph'.eval₂ (Polynomial.eval₂RingHom ρ f') f = 0 ∧
  IsLeastPoleOrderInClass c (2 * g + 1) y n ∧ IsLeastPoleOrderInClass c (2 * g + 2) y' n' ∧
  (∀ i i', y i * y i' ^ q = ∑ κ, (P i i' κ).eval₂ ρ f * y κ) ∧
  (∀ j j', y' j * y' j' ^ q = ∑ κ, (P' j j' κ).eval₂ ρ f' * y' κ)

def FamilyMonicEquationsExist : Prop := ∀ (p g al : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → 1 ≤ al →
  ∃ (f f' : M.AA) (Ph Ph' : Polynomial (Polynomial M.DX)) (De De' : Polynomial M.DX)
    (a b a' b' : Polynomial (Polynomial M.DX))
    (y : Fin (2 * g + 1) → M.AA) (n : Fin (2 * g + 1) → ℤ) (y' : Fin (2 * g + 2) → M.AA) (n' : Fin (2 * g + 2) → ℤ)
    (P : Fin (2 * g + 1) → Fin (2 * g + 1) → Fin (2 * g + 1) → Polynomial M.DX)
    (P' : Fin (2 * g + 2) → Fin (2 * g + 2) → Fin (2 * g + 2) → Polynomial M.DX),
    Ph.Monic ∧ Ph.natDegree = 2 * g + 1 ∧ Ph'.Monic ∧ Ph'.natDegree = 2 * g + 2 ∧
    Polynomial.C De = a * Ph + b * Ph.derivative ∧ Polynomial.C De' = a' * Ph' + b' * Ph'.derivative ∧
    De.map M.cl ≠ 0 ∧ De'.map M.cl ≠ 0 ∧
    CurveMonicEquationData (M.io.comp M.cl) M.c1 g (p ^ al) (M.cL f) (M.cL f') Ph Ph' (fun i => M.cL (y i)) n
      (fun j => M.cL (y' j)) n' P P' ∧
    ∀ᶠ o in M.AF, CurveMonicEquationData ((algebraMap M.k (M.L o)).comp (evalDefinableValue M o)) (M.c o) g (p ^ al) (evalDefinableFunction M o f) (evalDefinableFunction M o f')
      Ph Ph' (fun i => evalDefinableFunction M o (y i)) n (fun j => evalDefinableFunction M o (y' j)) n' P P'

def WeightedTuplePolynomialConditions : Prop := ∀ (p g l : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → l.Prime → l ≠ p →
  ∃ (r : ℕ) (μ : Fin (r + 1) → ℤ) (de Mn nu : ℕ) (Y : Fin Mn → M.AA)
    (Fq : Fin nu → MvPolynomial (Fin (r + 1) × Fin Mn) M.DX),
    μ 0 = 0 ∧ ¬ l ∣ de * ∑ i, (μ i).toNat ∧
    ∀ᶠ o in M.AF,
      {x : Fin (r + 1) → HPlace M.k (M.L o) | (∀ i, x i ≠ M.c o) ∧ ∀ ν, evalPolyAtPlaceValues M Y (Fq ν) o x = 0}.ncard = de ∧
      {x : Fin (r + 1) → HPlace M.k (M.L o) | (∀ i, x i ≠ M.c o) ∧ ∀ ν, evalPolyAtPlaceValues M Y (Fq ν) o x = 0}.Finite ∧
      ∀ x : Fin (r + 1) → HPlace M.k (M.L o), (∀ i, x i ≠ M.c o) → (∀ ν, evalPolyAtPlaceValues M Y (Fq ν) o x = 0) →
        Function.Injective x ∧ ∃ h : M.L o, h ≠ 0 ∧ IsDivOf M.k (M.L o) h (∑ i, Finsupp.single (x i) (μ i))

def RanksGenerateIndicator : Prop := ∀ (p g al : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → 1 ≤ al → 2 < p ^ al →
  ∀ KK : Finset ℕ, 1 ∈ KK → (∀ k ∈ KK, 1 ≤ k ∧ k < p ^ al - 1) →
    (∀ k ∈ KK, ∀ i < al, k = p ^ i % (p ^ al - 1) → k = 1) →
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → M.AA) (rh : ι → ℕ → ℕ),
    (fun k : KK => if (k : ℕ) = 1 then (1 : ℤ) else 0) ∈
      Subring.closure (Set.range fun i => fun k : KK => (rh i k : ℤ)) ∧
    ∀ᶠ o in M.AF, ∀ i, ∀ k ∈ KK, evalDefinableFunction M o (H i) ≠ 0 ∧ evalDefinableFunction M o (H i) ∈ regularOffPlace (M.c o) ∧
      IsFunctionStableRank (M.c o) (p ^ al) (evalDefinableFunction M o (H i) ^ k) (rh i k)

def ExistsShiftPolynomialOfSeparable : Prop := ∃ q1 : ℕ → ℕ, ∀ (p g al : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → 1 ≤ al → 2 < p ^ al →
  q1 g ≤ p ^ al → ∀ pm : Polynomial M.DX, pm.Monic → (∀ᶠ o in M.AF, (pm.map (evalDefinableValue M o)).Separable) →
  ∃ (sh : M.DX) (f f' : M.AA) (Mn : ℕ) (Y : Fin Mn → M.AA) (h : MvPolynomial (Fin 2 × Fin Mn) M.DX),
    ∀ᶠ o in M.AF, ∀ (e : ℕ) (s : ConstantPreservingAut₃ M.k (M.L o)) (ph : Equiv.Perm (HPlace M.k (M.L o) × HPlace M.k (M.L o)))
      (th : M.k), 1 ≤ e →
      (∀ a : M.k, s.σ (algebraMap M.k (M.L o) a) = algebraMap M.k (M.L o) (a ^ (p ^ (al * e)))) →
      (∀ r : ℕ, 1 ≤ r → {P0 : HPlace M.k (M.L o) | (HPlace.push s)^[r] P0 = P0}.Finite) →
      HPlace.push s (M.c o) = M.c o → (∀ Z : M.AA, s.σ (evalDefinableFunction M o Z) = evalDefinableFunction M o Z) →
      th ^ (p ^ (al * e)) = th → (pm.map (evalDefinableValue M o)).eval th = 0 →
      (∀ x, ph x = (HPlace.push s x.1, HPlace.push s x.2)) →
      weightedOrbitZeta ph (fun x => if x.1 ≠ M.c o ∧ x.2 ≠ M.c o ∧
          valAt x.1 (evalDefinableFunction M o f) + valAt x.2 (evalDefinableFunction M o f') - evalDefinableValue M o sh = th then
          evalPolyAtPlaceValues M Y h o ![x.1, x.2] ^ ((p ^ (al * e) - 1) / (p ^ al - 1)) else (0 : M.k)) =
        (1 : PowerSeries M.k) - (PowerSeries.X : PowerSeries M.k)

end HR
end G
end PadicSections
