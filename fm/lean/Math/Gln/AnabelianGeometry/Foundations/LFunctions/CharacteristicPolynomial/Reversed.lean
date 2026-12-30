import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k]
  [Algebra k L] [Algebra K L]

def ReversedCharpolyWeighted {R J : Type} [CommRing R] [Algebra k R] [Fintype J] (r : J → R) {n : ℕ}
    (M : J → Matrix (Fin n) (Fin n) k) : Polynomial R :=
  (∑ j, r j • (M j).map (algebraMap k R)).charpolyRev

def TraceFormulaHypotheses (c : GeometricCurveData ka K k L) (Bd : Finset (B.HPlace ka K)) (E D : B.HDiv k L) {J : Type}
    [Fintype J] (h : J → L) (n : ℕ) (b : Module.Basis (Fin n) k (B.LSp (c.K0 + D)))
    (M : J → Matrix (Fin n) (Fin n) k) : Prop :=
  Bd.Nonempty ∧ (∀ x, c.bl x ∉ Bd → D x = -E x ∧ ∀ j, Og x (h j) (Nat.card ka * E (c.fr x) - E x)) ∧
    (∀ x, c.bl x ∈ Bd → ∀ j, Og x (h j) (D x + 1 - Nat.card ka * D (c.fr x))) ∧ 0 < D.deg ∧
    ∀ j i, c.C (h j * b i) = ∑ a, M j a i • (b a : L)
end

def AndEx : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (Bd S : Finset (B.HPlace ka K))
  (E D : B.HDiv k L) (J : Type) [Fintype J] (h : J → L) (n : ℕ)
  (b : Module.Basis (Fin n) k (B.LSp (c.K0 + D))) (M : J → Matrix (Fin n) (Fin n) k),
  TraceFormulaHypotheses c Bd E D h n b M → Bd ⊆ S → ∃ (D' : B.HDiv k L) (n' : ℕ)
    (b' : Module.Basis (Fin n') k (B.LSp (c.K0 + D'))) (M' : J → Matrix (Fin n') (Fin n') k),
    TraceFormulaHypotheses c S E D' h n' b' M'

def EulerFactorEnlargePlaces : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ pi => ∀ (Bd S : Finset (B.HPlace ka K))
  (E D D' : B.HDiv k L) (R J : Type) [CommRing R] [Algebra k R] [Fintype J] (r : J → R) (h : J → L)
  (n n' : ℕ) (b : Module.Basis (Fin n) k (B.LSp (c.K0 + D)))
  (b' : Module.Basis (Fin n') k (B.LSp (c.K0 + D'))) (M : J → Matrix (Fin n) (Fin n) k)
  (M' : J → Matrix (Fin n') (Fin n') k), Bd ⊆ S → TraceFormulaHypotheses c Bd E D h n b M →
  TraceFormulaHypotheses c S E D' h n' b' M' →
  ReversedCharpolyWeighted r M' = ReversedCharpolyWeighted r M * ∏ v ∈ S \ Bd, (1 - Polynomial.C (c.SectionNormAtPlace pi E r h v) * Polynomial.X ^ v.deg)

def ReversedCharpolyOneUpToDegree : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (B.HPlace ka K))
  (E D : B.HDiv k L) (R J : Type) [CommRing R] [Algebra k R] [Fintype J] (r : J → R) (h : J → L)
  (n : ℕ) (b : Module.Basis (Fin n) k (B.LSp (c.K0 + D))) (M : J → Matrix (Fin n) (Fin n) k)
  (N : ℕ), TraceFormulaHypotheses c S E D h n b M → (∀ v : B.HPlace ka K, v.deg ≤ N → v ∈ S) →
  (∀ x, E x ≠ 0 → c.bl x ∈ S) → ∀ i ≤ N, (ReversedCharpolyWeighted r M).coeff i = if i = 0 then 1 else 0

def AndEul : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
  B.IsFunField ka K → ∀ (R : Type) [CommRing R] (a : B.HPlace ka K → R)
  (Bd S : Finset (B.HPlace ka K)) (m : ℕ) (P : Polynomial R), Bd ⊆ S →
  (∀ v : B.HPlace ka K, v.deg ≤ m → v ∈ S) →
  (∀ i ≤ m, (P * ∏ v ∈ S \ Bd, (1 - Polynomial.C (a v) * Polynomial.X ^ v.deg)).coeff i =
    if i = 0 then 1 else 0) →
  P.coeff m = ∑ᶠ (d : B.HDiv ka K) (_ : 0 ≤ d ∧ d.deg = m ∧ ∀ v ∈ Bd, d v = 0),
    ∏ v ∈ d.support, a v ^ (d v).toNat

theorem traceFormulaModP_of_reversedCharpoly (hEx : AndEx) (hEu : EulerFactorEnlargePlaces) (hVa : ReversedCharpolyOneUpToDegree) (hEul : AndEul) : TraceFormulaModP := by
  intro ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hOK
  intro Bd E D R J _ _ _ r h n b M hne hoff hon hdeg hM m
  have hV : TraceFormulaHypotheses c Bd E D h n b M := ⟨hne, hoff, hon, hdeg, hM⟩
  obtain ⟨-, -, C, hC⟩ := functionFieldDivisorFiniteness_holds ka K hK
  have hfin : {v : B.HPlace ka K | v.deg ≤ m}.Finite := by
    have : {v : B.HPlace ka K | v.deg ≤ m} = ⋃ i ∈ Finset.range (m + 1), {v | v.deg = i} := by
      ext v; simp [Nat.lt_succ_iff]
    rw [this]
    exact Set.Finite.biUnion (Finset.finite_toSet _) (fun i _ => (hC i).1)
  let S : Finset (B.HPlace ka K) := Bd ∪ hfin.toFinset ∪ E.support.image c.bl
  have hBS : Bd ⊆ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hdS : ∀ v : B.HPlace ka K, v.deg ≤ m → v ∈ S := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (hfin.mem_toFinset.2 hv))
  have hES : ∀ x, E x ≠ 0 → c.bl x ∈ S := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, Finsupp.mem_support_iff.2 hx, rfl⟩)
  obtain ⟨D', n', b', M', hV'⟩ := hEx ka K k L c g K0 om pi hK hW hpi hOK Bd S E D J h n b M hV hBS
  have hva := hVa ka K k L c g K0 om pi hK hW hpi hOK S E D' R J r h n' b' M' m hV' hdS hES
  have heu := hEu ka K k L c g K0 om pi hK hW hpi hOK Bd S E D D' R J r h n n' b b' M M' hBS hV hV'
  exact hEul ka K hK R (c.SectionNormAtPlace pi E r h) Bd S m (ReversedCharpolyWeighted r M) hBS hdS
    (fun i hi => by rw [← heu]; exact hva i hi)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
