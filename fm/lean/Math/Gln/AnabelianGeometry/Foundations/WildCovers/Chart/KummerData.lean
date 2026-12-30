import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {h d : ℕ}

structure S5Geo2 (q : ℕ) [Fact q.Prime] (h d : ℕ) extends WildBranchData q h d where
  K2 : (Fin h → ℤ_[q]) → Subfield ℂ_[q]
  E : (Fin h → ℤ_[q]) → ℕ → Subfield ℂ_[q]
  M0 : ℕ
  a : (Fin h → ℤ_[q]) → Fin d → ℂ_[q] → ℂ_[q]
  B : (Fin h → ℤ_[q]) → ℕ → RingAut ℂ_[q] → (Fin h → ℤ_[q]) → (Fin h → ℤ_[q]) → ℂ_[q]

def IsPadicLogOnPrincipalUnits (Lg : ℂ_[q] → ℂ_[q]) : Prop :=
  ∀ x : ℂ_[q], ‖x - 1‖ < 1 →
    HasSum (fun n : ℕ => (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * (x - 1) ^ (n + 1)) (Lg x)

def KummerFieldsStable (g : S5Geo2 q h d) : Prop :=
  0 < g.M0 ∧ ∀ (e : Fin h → ℤ_[q]) (m m' : ℕ), g.K2 e ≤ g.E e m' ∧
    (∀ x ∈ g.K2 e, g.ps m x ∈ g.K2 e) ∧ (∀ x ∈ g.E e m', g.ps m x ∈ g.E e m')

def IsClosedDiscretelyValuedSubfieldFamily (g : S5Geo2 q h d) : Prop :=
  ∀ e : Fin h → ℤ_[q], IsClosed (g.K2 e : Set ℂ_[q]) ∧
    (∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ g.K2 e, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) ∧
    ∀ p : Polynomial ℂ_[q], p.Monic → 0 < p.natDegree →
      (∀ n, p.coeff n ∈ g.K2 e ∧ ‖p.coeff n‖ ≤ 1) →
      ∃ x ∈ g.K2 e, ‖x‖ ≤ 1 ∧ ‖p.eval x‖ < 1

def BranchZeroMemKummerBase (g : S5Geo2 q h d) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (i : Fin d) (t0 : ℂ_[q]), ‖t0‖ ≤ g.ρ →
    (fun j => PadicIntToPadicComplex₇ (e j)) ⬝ᵥ L6_ev (g.v i) t0 = 0 →
    (∀ t : ℂ_[q], ‖t‖ ≤ g.ρ → (fun j => PadicIntToPadicComplex₇ (e j)) ⬝ᵥ L6_ev (g.v i) t = 0 → t = t0) →
    t0 ∈ g.K2 e

def KummerPrincipalUnitLogarithmOnDisc (g : S5Geo2 q h d) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (i : Fin d) (t : ℂ_[q]), ‖t‖ ≤ g.ρ → t ∈ g.K2 e →
    g.a e i t ∈ g.K2 e ∧ ‖g.a e i t - 1‖ < 1 ∧
    ∀ Lg : ℂ_[q] → ℂ_[q], IsPadicLogOnPrincipalUnits Lg →
      Lg (g.a e i t) = (g.M0 : ℂ_[q]) * ((fun j => PadicIntToPadicComplex₇ (e j)) ⬝ᵥ L6_ev (g.u i) t)

def FixesSubfieldAndRootsOfUnity (g : S5Geo2 q h d) (e : Fin h → ℤ_[q]) (m' : ℕ) (σ : RingAut ℂ_[q]) : Prop :=
  (∀ x ∈ g.K2 e, σ x = x) ∧ ∀ ζ : ℂ_[q], ζ ^ (q ^ m') = 1 → σ ζ = ζ

def HasKummerPairing (g : S5Geo2 q h d) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m' : ℕ) (σ τ : RingAut ℂ_[q]), FixesSubfieldAndRootsOfUnity g e m' σ → FixesSubfieldAndRootsOfUnity g e m' τ →
    (∀ e1 e2, g.B e m' σ e1 e2 ^ (q ^ m') = 1) ∧
    (∀ e1 e1' e2, g.B e m' σ (e1 + e1') e2 = g.B e m' σ e1 e2 * g.B e m' σ e1' e2) ∧
    (∀ e1 e2 e2', g.B e m' σ e1 (e2 + e2') = g.B e m' σ e1 e2 * g.B e m' σ e1 e2') ∧
    (∀ e1 e2, g.B e m' (σ * τ) e1 e2 = g.B e m' σ e1 e2 * g.B e m' τ e1 e2) ∧
    (∀ (m : ℕ) e1 e2, g.B e m' ((g.ps m)⁻¹ * σ * g.ps m) e1 e2 =
      (g.ps m)⁻¹ (g.B e m' σ (g.A m *ᵥ e1) (g.A m *ᵥ e2))) ∧
    ((∀ e1 e2, g.B e m' σ e1 e2 = 1) ↔ ∀ x ∈ g.E e m', σ x = x)

def KummerExtensionGenerated (g : S5Geo2 q h d) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m' : ℕ), (∀ ζ : ℂ_[q], ζ ^ (q ^ m') = 1 → ζ ∈ g.E e m') ∧
    ∃ (n : ℕ) (b : Fin n → ℂ_[q]), (∀ j, b j ∈ g.E e m') ∧
      ∀ x ∈ g.E e m', ∃ c : Fin n → ℂ_[q], (∀ j, c j ∈ g.K2 e) ∧ x = ∑ j, c j * b j

def AllBranchAndKummerConditions (g : S5Geo2 q h d) : Prop :=
  AllBranchConditions g.toWildBranchData ∧ KummerFieldsStable g ∧ IsClosedDiscretelyValuedSubfieldFamily g ∧ BranchZeroMemKummerBase g ∧ KummerPrincipalUnitLogarithmOnDisc g ∧ HasKummerPairing g ∧
    KummerExtensionGenerated g

noncomputable def PadicIntVectorToPadicComplex (e : Fin h → ℤ_[q]) : Fin h → ℂ_[q] := fun j => PadicIntToPadicComplex₇ (e j)

theorem padicIntVectorToPadicComplex_mulVec (A : Matrix (Fin h) (Fin h) ℤ_[q]) (e : Fin h → ℤ_[q]) :
    PadicIntVectorToPadicComplex (A *ᵥ e) = A.map PadicIntToPadicComplex₇ *ᵥ PadicIntVectorToPadicComplex e := by
  funext j
  exact RingHom.map_mulVec PadicIntToPadicComplex₇ A e j

theorem isometry_pow_primitive_eq_of_matrix_pow (hPs : IsometryEquivarianceOfCoeffAction) (c : S5Chart q h d) (hZ : ChartZerosSimpleTateSeries c)
    (hI : ∀ x, ‖c.ps x‖ = ‖x‖)
    (hQ : ∀ x : ℚ_[q], c.ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x)
    (huv : ∀ i n, c.u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • c.v i n)
    (hV : ∀ i n, RingAutOnVector c.ps (c.v i n) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.v i n)
    (hU : ∀ i, RingAutOnVector c.ps (c.u i 0) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.u i 0)
    (hK : ∀ om, InClosedPolydisc c.e0 c.ε om → InClosedPolydisc c.e0 c.ε (c.A.map PadicIntToPadicComplex₇ *ᵥ om))
    (i : Fin d) (e : Fin h → ℤ_[q]) (he : InClosedPolydisc c.e0 c.ε (PadicIntVectorToPadicComplex e)) :
    ∀ s : ℕ, InClosedPolydisc c.e0 c.ε (PadicIntVectorToPadicComplex (c.A ^ s *ᵥ e)) ∧
      (c.ps ^ s) (FormSeriesDotProduct c.u c.z i (PadicIntVectorToPadicComplex e)) = FormSeriesDotProduct c.u c.z i (PadicIntVectorToPadicComplex (c.A ^ s *ᵥ e)) := by
  intro s
  induction s with
  | zero => simpa using he
  | succ s ih =>
    have hAs : c.A ^ (s + 1) *ᵥ e = c.A *ᵥ (c.A ^ s *ᵥ e) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hAs]
    refine ⟨?_, ?_⟩
    · rw [padicIntVectorToPadicComplex_mulVec]
      exact hK _ ih.1
    · rw [pow_succ', RingAut.mul_apply, ih.2]
      exact hPs q h d c hZ hI hQ huv hV hU hK i (c.A ^ s *ᵥ e) ih.1

theorem primitive_eq_sum_kronecker_charpoly_coeff (hPs : IsometryEquivarianceOfCoeffAction) (c : S5Chart q h d) (hZ : ChartZerosSimpleTateSeries c)
    (hI : ∀ x, ‖c.ps x‖ = ‖x‖)
    (hQ : ∀ x : ℚ_[q], c.ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x)
    (huv : ∀ i n, c.u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • c.v i n)
    (hV : ∀ i n, RingAutOnVector c.ps (c.v i n) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.v i n)
    (hU : ∀ i, RingAutOnVector c.ps (c.u i 0) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.u i 0)
    (hK : ∀ om, InClosedPolydisc c.e0 c.ε om → InClosedPolydisc c.e0 c.ε (c.A.map PadicIntToPadicComplex₇ *ᵥ om))
    (i : Fin d) (e : Fin h → ℤ_[q]) (he : InClosedPolydisc c.e0 c.ε (PadicIntVectorToPadicComplex e)) :
    L6_la' c.u c.z c.A i e =
      ∑ s ∈ Finset.range ((Matrix.kroneckerMap (· * ·) c.A c.A).charpoly.natDegree + 1),
        PadicIntToPadicComplex₇ ((Matrix.kroneckerMap (· * ·) c.A c.A).charpoly.coeff s) *
          (c.ps ^ s) (FormSeriesDotProduct c.u c.z i (PadicIntVectorToPadicComplex e)) := by
  unfold L6_la'
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(isometry_pow_primitive_eq_of_matrix_pow hPs c hZ hI hQ huv hV hU hK i e he s).2]
  rfl

end Y
end PadicSections
