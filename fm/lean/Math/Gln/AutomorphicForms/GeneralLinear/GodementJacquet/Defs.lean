import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.LocalDataGlobalProperties

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {n : ℕ}
def realQuasiCharacter₂ (c : ℕ × ℂ) (t : ℝˣ) : ℂ := ((SignType.sign t.val : ℝ) : ℂ) ^ c.1 * exp (c.2 * Real.log |t.val|)
def expandedCharacterPair (L : List (ℕ × ℂ)) (i : ℕ) : ℕ × ℂ :=
  (L.flatMap fun x : ℕ × ℂ => if x.1 ≤ 1 then [x] else [(x.1, x.2 - ((x.1 : ℂ) - 1) / 2), (0, x.2 + ((x.1 : ℂ) - 1) / 2)]).getD i 0
def SmoothRealPrincipalSeries (n : ℕ) (c : ℕ → ℕ × ℂ) : Set (GL (Fin n) ℝ → ℂ) := {f | Ind (fun i => realQuasiCharacter₂ (c i)) f ∧ SmoothAt (MonoidHom.id _) f}
variable {k : Type} [Field k] [NumberField k] (v : Pl k)
def SmoothPrincipalSeriesVectors (n : ℕ) (L : List (ℕ × ℂ)) : Set (GL (Fin n) (v.adicCompletion k) → ℂ) := {f | Ind (chF v L) f ∧ IsOpen {x | ∀ g, f (g * x) = f g}}
def Sph (a : Multiset ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := (∃ D, IsDif D ∧ ‖pv v D.val‖ = 1) ∧
  (∀ y g, Uni y → W (y * g) = psi (ev v (sup 0 y)) * W g) ∧ (∀ x ∈ KO v n, ∀ g, W (g * x) = W g) ∧ ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g,
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), W (g * h.out) = √(q v) ^ (i * (n - i)) * a.esymm i * W g
variable {v}
instance instMeasurableSpaceAdicCompletionRingOfIntegers : MeasurableSpace (v.adicCompletion k) := borel _
instance instBorelSpaceAdicCompletionRingOfIntegers : BorelSpace (v.adicCompletion k) := ⟨rfl⟩
end

section
variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) {n : ℕ} {H : Type} [Group H]
abbrev Mx (n : ℕ) (K : Type) : Type := Fin n → Fin n → K
def muM (n l : ℕ) : Measure (Fin n → Fin l → K) := Measure.pi fun _ => Measure.pi fun _ => μ
def LocalGodementJacquetZeta (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (s : ℂ) (g : H) : ℂ := ∫ x, (if h : IsUnit (of x) then Φ (g * j h.unit) else 0) *
  Ψ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ n n
def Ent (j : GL (Fin n) K →* H) (Ψ : Mx n K → ℂ) (Φ : H → ℂ) (l : ℂ → ℂ) : Prop := ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → H → ℂ) (σ : ℝ),
  (∀ r, Differentiable ℂ (E r)) ∧ ∀ s : ℂ, σ < s.re → ∀ g, l s * LocalGodementJacquetZeta μ j Ψ Φ s g = ∑ r, E r s * f r g
def PolynomialGaussianFunctions (n : ℕ) : Set (Mx n ℝ → ℂ) := {Ψ | ∃ P : MvPolynomial (Fin n × Fin n) ℂ, ∀ x,
  Ψ x = MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P * Real.exp (-Real.pi * ∑ a, ∑ b, x a b ^ 2)}
def TsF (K : Type) [NormedField K] (n : ℕ) : Set (Mx n K → ℂ) := {Ψ | IsLocallyConstant Ψ ∧ HasCompactSupport Ψ}
end

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (Λ : Loc k) (M : Form k → (k →+* ℂ) → Multiset ℂ)

end GeneralLinearForms.GodementJacquet
