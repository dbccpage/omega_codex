import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms

structure Datum (κ : ArchimedeanType) where
  β : ℕ → Multiset ℂ
  e : ℕ
  Q : ℝ
  ε : ℂ
  parity : e = 0 ∨ e = 1 ∧ κ.k = 0
  pos : 0 < Q
  norm : ‖ε‖ = 1
  out : ∃ Λ n, (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ GeneralLinearForms.B.LFunctionData.Ok ⟨(β ·), κ.shifts e 1, 0, √Q, Λ, n⟩ 2
variable {κ : ArchimedeanType} (D : Datum κ)
def Datum.b (n : ℕ) : ℂ := n.factorization.prod fun p j => (sym j (D.β p)).sum
def Datum.c (n : ℤ) : ℂ := (if 0 < n then 1 else if κ.k = 0 then (-1) ^ D.e else 0) * D.b n.natAbs / √(n.natAbs : ℝ)
def Datum.f (z : ℍ) : ℂ := (∑' n : ℤ, D.c n * κ.W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) / (√z.im : ℂ) ^ κ.k
def Datum.Twist (D' : Datum κ) (p : ℕ) {M : ℕ} (ψ : DirichletCharacter ℂ M) : Prop :=
  (∀ l : ℕ, l.Prime → l ≠ p → D'.β l = (D.β l).map (ψ l * ·)) ∧ (κ.k = 0 → (-1) ^ D'.e = ψ (-1) * (-1) ^ D.e)
def Datum.Level (N : ℕ) : Prop := D.Q = N ∧ ∀ q : ℕ, q.Prime → ¬q ∣ N → (D.β q).card = 2 ∧ (∀ z ∈ D.β q, ‖z‖ = 1) ∧
  ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∃ D', D.Twist D' q ψ ∧ D'.Q = N * q ^ 2 ∧ D'.β q = 0
def St_series : Prop := Expands κ D.f D.c ∧ Sol κ D.f ∧ (∀ h > 0, ∃ C, ∀ z : ℍ, h ≤ z.im → ‖D.f z‖ * √z.im ^ κ.k ≤ C) ∧ ∀ y > (0 : ℝ), ∀ x,
  AnalyticAt ℝ (fun x : ℝ => D.f (ofComplex (x + y * I))) x ∧ AnalyticAt ℝ (fun x : ℝ => D.f (ofComplex (-1 / (D.Q * (x + y * I))))) x
def St_invert : Prop := ∀ y > 0, axis κ D.e D.c (1 / (D.Q * y)) = D.ε * conj (axis κ D.e D.c y)
def St_cauchy : Prop := ∀ z : ℍ, D.f (ofComplex (-1 / (D.Q * z))) = D.ε / sign κ D.e 1 * (√D.Q * z : ℂ) ^ κ.k * conj (D.f (J • z))
def St_classes : Prop := ∀ N q : ℕ, D.Level N → q.Prime → ¬q ∣ N → ∀ x : ZMod q, x ≠ 0 → ∃ n : ℕ, n = x ∧ D.b n ≠ 0
def BookerConverseModularity : Prop := ∀ N, D.Level N → ∃ χ : DirichletCharacter ℂ N, (∀ γ ∈ Gamma0 N, D.f ∣[κ.k] γ = χ (γ 1 1) • D.f) ∧ ∀ q : ℕ, q.Prime → ¬q ∣ N → χ q = (D.β q).prod
def St_cusps : Prop := ∀ S : Set (Datum κ), D ∈ S → (∀ A ∈ S, ∀ (p j : ℕ) (ψ : DirichletCharacter ℂ (p ^ j)), p.Prime → ∃ A' ∈ S, A.Twist A' p ψ) →
  ∀ N > 0, Fix κ (Gamma1 N) D.f → D.f ∈ V κ
def ForAllData (S : ∀ {κ : ArchimedeanType}, Datum κ → Prop) : Prop := ∀ κ (D : Datum κ), S D
def St_dir (B : Base) : Prop := ∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), 1 < M → ψ.IsPrimitive → ∃ φ ε, Automorphic.IsChar 1 φ ∧ B.Still φ ∧
  B.Data φ (fun l => if l ∣ M then 0 else {ψ l}) {(1 - ψ (-1)) / 2} (M.factorization ·) ε
def St_conv (B : Base) : Prop := ∀ (κ : ArchimedeanType) (ρ : Rep B.Z 2) β e ε, ∀ N > 0, (e = 0 ∨ e = 1 ∧ κ.k = 0) → (∀ t, ρ (B.Z.real t) = 1) → (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) →
  B.Data (fun z => (ρ z).1.trace) β (κ.shifts e 1) (Nat.factorization N ·) ε →
  ∃ χ : DirichletCharacter ℂ N, ∃ f b ξ, Normal κ χ f b e ξ ∧ ε = sign κ e ξ ∧ ∀ p : ℕ, p.Prime → roots χ b p = β p
def St_brauer : Prop := ∀ (G : Type) [Group G] [Fintype G] (r : G →* GL (Fin 2) ℂ), (fun g => (r g).val.trace) ∈ AddSubgroup.closure
  {F | ∃ (H : Subgroup G) (l : H →* ℂ), ∀ g, Nat.card H * F g = ∑ x : G, if h : x⁻¹ * g * x ∈ H then l ⟨_, h⟩ else 0}
def St_int : Prop := ∀ (E : IntermediateField ℚ GaussianFoundations.Motives.Qbar) [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) (P : Ideal (𝓞 E)), P.IsMaximal → ∃ n : ℕ, exponent r P = n
def St_bij : Prop := Converse
def St_table (B : Base) : Prop := Table ∧ ∀ κ N (χ : DirichletCharacter ℂ N) f b e ξ, Normal κ χ f b e ξ →
  ∀ m ≥ 1, ∃ φ β μ a ε, Automorphic.IsChar (m + 1) φ ∧ B.Data φ β μ a ε ∧ ∀ p : ℕ, p.Prime → a p ≤ m * N.factorization p ∧ (¬p ∣ N → β p = sym m (roots χ b p))

end GeneralLinearForms.ClassicalNewforms
