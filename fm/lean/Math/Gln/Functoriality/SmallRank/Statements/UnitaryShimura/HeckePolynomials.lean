import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
def IsIntegralLocalMatrix₂ {E : Type} [Field E] [NumberField E] {w : Pl E} {m n : Type} (g : Matrix m n (Ew E w)) : Prop :=
  ∀ i j, Valued.v (g i j) ≤ 1
def IntegralGLSet {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ) : Set (GL (Fin N) (Ew E w)) :=
  {g | IsIntegralLocalMatrix₂ g.val ∧ IsIntegralLocalMatrix₂ (g⁻¹).val}
def HeckeDoubleCoset₂ {E : Type} [Field E] [NumberField E] (w : Pl E) (N j : ℕ) : Set (GL (Fin N) (Ew E w)) :=
  {g | ∃ a ∈ IntegralGLSet w N, ∃ b ∈ IntegralGLSet w N, ∃ ϖ : Ew E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    g.val = a.val * Matrix.diagonal (fun i : Fin N => if i.val < j then ϖ else 1) * b.val}
def qw {E : Type} [Field E] [NumberField E] (w : Pl E) : ℕ := Nat.card (𝓞 E ⧸ w.asIdeal)
def hpoly {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial (N - j) ((-1) ^ j * (q : R) ^ (j * (j - 1) / 2) * t j)
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] {N : ℕ}
  (C : AdConj E) {ι : Type} [Fintype ι] [DecidableEq ι]
def Kw {w : Pl E} (ψ : Spl B N w) : Set (FiniteAdelicUnitaryGroup₄ B C) := {g | g ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ g ∈ IntegralGLSet w N}
def IsHeckeEigenvectorAt (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) {w : Pl E} (ψ : Spl B N w) (j : ℕ) (f : FiniteAdelicUnitaryGroup₄ B C → ι → ℂ) (t : ℂ) :
    Prop := ∃ J : Finset (FiniteAdelicUnitaryGroup₄ B C), (∀ a ∈ J, a ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ a ∈ HeckeDoubleCoset₂ w N j) ∧
  (∀ g ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ g ∈ HeckeDoubleCoset₂ w N j → ∃! a, a ∈ J ∧ a⁻¹ * g ∈ Kw C ψ) ∧ ∑ a ∈ J, act τ a f = t • f
def HasHeckePolynomialAt (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) {w : Pl E} (ψ : Spl B N w)
    (H : ℂ[X]) : Prop := ∃ f ∈ π, f ≠ 0 ∧ (∀ u ∈ Kw C ψ, act τ u f = f) ∧
  ∃ t : ℕ → ℂ, (∀ j ≤ N, IsHeckeEigenvectorAt C τ ψ j f (t j)) ∧ H = hpoly N (qw w) t
def Gen (N : ℕ) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) : Prop :=
  ∀ (w : Pl E) (ψ : Spl B N w) H, conjPlace E w ≠ w → HasHeckePolynomialAt C τ π ψ H →
    ∀ a b : ℂ, H.IsRoot a → H.IsRoot b → a ≠ qw w * b
def MultOne (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) : Prop :=
  ∀ φ : π →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ), (∀ f, φ f ∈ SmoothAlgebraicForms (RationalPoints B C) τ) →
    (∀ g (f f' : π), (f' : FiniteAdelicUnitaryGroup₄ B C → ι → ℂ) = act τ g f → φ f' = act τ g (φ f)) → ∀ f, φ f ∈ π
variable (E) in
def RationalFiniteAdeles : Subring (Ad E) := ((algebraMap E (Ad E)).comp (algebraMap ℚ E)).range.topologicalClosure
def Sim (β : B) (x : UnitaryTraceComparison.FiniteAdelicUnits E B) (ν : (RationalFiniteAdeles E)ˣ) : Prop :=
  dag B (adc C) x.val * (1 ⊗ₜ[E] β) * x.val = ((ν : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)
theorem cen (a : Ad E) (y : Ad E ⊗[E] B) : (a ⊗ₜ[E] (1 : B)) * y = y * (a ⊗ₜ[E] (1 : B)) := by
  induction y with
  | zero => simp
  | add x y h h' => simp [add_mul, mul_add, h, h']
  | tmul a b => simp [mul_comm]
variable (B) in
def GUs : Subgroup (UnitaryTraceComparison.FiniteAdelicUnits E B) where
  carrier := {g | ∃ ν, Sim C 1 g ν}
  one_mem' := ⟨1, by simp [Sim, dagger_one, ← Algebra.TensorProduct.one_def]⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    simp only [Sim, ← Algebra.TensorProduct.one_def, mul_one, Units.val_mul, adjointInvolution_mul] at *
    rw [mul_assoc, ← mul_assoc (dag B _ g.val), ha, cen, ← mul_assoc, hb]
    simp [mul_comm]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    simp only [Sim, ← Algebra.TensorProduct.one_def, mul_one] at *
    have h1 : dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val * dag B (adc C) g.val = 1 := by
      rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
    have h2 : ((((a : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) : Ad E ⊗[E] B) * ((((a⁻¹ : (RationalFiniteAdeles E)ˣ) : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] 1) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.mul_inv]
      simp [Algebra.TensorProduct.one_def]
    have h3 : dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val * (((a : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) = g.val := by
      rw [← ha, ← mul_assoc, h1, one_mul]
    calc _ = dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val * ((((a : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) *
          ((((a⁻¹ : (RationalFiniteAdeles E)ˣ) : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] 1)) * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h3, ← cen, mul_assoc, Units.mul_inv, mul_one]
variable (B) in
abbrev UnitarySimilitudeGroupType : Type := GUs B C
end
structure Base (k E₀ : Fld) : Prop where
  iq : ImaginaryQuadratic E₀
  le : E₀ ≤ k
  rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m
  two : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ∈ E₀ ∧ δ ^ 2 = -(d : Qb)
def Unr (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ u : Pl E, conjPlace E u = u → ∃ b : 𝓞 E, u.valuation E (star (b : E) - b) = 1
def SplitE (E₀ : Fld) {k : Fld} [NumberField k] [IsCMField k] (w : Pl k) : Prop :=
  ∃ x ∈ w.asIdeal, ((x : k) : Qb) ∈ E₀ ∧ x ∉ (conjPlace k w).asIdeal
def Far {E : Type} [Field E] [NumberField E] (S : Finset (Pl E)) (w : Pl E) : Prop :=
  ∃ s ∈ S, ∀ p : ℕ, p.Prime → (p : 𝓞 E) ∈ w.asIdeal → (p : 𝓞 E) ∉ s.asIdeal
abbrev tr1 (Γ : Type) [Group Γ] : Γ →* Matrix (Fin 1) (Fin 1) ℂ := 1
def IsConjugateSelfDual {N l : ℕ} [Fact l.Prime] (k : Fld) (r : Rep N (Ol l)) : Prop := ∀ c, AutomorphicRepresentationsGL.IsCx c →
  ∃ X : GL (Fin N) (Ql l), ∀ g ∈ Gal k,
    eps l g ^ (N - 1) • ((gen r (c * g * c⁻¹)).val * X.val * (gen r g).valᵀ) = X.val
def HasFrobeniusCharpoly {N l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol l)) (H : ℂ[X]) :
    Prop := Unram k P r ∧ ∀ φ, IsFrob k P φ → (gen r φ⁻¹).val.charpoly.map ι.toRingHom = H
def GaloisRepWeightZeroUnitary : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
  Base k E₀ → Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (tr1 _) π → MultOne C (tr1 _) π →
  Gen C N (tr1 _) π →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ IsConjugateSelfDual k r ∧
    ∀ (w : Pl k) (v : Over k w) (ψ : Spl B N w) (H : ℂ[X]), SplitE E₀ w → Far S w →
      HasHeckePolynomialAt C (tr1 _) π ψ H →
      ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r)
end UnitarySimilitudeShimura
