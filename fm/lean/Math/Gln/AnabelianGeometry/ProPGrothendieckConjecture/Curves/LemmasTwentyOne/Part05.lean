import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
section
variable (p : ℕ) {K : Type}
section
variable [Field K]
def ph (x y ξ η : K) : K := (y + η) / (x - ξ)
def LiesOnCubicCurve (f : Cubic K) (x y : K) : Prop := f.a = 1 ∧ f.discr ≠ 0 ∧ y ^ 2 = f.toPoly.eval x
def tr (k : ℕ) (a : ℤ → K) : K := ∑ i ∈ range (p ^ k), a i
def TorsionTranslatesData (f : Cubic K) (ξ η ζ : ℕ → K) (c : ℕ) (x y z : ℤ → K) : Prop := (c : K) ≠ 0 ∧ f.b = -ξ 1 ∧ ξ (p ^ 2 - 1) = ξ 1 ∧ η (p ^ 2 - 1) = -η 1 ∧ tr p 2 z = c ∧ ∀ i, x (i + p ^ 2) = x i ∧ y (i + p ^ 2) = y i ∧ z (i + p ^ 2) = z i ∧
  LiesOnCubicCurve f (x i) (y i) ∧ ∀ (j : ℕ) φ, 0 < j → j < p ^ 2 → φ = ph (x i) (y i) (ξ j) (η j) → LiesOnCubicCurve f (ξ j) (η j) ∧ x i ≠ ξ j ∧ ∑ l ∈ range j, z (i + l) = φ + ζ j ∧ x (i + j) = φ ^ 2 - x i - ξ j - f.b ∧ y (i + j) = -y i - φ * (x (i + j) - x i)
def IsPolynomialOfDegreeLE₂ {I J : Type} (A : Set K) (g : I → J → K) (d : ℝ) (a : J → K) : Prop := ∃ G : MvPolynomial I K, (∀ m, G.coeff m ∈ A) ∧ G.totalDegree ≤ d ∧ ∀ j, a j = MvPolynomial.eval (g · j) G
def sh (z : ℤ → K) (l i : ℤ) : K := z (i + l)
def SumsOfProducts₂ {R : Type} [CommRing R] (G : Set R) (q : ℕ) : AddSubgroup R := .closure {a | ∃ g : Fin q → R, (∀ i, g i ∈ G) ∧ a = ∏ i, g i}
def GeneratorPowers {R : Type} [CommRing R] (n : ℕ) (M Γ Γ' : Set R) : Set R := {a | ∃ μ ∈ insert 1 M, a = μ ^ n ∨ (∃ γ ∈ Γ, a = γ ^ (n - 1) * μ) ∨ ∃ γ ∈ Γ', a = γ ^ (n / p)}
end
variable [NontriviallyNormedField K]
def SubfieldClosureCondition (E : Subfield K) : Prop := IsClosed (E : Set K) ∧ ∀ a, a ^ p ∈ E → a ∈ E
def AuxiliarySubfieldHull (A : Set K) : Subfield K := sInf {E | A ⊆ E ∧ SubfieldClosureCondition p E}
def IsThinOver (E : Subfield K) (x : K) : Prop := ∀ δ > (0 : ℝ), ∃ P : K[X], P.Monic ∧ P.natDegree ≠ 0 ∧ (∀ m, P.coeff m ∈ E) ∧ ‖P.eval x‖ ≤ δ ^ P.natDegree
def NormedConstantSet (π : K) : Set K := closure {a | IsAlgebraic (Subfield.closure {π}) a}
def AuxiliaryFieldSubset (π : K) : Set K := {a | IsAlgebraic (Subfield.closure {π}).topologicalClosure a}
def WeightZeroConstants {I J : Type} (π : K) (g : I → J → K) : Set K := {μ | ∀ ε > (0 : ℝ), ∃ (n : ℕ) (a : J → K), IsPolynomialOfDegreeLE₂ {c | ∃ s, c ^ p ^ s ∈ Subring.closure {π}} g (ε * p ^ n) a ∧ ∀ j, ‖μ ^ p ^ n - a j‖ ≤ ε ^ p ^ n}
def WeightZeroSubfieldCondition {I J : Type} (π : K) (g : I → J → K) (E : Subfield K) : Prop := SubfieldClosureCondition p E ∧ π ∈ E ∧ ∀ μ ∈ E, ‖μ‖ < 1 → μ ∈ WeightZeroConstants p π g
end
def ForAllNormedFields (T : ∀ (_ : ℕ) (K : Type) [NontriviallyNormedField K], K → Prop) : Prop := ∀ (p : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p] (π : K),
  p.Prime → p ≠ 2 → π ≠ 0 → ‖π‖ < 1 → T p K π
def ForAllNormedFieldFamilies (T : ∀ (_ : ℕ) (K : Type) [NontriviallyNormedField K] (_ : K) (I J : Type), (I → J → K) → Prop) : Prop := ForAllNormedFields fun p K _ π => ∀ I J (g : I → J → K), (∃ C, ∀ i j, ‖g i j‖ ≤ C) → T p K π I J g
def R0 : Prop := ∀ (p : ℕ) (K : Type) [Field K] [CharP K p] f (ξ η ζ : ℕ → K) c x y z, p.Prime → p ≠ 2 → TorsionTranslatesData p f ξ η ζ c x y z → (∀ a ∈ ({ξ 1, η 1, ζ 1, f.c, f.d} : Set K), IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (sh z) 40 fun _ => a) ∧
  ∀ A, A = {a | IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (fun l (_ : Unit) => ![ξ 1, η 1, ζ 1] l) 3 fun _ => a} → IsPolynomialOfDegreeLE₂ A (sh z) 2 x ∧ IsPolynomialOfDegreeLE₂ A (sh z) 3 y
def T0 : Prop := ForAllNormedFields fun p K _ π => ∀ E x, SubfieldClosureCondition p E → π ∈ E → IsThinOver E x → (∀ δ > (0 : ℝ), ∃ P : K[X], P.Monic ∧ P.natDegree ≠ 0 ∧ (∀ m, P.coeff m ∈ E) ∧ ‖P.eval x‖ ≤ δ ^ P.natDegree ∧ ∀ r, P.IsRoot r → ‖r‖ = ‖x‖) ∧
  (∀ y, y ^ p = x → IsThinOver E y) ∧ ∀ P : K[X], (∀ m, P.coeff m ∈ E) → IsThinOver E (P.eval x)
def T1 : Prop := ForAllNormedFieldFamilies fun p K _ π _ _ g => (∃ A : Subring K, (A : Set K) = WeightZeroConstants p π g) ∧ IsClosed (WeightZeroConstants p π g) ∧ (∀ a, a ^ p ∈ WeightZeroConstants p π g → a ∈ WeightZeroConstants p π g) ∧ WeightZeroSubfieldCondition p π g (AuxiliarySubfieldHull p {π})
def T2 : Prop := ForAllNormedFields fun p K _ π => (∃ E : Subfield K, (E : Set K) = NormedConstantSet π ∧ SubfieldClosureCondition p E ∧ ∀ x, IsThinOver E x → x ∈ E) ∧ (∀ κ ∈ NormedConstantSet π, κ ≠ 0 → ∃ m ≠ 0, ∃ a : ℤ, ‖κ ^ (m : ℕ) / π ^ a - 1‖ < 1) ∧
  ∀ l x, IsAlgebraic (AuxiliarySubfieldHull p {π}) l → IsThinOver (AuxiliarySubfieldHull p {l}) x → IsThinOver (AuxiliarySubfieldHull p {π}) x
def NormedConstantLemma : Prop := ForAllNormedFieldFamilies fun p K _ π _ J g => ∀ E x (n d : ℕ) (S : Fin n → J → K) (r : Fin n → J → K), WeightZeroSubfieldCondition p π g E → IsThinOver E x → (∀ u, IsPolynomialOfDegreeLE₂ E g d (S u) ∧ IsPolynomialOfDegreeLE₂ E g d (x • S u) ∧ IsPolynomialOfDegreeLE₂ (Subfield.closure (insert x E)) g d (r u)) → ∑ u, r u * S u = 1 →
  ∀ μ ∈ E, ‖μ * x‖ < 1 → μ * x ∈ WeightZeroConstants p π g
def ThinnessLemma : Prop := ForAllNormedFieldFamilies fun p _ _ π _ _ g => ∀ E x, WeightZeroSubfieldCondition p π g E → IsThinOver E x → (∀ μ ∈ E, ‖μ * x‖ < 1 → μ * x ∈ WeightZeroConstants p π g) → WeightZeroSubfieldCondition p π g (AuxiliarySubfieldHull p (insert x E))
def FourTranslatesNotCollinear : Prop := ∀ (p : ℕ) (K : Type) [Field K] [CharP K p] f (ξ η ζ : ℕ → K) c x y z (E : Subfield K) u w b (g : Fin 3 × ℤ → ℤ → K), p.Prime → p ≠ 2 → TorsionTranslatesData p f ξ η ζ c x y z → f.b ∈ E → f.c ∈ E → f.d ∈ E → (∀ j, IsAlgebraic E (ξ j)) → LiesOnCubicCurve f u w →
  (∀ i, x i ≠ u) → (∀ t, g t = sh (![x, y, fun i => ph (x i) (y i) u w + b] t.1) t.2) → ∀ E' : Subfield K, E ≤ E' → u ∈ E' → IsAlgebraic E' b → ∃ (n d : ℕ) (S r : Fin n → ℤ → K), (∀ t, IsPolynomialOfDegreeLE₂ E g d (S t) ∧ IsPolynomialOfDegreeLE₂ E g d (u • S t) ∧ IsPolynomialOfDegreeLE₂ E' g d (r t)) ∧
    ∑ t, r t * S t = 1 ∧ (IsPolynomialOfDegreeLE₂ E' g d fun _ => w) ∧ IsPolynomialOfDegreeLE₂ E' g d fun _ => b
def NormedFieldAuxiliaryLemma : Prop := ∀ (K : Type) [Field K] (E C : Subfield K) f x y n (a u : Fin n → K), E ≤ C → LiesOnCubicCurve f x y → f.b ∈ E → f.c ∈ E → f.d ∈ E → Transcendental C x → LinearIndependent C u → (∀ i, a i ∈ C ∧ u i ∈ Subfield.closure (E ∪ {x, y})) →
  ∑ i, a i * u i ∈ Subfield.closure (E ∪ {x, y}) → ∀ i, a i ∈ E
def MultipleNearOrigin : Prop := ForAllNormedFields fun _ K _ π => ∀ (E : Subfield K) (f : Cubic K) u w (R : ℝ), ↑E ⊆ NormedConstantSet π → {f.b, f.c, f.d} ⊆ AuxiliaryFieldSubset π → LiesOnCubicCurve f u w → {f.b, f.c, f.d, u, w} ⊆ (E : Set K) → ∃ M ≠ 0, ∀ k ≠ 0, ∃ (A B : K[X]) (t : K), (∀ m, A.coeff m ∈ E ∧ B.coeff m ∈ E) ∧ t ∈ E ∧ ‖t‖ * R < 1 ∧
  A ^ 2 - B ^ 2 * f.toPoly ∈ Set.range (fun κ : Kˣ => κ.1 • ((X - C u) ^ (M * k) * (1 - t • X))) ∧
    ∃ H : (MvPolynomial (Fin 2) E)[X], H.natDegree ≤ M * k ∧ ∀ x y, LiesOnCubicCurve f x y → x ≠ u → A.eval x + B.eval x * y = (x - u) ^ (M * k) * H.eval₂ (MvPolynomial.eval₂Hom E.subtype ![x, y]) (ph x y u w)
def ShapeLemma : Prop := ForAllNormedFields fun p K _ π => ∀ (E : Subfield K) (f : Cubic K) r (u w b : Fin r → K), SubfieldClosureCondition p E → π ∈ E → ↑E ⊆ NormedConstantSet π → {f.b, f.c, f.d} ⊆ ↑E ∩ AuxiliaryFieldSubset π → (∀ l, LiesOnCubicCurve f (u l) (w l) ∧ {u l, w l, b l} ⊆ (E : Set K) ∧ ∀ l', u l = u l' → w l = w l' → l = l') →
  ∃ R₀ : ℝ, ∀ R : ℝ, ∃ (C₀ : ℝ) (m : ℕ), ¬ p ∣ m ∧ ∀ e ≠ 0, p ^ e ≡ 1 [MOD m] → ∃ (k D : ℕ) (a : Fin r → ℤ) (A : Fin r → K[X]) (B B' : K[X]), D = (p ^ e - 1) * p ^ k ∧ 2 * B.natDegree ≤ D ∧ 2 * B'.natDegree + 3 ≤ D ∧
    (∀ l, (A l).natDegree ≤ D ∧ (A l).coeff D = π ^ a l) ∧ (∀ P ∈ Set.range A ∪ {B, B'}, ∀ j, P.coeff j ∈ E ∧ ‖P.coeff j‖ ≤ C₀ ^ D) ∧
    ∀ x y, LiesOnCubicCurve f x y → R₀ < ‖x‖ → ‖x‖ < R → ‖(∑ l, (A l).eval (ph x y (u l) (w l) + b l) + B.eval x + B'.eval x * y) * (y / x) ^ (D * r) - 1‖ < 1
def TranslateNearOrigin : Prop := ForAllNormedFields fun p K _ _ => ∀ f (ξ η ζ : ℕ → K) c u w b (C₁ : ℝ), (∀ j, 0 < j → j < p ^ 2 → u ≠ ξ j) → ∀ᶠ R : ℝ in atTop, ∀ x y z, TorsionTranslatesData p f ξ η ζ c x y z → R < ‖tr p 2 x‖ →
  (∀ i, x i ≠ u ∧ ‖z i‖ ^ 2 ≤ ‖tr p 2 x‖ ∧ ‖ph (x i) (y i) u w + b‖ ^ 2 ≤ ‖tr p 2 x‖) ∧ ∀ u w b (a : ℤ) (n : ℕ), LiesOnCubicCurve f u w → ‖tr p 2 x‖ < ‖u‖ → ‖b - w / u‖ ≤ C₁ * ‖u / w‖ → n ≠ 0 →
    ‖tr p 2 (fun i => (ph (x i) (y i) u w + b) ^ n * (z i + a)) * (-w / u) ^ n * (tr p 2 x / tr p 2 y) ^ (2 * n + 1) - 1‖ < 1
structure CubicLevelConstants (K : Type) (r : ℕ) where
  (f f₀ : Cubic K)
  (ξ η ζ U W B : ℕ → K)
  c : ℕ
  (u w b u₀ w₀ b₀ : Fin r → K)
section
variable {K : Type} {r : ℕ} (d : CubicLevelConstants K r) (p : ℕ)
def CubicLevelConstants.ga [Field K] (x y : ℤ → K) (l : Fin r) (i : ℤ) : K := ph (x i) (y i) (d.u l) (d.w l) + d.b l
def CubicLevelConstants.IsPointFamily [Field K] (x y z : ℤ → K) : Prop := TorsionTranslatesData p d.f d.ξ d.η d.ζ d.c x y z ∧ LiesOnCubicCurve d.f₀ (tr p 2 x) (tr p 2 y) ∧ ∀ l, tr p 2 (d.ga x y l) = ph (tr p 2 x) (tr p 2 y) (d.u₀ l) (d.w₀ l) + d.b₀ l
variable [NontriviallyNormedField K] (π : K)
def CubicLevelConstants.E : Subfield K := AuxiliarySubfieldHull p ({π, d.η 1, d.ζ 1, d.f.b, d.f.c, d.f.d} ∪ Set.range d.u ∪ Set.range d.w ∪ Set.range d.b)
def CubicLevelConstants.CubicConstantsCondition : Prop := {d.ζ 1, d.f.c, d.f.d} ∪ Set.range d.ξ ⊆ AuxiliaryFieldSubset π ∧ {d.f₀.b, d.f₀.c, d.f₀.d} ⊆ ↑(d.E p π) ∩ AuxiliaryFieldSubset π ∧ ∀ l, LiesOnCubicCurve d.f (d.u l) (d.w l) ∧ IsThinOver (AuxiliarySubfieldHull p {π}) (d.u l) ∧
  IsAlgebraic (Subfield.closure {d.f.b, d.f.c, d.f.d, d.u l}) (d.b l) ∧ (∀ j, 0 < j → j < p ^ 2 → d.u l ≠ d.ξ j) ∧ LiesOnCubicCurve d.f₀ (d.u₀ l) (d.w₀ l) ∧ {d.u₀ l, d.w₀ l, d.b₀ l} ⊆ (d.E p π : Set K) ∧ ∀ l', d.u₀ l = d.u₀ l' → d.w₀ l = d.w₀ l' → l = l'
end
def SmallConstantsWeightZero : Prop := ForAllNormedFields fun p K _ π => ∀ r (d : CubicLevelConstants K r) x y z, d.CubicConstantsCondition p π → d.IsPointFamily p x y z → (∀ l i, x i ≠ d.u l) → ↑(d.E p π) ⊆ NormedConstantSet π ∧ WeightZeroSubfieldCondition p π (fun t : Option (Fin r) × ℤ => sh (t.1.elim z (d.ga x y)) t.2) (d.E p π)
def ArithmeticLemma : Prop := ∀ (p N : ℕ) (α δ s t : ℚ), p.Prime → s < t → N ≠ 0 → (∀ l : ℕ, l.Prime → l ≠ p → l ∣ N → ¬ l ∣ α.num.natAbs * α.den * δ.den) → α ≠ 0 → ∃ (a : ℤ) (k : ℕ) (ρ : ℚ), s < ρ ∧ ρ < t ∧
  N * ρ = δ - a * α / p ^ k ∧ ρ ≠ 0 ∧ ∀ l : ℕ, l.Prime → l ≠ p → l ∣ N → padicValRat l (N * ρ) = 0
section
variable (p : ℕ) {K : Type} [NontriviallyNormedField K] (z : ℕ → ℤ → K)
def HigherLevelCondition (la : K) : Prop := ∃ D : ℕ, ∀ s, (∃ a : ℤ, ∀ i, z s (i + p ^ (s + 2)) = z s i ∧ ∑ j ∈ range (p ^ s), z s (i + p ^ 2 * j) = z 0 i + a) ∧ IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (sh (z s)) D fun _ => la ^ p ^ s
def IsNearTraceOfForm (n : ℕ) (Γ Γ' : Set (ℤ → K)) (q : ℕ) (a : K) (θ : ℝ) : Prop := ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∃ Ψ ∈ SumsOfProducts₂ (GeneratorPowers p n (Set.range (sh (z s))) Γ Γ') (q * p ^ J), ‖tr p (s + 2) Ψ - a ^ p ^ J‖ ≤ θ ^ p ^ J
end
def WeightLemma : Prop := ForAllNormedFields fun p K _ π => ∀ (I : Type) [Finite I] (la : K) (z : ℕ → ℤ → K) (γ : I → ℤ → K) Γ Γ' (E : Subfield K) (c e k : ℕ), (la = π ∨ la = π⁻¹) → WeightZeroSubfieldCondition p π (fun t : Option I × ℤ => sh (t.1.elim (z 0) γ) t.2) E → (∀ l i, γ l (i + p ^ 2) = γ l i ∧ sh (γ l) i ∈ Γ') →
  (c : K) ≠ 0 → tr p 2 (z 0) = c → HigherLevelCondition p z la → e ≠ 0 → (∀ o μ (s m : ℕ), (fun _ => o) ∈ Γ → μ ^ p ^ s = la ^ m → IsNearTraceOfForm p z (p ^ e) Γ Γ' (p ^ k) (μ * o ^ ((p ^ e - 1) * p ^ k)) 0) ∧
  ∀ a (n q : ℕ) (μ : Fin n → K) (β : Fin n → ℤ → K) (θ θ' : ℝ), q < p ^ k → (fun _ => a) = ∑ t, μ t • β t → 0 < θ → (∀ t, μ t ∈ E ∧ β t ∈ SumsOfProducts₂ (GeneratorPowers p (p ^ e) (Set.range (sh (z 0))) Γ Γ') q ∧ ∀ i, ‖β t i‖ ≤ θ') →
    (la = π ∧ ∀ t, ‖μ t‖ < 1) ∨ (la = π⁻¹ ∧ θ' < θ) → IsNearTraceOfForm p z (p ^ e) Γ Γ' (p ^ k) a θ
def LeadInCharP : Prop := ForAllNormedFields fun p K _ π => ∀ r (d : CubicLevelConstants K r) la (α : ℚ) (δ : ℕ → ℚ) (C₁ : ℝ), (la = π ∨ la = π⁻¹) → d.CubicConstantsCondition p π → (∃ x y z, d.IsPointFamily p x y z ∧ ∀ l i, x i ≠ d.u l) → ‖π‖ = (p : ℝ) ^ (-α : ℝ) → Tendsto δ atTop atTop →
  (∀ s, LiesOnCubicCurve d.f (d.U s) (d.W s) ∧ ‖d.U s‖ = (p : ℝ) ^ (2 * δ s : ℝ) ∧ ‖d.B s - d.W s / d.U s‖ ≤ C₁ * ‖d.U s / d.W s‖) → ∀ (ρ₀ : ℚ) m, ¬ p ∣ m → ∀ᶠ s in atTop, ∃ᶠ e in atTop, ∀ n N, n = p ^ e → N = n + (n - 1) * (r + 1) → ∃ ρ : ℚ, ρ₀ < ρ ∧ ρ < δ s ∧
    N ≡ 1 [MOD m] ∧ (∀ l : ℕ, l.Prime → l ≠ p → l ∣ N → padicValRat l (N * ρ) = 0) ∧ ∀ x y (z : ℕ → ℤ → K), d.IsPointFamily p x y (z 0) → HigherLevelCondition p z la → ‖tr p 2 x‖ = (p : ℝ) ^ (2 * ρ : ℝ) → ∃ (k J : ℕ), ∃ κ ∈ AuxiliarySubfieldHull p {π, d.U s / d.W s},
      ∃ Ψ ∈ SumsOfProducts₂ (GeneratorPowers p n (Set.range (sh (z k))) (insert (fun i => ph (x i) (y i) (d.U s) (d.W s) + d.B s) (Set.range fun l _ => tr p 2 (d.ga x y l))) (Set.range fun t : Fin r × ℤ => sh (d.ga x y t.1) t.2)) (p ^ J), ∀ S, S = tr p 2 x / tr p 2 y →
        ‖κ * S ^ N‖ = 1 ∧ ‖tr p (k + 2) Ψ * ((-d.W s / d.U s) ^ (n - 1) * S ^ (2 * n - 1)) ^ p ^ J - (1 + κ * S ^ N) ^ p ^ J‖ < 1
def OfV : Prop := (T0 → T2 ∧ (T1 → NormedConstantLemma ∧ ThinnessLemma)) ∧ (T2 → MultipleNearOrigin ∧ (MultipleNearOrigin → ShapeLemma)) ∧ (R0 → T0 → T1 → T2 → NormedConstantLemma → ThinnessLemma → FourTranslatesNotCollinear → SmallConstantsWeightZero) ∧ (T1 → WeightLemma) ∧ (R0 → SmallConstantsWeightZero → ShapeLemma → TranslateNearOrigin → ArithmeticLemma → WeightLemma → LeadInCharP)
end ProPGrothendieck.CurveTowers.U.V
