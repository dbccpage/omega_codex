import Mathlib
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
variable (F : Type) [NormedField F]
structure LF (q : ℕ) (ϖ : F) : Prop where
  ch : CharZero F
  ultra : IsUltrametricDist F
  proper : ProperSpace F
  ne : ϖ ≠ 0
  lt : ‖ϖ‖ < 1
  disc : ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖
  card : ∃ s : Finset F, s.card = q ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧ (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ < 1 → x = y) ∧
    ∀ x : F, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ < 1
def IsUnramifiedQuadratic (a b : F) : Prop := ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ∀ x : F, ‖x‖ ≤ 1 → ‖x ^ 2 - b * x - a‖ = 1
def oF : Subring F := Subring.closure {x | ‖x‖ ≤ 1}
variable {F} {A : Type} [CommRing A] [Algebra F A]
def MonogenicOrder (X : A) : Submodule (oF F) A := Submodule.span (oF F) (Set.range (X ^ ·))
def len (q : ℕ) (Λ M : Submodule (oF F) A) : ℕ := Nat.log q (Nat.card (Λ ⧸ M.comap Λ.subtype))
def LinearLatticeCount (q : ℕ) (lam : A →ₗ[F] F) (X b : A) : ℤ :=
  ∑ᶠ Λ ∈ {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (b * y)‖ ≤ 1}, (-1 : ℤ) ^ len q Λ (MonogenicOrder X)
variable {a b : F}
abbrev QuadraticBaseChange₂ (a b : F) (A : Type) [CommRing A] [Algebra F A] := QuadraticAlgebra A (algebraMap F A a) (algebraMap F A b)
def IsIntegralQuadraticElement (z : QuadraticAlgebra F a b) : Prop := ‖z.re‖ ≤ 1 ∧ ‖z.im‖ ≤ 1
def baseChangeFunctional (lam : A →ₗ[F] F) (z : QuadraticBaseChange₂ a b A) : QuadraticAlgebra F a b :=
  ⟨lam z.re, lam z.im⟩
def UnitaryLatticeCount (lam : A →ₗ[F] F) (X c : A) : ℕ :=
  Nat.card {L : Submodule (oF F) (QuadraticBaseChange₂ a b A) //
    (∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) ∧ 1 ∈ L ∧
    ∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegralQuadraticElement (baseChangeFunctional lam ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))}
def IsSelfDualOrder (lam : A →ₗ[F] F) (X : A) : Prop := ∀ y, (∀ x ∈ MonogenicOrder (F := F) X, ‖lam (x * y)‖ ≤ 1) ↔ y ∈ MonogenicOrder (F := F) X
def Dat (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F) : Prop :=
  LF F q ϖ ∧ IsUnramifiedQuadratic F a b ∧ FiniteDimensional F A ∧ Algebra.adjoin F {X} = ⊤ ∧ IsIntegral (oF F) X ∧ IsSelfDualOrder lam X
def ForallJacquetRallisData (P : ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A], A → (A →ₗ[F] F) → Prop) :
    Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  Dat F q ϖ a b A X lam → P F q ϖ a b A X lam
def JRn (n : ℕ) (S : Set ℝ) : Prop := ForallJacquetRallisData fun F _ q _ a b A _ _ X lam => Module.finrank F A = n →
  ∀ c : Aˣ, ‖lam c‖ ∈ S → LinearLatticeCount q lam X c = (UnitaryLatticeCount (a := a) (b := b) lam X c : ℤ)
def JRr (n : ℕ) (S : Set ℝ) : Prop := ForallJacquetRallisData fun F _ q _ a b A _ _ X lam => Module.finrank F A = n → IsReduced A →
  ∀ c : Aˣ, ‖lam c‖ ∈ S → LinearLatticeCount q lam X c = (UnitaryLatticeCount (a := a) (b := b) lam X c : ℤ)
def JacquetRallisLargeNormStep : Prop := ∀ n, JRn n Set.univ → JRn (n + 1) (Set.Ici 1)
def JacquetRallisLocalConstancy : Prop := ∀ n, JRr n Set.univ → JRn n Set.univ
def JacquetRallisWeilStep : Prop := ∀ n, JRr n {1} → JRr n (Set.Iio 1)
def JacquetRallisIdentity : Prop := ∀ n, JRn n Set.univ
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
def Lat (M : Submodule (oF F) V) : Prop := M.FG ∧ Submodule.span F (M : Set V) = ⊤
def IsSchwartzBruhat₄ (Φ : V → ℂ) : Prop := ∃ M M' : Submodule (oF F) V, Lat M ∧ Lat M' ∧ M ≤ M' ∧
  (∀ x, ∀ m ∈ M, Φ (x + m) = Φ x) ∧ ∀ x ∉ M', Φ x = 0
def perp (β : V → V → F) (M : Submodule (oF F) V) : Submodule (oF F) V :=
  Submodule.span (oF F) {y | ∀ x ∈ M, ‖β x y‖ ≤ 1}
def ix (M N : Submodule (oF F) V) : ℕ := Nat.card (M ⧸ N.comap M.subtype)
def vol (β : V → V → F) (M : Submodule (oF F) V) : ℝ := Real.sqrt (ix M (perp β M) / ix (perp β M) M)
def sint (β : V → V → F) (Φ : V → ℂ) : ℂ :=
  let M := Classical.epsilon fun M : Submodule (oF F) V => Lat M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x
  (vol β M : ℂ) * ∑ᶠ x : V ⧸ M, Φ (Quotient.out x)
def four (β : V → V → F) (ψ : AddChar F ℂ) (Φ : V → ℂ) (y : V) : ℂ := sint β fun x => Φ x * ψ (β x y)
def HasUnitConductor₂ (ϖ : F) (ψ : AddChar F ℂ) : Prop := (∀ x : F, ‖x‖ ≤ 1 → ψ x = 1) ∧ ∃ x : F, ‖x‖ ≤ ‖ϖ‖⁻¹ ∧ ψ x ≠ 1
def chi (q : ℕ) (M N : Submodule (oF F) V) : ℤ := (Nat.log q (ix M N) : ℤ) - Nat.log q (ix N M)
section alg
variable {A : Type} [CommRing A] [Algebra F A]
def splitPairing (lam : A →ₗ[F] F) (p p' : A × A) : F := lam (p.1 * p'.2 + p'.1 * p.2)
def OAu (A : Type) [CommRing A] [Algebra F A] : Subgroup Aˣ :=
  Subgroup.closure {t | IsIntegral (oF F) (t : A) ∧ IsIntegral (oF F) ((t⁻¹ : Aˣ) : A)}
def algebraNormValuation (ϖ : F) (t : Aˣ) : ℤ := Classical.epsilon fun m : ℤ => ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ m
def GeneralLinearOrbitalIntegral (ϖ : F) (Φ : A × A → ℂ) (c : A) : ℂ :=
  ∑ᶠ t : Aˣ ⧸ OAu (F := F) A, (-1 : ℂ) ^ algebraNormValuation ϖ (Quotient.out (s := QuotientGroup.leftRel _) t) *
    Φ (((Quotient.out (s := QuotientGroup.leftRel _) t : Aˣ) : A), c * (((Quotient.out (s := QuotientGroup.leftRel _) t)⁻¹ : Aˣ) : A))
variable {a b : F}
def trB (z : QuadraticBaseChange₂ a b A) : A := 2 * z.re + algebraMap F A b * z.im
def bU (lam : A →ₗ[F] F) (h : A) (x y : QuadraticBaseChange₂ a b A) : F := lam (trB ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y))
def TT (a b : F) (A : Type) [CommRing A] [Algebra F A] : Subgroup (QuadraticBaseChange₂ a b A)ˣ := Subgroup.closure {t | star (t : QuadraticBaseChange₂ a b A) * t = 1}
def T0 (a b : F) (A : Type) [CommRing A] [Algebra F A] : Subgroup (QuadraticBaseChange₂ a b A)ˣ :=
  Subgroup.closure {t | star (t : QuadraticBaseChange₂ a b A) * t = 1 ∧ IsIntegral (oF F) (t : QuadraticBaseChange₂ a b A)}
def UnitaryTorusOrbitalIntegral (Φ : QuadraticBaseChange₂ a b A → ℂ) (w : QuadraticBaseChange₂ a b A) : ℂ :=
  ∑ᶠ t : TT a b A ⧸ (T0 a b A).subgroupOf (TT a b A), Φ ((((Quotient.out (s := QuotientGroup.leftRel _) t : TT a b A) : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w)
def QuadraticIntegralClosure (a b : F) (A : Type) [CommRing A] [Algebra F A] : Submodule (oF F) (QuadraticBaseChange₂ a b A) :=
  (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).toSubmodule
def eps (q : ℕ) (lam : A →ₗ[F] F) (h : A) : ℤ := (-1) ^ ((chi q (perp (bU (a := a) (b := b) lam h) (QuadraticIntegralClosure a b A)) (QuadraticIntegralClosure a b A)) / 2).natAbs
def OrbitalIntegralsMatch₂ (ϖ : F) (lam : A →ₗ[F] F) (h : A) (Ψ : A × A → ℂ) (φ : QuadraticBaseChange₂ a b A → ℂ) : Prop :=
  (∀ w : (QuadraticBaseChange₂ a b A)ˣ, GeneralLinearOrbitalIntegral ϖ Ψ (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = UnitaryTorusOrbitalIntegral φ w) ∧
  ∀ c : Aˣ, (¬ ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (c : A) = h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) → GeneralLinearOrbitalIntegral ϖ Ψ c = 0
def IsIntegralUnitInvariant (Ψ : A × A → ℂ) : Prop := ∀ t ∈ OAu (F := F) A, ∀ x y, Ψ ((t : A) * x, ((t⁻¹ : Aˣ) : A) * y) = Ψ (x, y)
def IsCompactTorusInvariant (φ : QuadraticBaseChange₂ a b A → ℂ) : Prop := ∀ t ∈ T0 a b A, ∀ w, φ ((t : QuadraticBaseChange₂ a b A) * w) = φ w
end alg
def WeilRepresentationData (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F)
    (ψ : AddChar F ℂ) : Prop := Dat F q ϖ a b A X lam ∧ IsReduced A ∧ HasUnitConductor₂ ϖ ψ
def ForallJacquetRallisDataWithCharacter (P : ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A], A → (A →ₗ[F] F) →
    AddChar F ℂ → Prop) : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A]
  (X : A) (lam : A →ₗ[F] F) (ψ : AddChar F ℂ), WeilRepresentationData F q ϖ a b A X lam ψ → P F q ϖ a b A X lam ψ
def ReducedTraceAlgebraData (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (lam : A →ₗ[F] F)
    (ψ : AddChar F ℂ) : Prop := LF F q ϖ ∧ IsUnramifiedQuadratic F a b ∧ FiniteDimensional F A ∧ IsReduced A ∧
  (∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) ∧ HasUnitConductor₂ ϖ ψ
def AllG (P : ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A], (A →ₗ[F] F) →
    AddChar F ℂ → Prop) : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A]
  (lam : A →ₗ[F] F) (ψ : AddChar F ℂ), ReducedTraceAlgebraData F q ϖ a b A lam ψ → P F q ϖ a b A lam ψ
def AllF (P : ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A], (A →ₗ[F] F) →
    AddChar F ℂ → Prop) : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A]
  (lam : A →ₗ[F] F) (ψ : AddChar F ℂ), ReducedTraceAlgebraData F q ϖ a b A lam ψ → IsField A → P F q ϖ a b A lam ψ
def W0 : Prop := AllG fun F _ q ϖ a b A _ _ lam ψ =>
  (∀ Φ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Φ → IsSchwartzBruhat₄ (F := F) (four (splitPairing lam) ψ Φ) ∧ ∀ x, four (splitPairing lam) ψ (four (splitPairing lam) ψ Φ) x = Φ (-x)) ∧
  (∀ h : Aˣ, ∀ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsSchwartzBruhat₄ (F := F) (four (bU lam h) ψ φ) ∧ ∀ x, four (bU lam h) ψ (four (bU lam h) ψ φ) x = φ (-x)) ∧
  (∀ M : Submodule (oF F) (A × A), Lat (F := F) M → perp (splitPairing lam) M = M → four (splitPairing lam) ψ (fun x => if x ∈ M then 1 else 0) =
    fun x => if x ∈ M then 1 else 0) ∧
  ∀ (h : Aˣ) (M : Submodule (oF F) (QuadraticBaseChange₂ a b A)), Lat (F := F) M → perp (bU lam h) M = M →
    four (bU lam h) ψ (fun x => if x ∈ M then 1 else 0) = fun x => if x ∈ M then 1 else 0
def W1 : Prop := ForallJacquetRallisDataWithCharacter fun F _ q ϖ a b A _ _ X lam ψ => ∀ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ → IsIntegralUnitInvariant (F := F) Ψ →
  (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = 0) → ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = 0
def W2 : Prop := ForallJacquetRallisDataWithCharacter fun F _ q ϖ a b A _ _ X lam ψ => ∀ h : Aˣ, ∀ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsCompactTorusInvariant (F := F) φ →
  ∃ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧ OrbitalIntegralsMatch₂ ϖ lam h Ψ φ ∧
    OrbitalIntegralsMatch₂ ϖ lam h (four (splitPairing lam) ψ Ψ) (fun x => (eps (a := a) (b := b) q lam h : ℂ) * four (bU lam h) ψ φ x)
def W1f : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ∀ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ → IsIntegralUnitInvariant (F := F) Ψ →
  (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = 0) → ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = 0
def W2f : Prop := AllF fun F _ q ϖ a b A _ _ lam ψ => ∀ h : Aˣ, ∀ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ → IsCompactTorusInvariant (F := F) φ →
  ∃ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ ∧ IsIntegralUnitInvariant (F := F) Ψ ∧ OrbitalIntegralsMatch₂ ϖ lam h Ψ φ ∧
    OrbitalIntegralsMatch₂ ϖ lam h (four (splitPairing lam) ψ Ψ) (fun x => (eps (a := a) (b := b) q lam h : ℂ) * four (bU lam h) ψ φ x)
def FieldsToReducedAlgebras : Prop := W0 → W1f → W2f → W1 ∧ W2
def W4 : Prop := ForallJacquetRallisDataWithCharacter fun F _ q ϖ a b A _ _ X lam ψ => W1 → Nontrivial A → ∀ Ψ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Ψ → IsIntegralUnitInvariant (F := F) Ψ →
  (∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) c = GeneralLinearOrbitalIntegral ϖ Ψ c) → (∀ c : Aˣ, 1 ≤ ‖lam c‖ → GeneralLinearOrbitalIntegral ϖ Ψ c = 0) →
  ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ c = 0
def W5 : Prop := ForallJacquetRallisDataWithCharacter fun F _ q ϖ a b A _ _ X lam ψ => W0 →
  (∃ Φ : A × A → ℂ, IsSchwartzBruhat₄ (F := F) Φ ∧ IsIntegralUnitInvariant (F := F) Φ ∧ four (splitPairing lam) ψ Φ = Φ ∧ ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Φ c = LinearLatticeCount q lam X c) ∧
  (∀ h : Aˣ, ∃ φ : QuadraticBaseChange₂ a b A → ℂ, IsSchwartzBruhat₄ (F := F) φ ∧ IsCompactTorusInvariant (F := F) φ ∧ (fun x => (eps (a := a) (b := b) q lam h : ℂ) * four (bU lam h) ψ φ x) = φ ∧
    ∀ w : (QuadraticBaseChange₂ a b A)ˣ, UnitaryTorusOrbitalIntegral φ w = (UnitaryLatticeCount (a := a) (b := b) lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) : ℂ)) ∧
  ∃ H : Finset Aˣ, ∀ c : Aˣ, ∃! h ∈ H, ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (c : A) = h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)
def ExistsUnitConductorCharacter : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F), LF F q ϖ → ∃ ψ : AddChar F ℂ, HasUnitConductor₂ ϖ ψ
def W6 : Prop := ExistsUnitConductorCharacter → W0 → W1 → W2 → W4 → W5 → JacquetRallisWeilStep
def JacquetRallisAssembly : Prop := JacquetRallisLargeNormStep → JacquetRallisLocalConstancy → JacquetRallisWeilStep → JacquetRallisIdentity
end UnitaryTraceFormula.Fl
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.LatticeVolumeRatio
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}

theorem mem_integerRing_iff_norm_le_one₂ {x : F} : x ∈ oF F ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    unfold oF at h
    induction h using Subring.closure_induction with
    | mem x hx => exact hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    | neg x _ hx => simpa using hx
    | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  · intro h; exact Subring.subset_closure h

theorem norm_coe_integerRing_le_one₂ (c : oF F) : ‖(c : F)‖ ≤ 1 := mem_integerRing_iff_norm_le_one₂.1 c.2

theorem exists_norm_pow_mul_le_one (h : LF F q ϖ) (c : F) : ∃ n : ℕ, ‖ϖ ^ n * c‖ ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · have h0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) h.lt
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow]
    have := mul_lt_mul_of_pos_right hn h0
    rw [inv_mul_cancel₀ h0.ne'] at this
    exact this.le

theorem pow_mono (h : LF F q ϖ) {n N : ℕ} (hn : n ≤ N) {c : F} (hc : ‖ϖ ^ n * c‖ ≤ 1) : ‖ϖ ^ N * c‖ ≤ 1 := by
  refine le_trans ?_ hc
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h.lt.le hn) (norm_nonneg _)

theorem exists_pow {ι : Type} [Fintype ι] (h : LF F q ϖ) (g : ι → F) : ∃ N : ℕ, ∀ i, ‖ϖ ^ N * g i‖ ≤ 1 := by
  choose n hn using fun i => exists_norm_pow_mul_le_one h (g i)
  exact ⟨∑ i, n i, fun i => pow_mono h (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hn i)⟩

theorem val_exists (h : LF F q ϖ) {x : F} (h0 : x ≠ 0) (h1 : ‖x‖ ≤ 1) : ∃ n : ℕ, ‖x / ϖ ^ n‖ = 1 := by
  have hx : 0 < ‖x‖ := norm_pos_iff.2 h0
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  have hex : ∃ n : ℕ, ‖ϖ‖ ^ (n + 1) < ‖x‖ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx h.lt
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one hp.le h.lt.le (Nat.le_succ n)) hn⟩
  let n := Nat.find hex
  have hn : ‖ϖ‖ ^ (n + 1) < ‖x‖ := Nat.find_spec hex
  have hle : ‖x‖ ≤ ‖ϖ‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h00 | hpos
    · rw [h00]; simpa using h1
    · have := Nat.find_min hex (m := n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      exact not_lt.1 this
  refine ⟨n, ?_⟩
  have hpn : 0 < ‖ϖ‖ ^ n := pow_pos hp n
  have e : ‖x / ϖ ^ n‖ = ‖x‖ / ‖ϖ‖ ^ n := by rw [norm_div, norm_pow]
  have hu : ‖x / ϖ ^ n‖ ≤ 1 := by rw [e]; exact (div_le_one hpn).2 hle
  by_contra hne
  have := h.disc _ (lt_of_le_of_ne hu hne)
  rw [e, div_le_iff₀ hpn, ← pow_succ'] at this
  exact absurd hn (not_lt.2 this)

theorem unit_of_norm {x : oF F} (h : ‖(x : F)‖ = 1) : IsUnit x := by
  have h0 : (x : F) ≠ 0 := by intro e; rw [e] at h; simp at h
  refine IsUnit.of_mul_eq_one (⟨(x : F)⁻¹, mem_integerRing_iff_norm_le_one₂.2 (by rw [norm_inv, h]; simp)⟩ : oF F) ?_
  ext; simp [h0]

theorem isDiscreteValuationRing_integers₅ (h : LF F q ϖ) : IsDiscreteValuationRing (oF F) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  let p : oF F := ⟨ϖ, mem_integerRing_iff_norm_le_one₂.2 h.lt.le⟩
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro hu
    obtain ⟨u, hu⟩ := hu
    have h2 := norm_coe_integerRing_le_one₂ ((u⁻¹ : (oF F)ˣ) : oF F)
    have h3 : (p : F) * (((u⁻¹ : (oF F)ˣ) : oF F) : F) = 1 := by
      rw [← hu, ← Subring.coe_mul]; simp
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    have : ‖ϖ‖ * ‖(((u⁻¹ : (oF F)ˣ) : oF F) : F)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hp.le h2) h.lt
    exact absurd h4 this.ne
  · intro a b hab
    have h3 : ϖ = (a : F) * (b : F) := by
      have := congrArg (Subtype.val) hab; simpa using this
    have h4 : ‖ϖ‖ = ‖(a : F)‖ * ‖(b : F)‖ := by rw [h3, norm_mul]
    by_cases ha : ‖(a : F)‖ = 1
    · exact Or.inl (unit_of_norm ha)
    by_cases hb : ‖(b : F)‖ = 1
    · exact Or.inr (unit_of_norm hb)
    exfalso
    have h5 := h.disc _ (lt_of_le_of_ne (norm_coe_integerRing_le_one₂ a) ha)
    have h6 := h.disc _ (lt_of_le_of_ne (norm_coe_integerRing_le_one₂ b) hb)
    have h7 : ‖(a : F)‖ * ‖(b : F)‖ ≤ ‖ϖ‖ * ‖ϖ‖ := mul_le_mul h5 h6 (norm_nonneg _) hp.le
    rw [← h4] at h7
    have : ‖ϖ‖ * ‖ϖ‖ < ‖ϖ‖ := mul_lt_of_lt_one_right hp h.lt
    linarith
  · intro x hx
    have hx0 : (x : F) ≠ 0 := by simpa using hx
    obtain ⟨n, hn⟩ := val_exists h hx0 (norm_coe_integerRing_le_one₂ x)
    let u : oF F := ⟨(x : F) / ϖ ^ n, mem_integerRing_iff_norm_le_one₂.2 hn.le⟩
    refine ⟨n, (unit_of_norm (x := u) hn).unit, ?_⟩
    ext
    simp [p, u, mul_div_cancel₀, h.ne]

variable {V : Type} [AddCommGroup V] [Module F V]

theorem smul_mem_of_norm_le_one (M : Submodule (oF F) V) {c : F} (hc : ‖c‖ ≤ 1) {x : V} (hx : x ∈ M) : c • x ∈ M :=
  M.smul_mem (⟨c, mem_integerRing_iff_norm_le_one₂.2 hc⟩ : oF F) hx

theorem mem_span_basis {ι : Type} [Fintype ι] (E : Module.Basis ι F V) {x : V} :
    x ∈ Submodule.span (oF F) (Set.range E) ↔ ∀ i, ‖E.repr x i‖ ≤ 1 := by
  constructor
  · intro h i
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simp only [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, Finsupp.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) • x := rfl
      rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_one₀ (norm_coe_integerRing_le_one₂ c) (norm_nonneg _) hx
  · intro h
    rw [← E.sum_repr x]
    exact Submodule.sum_mem _ fun i _ => smul_mem_of_norm_le_one _ (h i) (Submodule.subset_span ⟨i, rfl⟩)

theorem lat_basis_span {ι : Type} [Fintype ι] (E : Module.Basis ι F V) :
    Lat (Submodule.span (oF F) (Set.range E)) := by
  refine ⟨Submodule.fg_span (Set.finite_range E), ?_⟩
  rw [Submodule.span_span_of_tower]
  exact E.span_eq

theorem lat_basis (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat M) :
    ∃ (ι : Type) (_ : Fintype ι) (E : Module.Basis ι F V), M = Submodule.span (oF F) (Set.range E) := by
  haveI := isDiscreteValuationRing_integers₅ h
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM.1
  haveI : Module.IsTorsionFree (oF F) V := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : (r : F) ≠ 0 := by
      intro e
      have : r = 0 := Subtype.ext e
      rw [this] at hr
      exact not_isRegular_zero hr
    exact smul_right_injective V hr0 hxy
  let b := Module.Free.chooseBasis (oF F) M
  let v : Module.Free.ChooseBasisIndex (oF F) M → V := fun i => (b i : V)
  have hspan : Submodule.span (oF F) (Set.range v) = M := by
    have : Set.range v = M.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨N, hN⟩ := exists_pow h g
    have hz : ∑ j, (⟨ϖ ^ N * g j, mem_integerRing_iff_norm_le_one₂.2 (hN j)⟩ : oF F) • b j = 0 := by
      ext
      have : ϖ ^ N • ∑ j, g j • v j = 0 := by rw [hg, smul_zero]
      rw [Finset.smul_sum] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; rfl
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hz i
    have h2 : ϖ ^ N * g i = 0 := congrArg Subtype.val this
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ h.ne)
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    have := hM.2
    rw [← hspan, Submodule.span_span_of_tower] at this
    exact this.ge
  refine ⟨_, inferInstance, Module.Basis.mk hli hsp, ?_⟩
  rw [Module.Basis.coe_mk, hspan]

theorem pow_mem (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat M) (x : V) : ∃ N : ℕ, ϖ ^ N • x ∈ M := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  obtain ⟨N, hN⟩ := exists_pow h (fun i => E.repr x i)
  refine ⟨N, mem_span_basis E |>.2 fun i => ?_⟩
  simpa using hN i

theorem pow_mem_mono (h : LF F q ϖ) {M : Submodule (oF F) V} {x : V} {n N : ℕ} (hn : n ≤ N) (hx : ϖ ^ n • x ∈ M) :
    ϖ ^ N • x ∈ M := by
  have e : ϖ ^ N • x = ϖ ^ (N - n) • ϖ ^ n • x := by rw [smul_smul, ← pow_add]; congr 2; omega
  rw [e]
  refine smul_mem_of_norm_le_one M ?_ hx
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.lt.le

theorem lat_of_pow (h : LF F q ϖ) {P : Submodule (oF F) V} (hP : P.FG) (hx : ∀ x, ∃ N : ℕ, ϖ ^ N • x ∈ P) : Lat P := by
  refine ⟨hP, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨N, hN⟩ := hx x
  have : x = (ϖ ^ N)⁻¹ • ϖ ^ N • x := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h.ne), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hN)

theorem fg_of_le (h : LF F q ϖ) {M P : Submodule (oF F) V} (hM : M.FG) (hP : P ≤ M) : P.FG := by
  haveI := isDiscreteValuationRing_integers₅ h
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM
  haveI : IsNoetherian (oF F) M := isNoetherian_of_isNoetherianRing_of_finite _ _
  have := IsNoetherian.noetherian (P.comap M.subtype)
  have h2 := this.map M.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 hP] at h2

theorem lat_inf (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) : Lat (M ⊓ N) := by
  refine lat_of_pow h (fg_of_le h hM.1 inf_le_left) fun x => ?_
  obtain ⟨a, ha⟩ := pow_mem h hM x
  obtain ⟨b, hb⟩ := pow_mem h hN x
  exact ⟨a + b, pow_mem_mono h (Nat.le_add_right a b) ha, pow_mem_mono h (Nat.le_add_left b a) hb⟩

theorem lat_mono {M N : Submodule (oF F) V} (hM : Lat M) (hMN : M ≤ N) (hN : N.FG) : Lat N :=
  ⟨hN, eq_top_iff.2 (hM.2.ge.trans (Submodule.span_mono hMN))⟩

theorem lat_sup {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) : Lat (M ⊔ N) :=
  lat_mono hM le_sup_left (hM.1.sup hN.1)

theorem lat_add_vec {M : Submodule (oF F) V} (hM : Lat M) (x : V) : Lat (M ⊔ Submodule.span (oF F) {x}) :=
  lat_mono hM le_sup_left (hM.1.sup (Submodule.fg_span_singleton x))

theorem fin_quot (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) :
    Finite (M ⧸ N.comap M.subtype) := by
  haveI := h.proper
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  choose n hn using fun i => pow_mem h hN (E i)
  have hK : ∀ i, ϖ ^ (∑ i, n i) • E i ∈ N := fun i =>
    pow_mem_mono h (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hn i)
  set K := ∑ i, n i
  have hp0 : ϖ ^ K ≠ 0 := pow_ne_zero _ h.ne
  have hpos : 0 < ‖ϖ ^ K‖ := norm_pos_iff.2 hp0
  obtain ⟨T, hTs, hTf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : F) 1) hpos
  haveI : Finite T := hTf
  have hT1 : ∀ t ∈ T, ‖t‖ ≤ 1 := fun t ht => by simpa using hTs ht
  let g : (ι → T) → (Submodule.span (oF F) (Set.range E) ⧸ N.comap (Submodule.span (oF F) (Set.range E)).subtype) :=
    fun f => Submodule.Quotient.mk ⟨∑ i, (f i : F) • E i, Submodule.sum_mem _ fun i _ =>
      smul_mem_of_norm_le_one _ (hT1 _ (f i).2) (Submodule.subset_span ⟨i, rfl⟩)⟩
  apply Finite.of_surjective g
  intro t
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have hc : ∀ i, ∃ t ∈ T, ‖E.repr m i - t‖ < ‖ϖ ^ K‖ := fun i => by
    have := hcov (show E.repr m i ∈ Metric.closedBall (0 : F) 1 by simpa using (mem_span_basis E).1 hm i)
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] at this
    exact this
  choose f hfT hf using hc
  refine ⟨fun i => ⟨f i, hfT i⟩, ?_⟩
  refine (Submodule.Quotient.eq _).2 ?_
  rw [Submodule.mem_comap]
  have e : (∑ i, f i • E i) - m = - ∑ i, ((E.repr m i - f i) / ϖ ^ K) • (ϖ ^ K • E i) := by
    conv_lhs => rw [← E.sum_repr m]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_mul_cancel₀ _ hp0, sub_smul]; abel
  simp only [Submodule.subtype_apply, Submodule.coe_sub]
  rw [e]
  refine N.neg_mem (Submodule.sum_mem _ fun i _ => smul_mem_of_norm_le_one _ ?_ (hK i))
  rw [norm_div]
  exact (div_le_one hpos).2 (hf i).le

end UnitaryTraceFormula.Fl.LatticeVolumeRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.LatticeVolumeRatio
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

structure Good (β : V → V → F) : Prop where
  add : ∀ x x' y, β (x + x') y = β x y + β x' y
  smul : ∀ (c : F) x y, β (c • x) y = c * β x y
  symm : ∀ x y, β x y = β y x
  nd : ∀ y, y ≠ 0 → ∃ x, β x y ≠ 0

variable {β : V → V → F}

theorem Good.add_r (hb : Good β) (x y y' : V) : β x (y + y') = β x y + β x y' := by
  rw [hb.symm, hb.add, hb.symm y, hb.symm y']
theorem Good.smul_r (hb : Good β) (c : F) (x y : V) : β x (c • y) = c * β x y := by
  rw [hb.symm, hb.smul, hb.symm y]
theorem Good.zero_l (hb : Good β) (y : V) : β 0 y = 0 := by
  have := hb.smul 0 (0 : V) y; simpa using this
theorem Good.zero_r (hb : Good β) (y : V) : β y 0 = 0 := by rw [hb.symm, hb.zero_l]
theorem Good.neg_l (hb : Good β) (x y : V) : β (-x) y = - β x y := by
  have := hb.smul (-1) x y; simpa using this
theorem Good.neg_r (hb : Good β) (x y : V) : β x (-y) = - β x y := by rw [hb.symm, hb.neg_l, hb.symm]
theorem Good.sub_l (hb : Good β) (x x' y : V) : β (x - x') y = β x y - β x' y := by
  rw [sub_eq_add_neg, hb.add, hb.neg_l, sub_eq_add_neg]
theorem Good.sub_r (hb : Good β) (x y y' : V) : β x (y - y') = β x y - β x y' := by
  rw [sub_eq_add_neg, hb.add_r, hb.neg_r, sub_eq_add_neg]
theorem Good.sum_l (hb : Good β) {ι : Type} (s : Finset ι) (f : ι → V) (y : V) : β (∑ i ∈ s, f i) y = ∑ i ∈ s, β (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [hb.zero_l]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hb.add, ih]

def Good.form (hb : Good β) : LinearMap.BilinForm F V :=
  LinearMap.mk₂ F β hb.add hb.smul hb.add_r hb.smul_r

theorem Good.form_apply (hb : Good β) (x y : V) : hb.form x y = β x y := rfl

theorem mem_perp (hb : Good β) {M : Submodule (oF F) V} {y : V} : y ∈ perp β M ↔ ∀ x ∈ M, ‖β x y‖ ≤ 1 := by
  constructor
  · intro h x hx
    induction h using Submodule.span_induction with
    | mem y hy => exact hy x hx
    | zero => simp [hb.zero_r]
    | add y y' _ _ h1 h2 =>
      rw [hb.add_r]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    | smul c y _ h1 =>
      have : c • y = (c : F) • y := rfl
      rw [this, hb.smul_r, norm_mul]; exact mul_le_one₀ (norm_coe_integerRing_le_one₂ c) (norm_nonneg _) h1
  · intro h; exact Submodule.subset_span h

theorem mem_perp_span (hb : Good β) {s : Set V} {y : V} :
    y ∈ perp β (Submodule.span (oF F) s) ↔ ∀ x ∈ s, ‖β x y‖ ≤ 1 := by
  rw [mem_perp hb]
  refine ⟨fun h x hx => h x (Submodule.subset_span hx), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [hb.zero_l]
  | add x x' _ _ h1 h2 =>
    rw [hb.add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  | smul c x _ h1 =>
    have : c • x = (c : F) • x := rfl
    rw [this, hb.smul, norm_mul]; exact mul_le_one₀ (norm_coe_integerRing_le_one₂ c) (norm_nonneg _) h1

theorem perp_anti (hb : Good β) {M N : Submodule (oF F) V} (h : M ≤ N) : perp β N ≤ perp β M := fun y hy =>
  (mem_perp hb).2 fun x hx => (mem_perp hb).1 hy x (h hx)

theorem Good.nondeg [FiniteDimensional F V] (hb : Good β) : hb.form.Nondegenerate := by
  have l : ∀ x, (∀ y, β x y = 0) → x = 0 := by
    intro x h
    by_contra hx
    obtain ⟨z, hz⟩ := hb.nd x hx
    apply hz
    rw [hb.symm]
    exact h z
  exact ⟨fun x hx => l x hx, fun y hy => l y fun x => by rw [hb.symm]; exact hy x⟩

theorem perp_basis [FiniteDimensional F V] (hb : Good β) {ι : Type} [Fintype ι] (E : Module.Basis ι F V) :
    perp β (Submodule.span (oF F) (Set.range E)) = Submodule.span (oF F) (Set.range (hb.form.dualBasis hb.nondeg E)) ∧
    perp β (Submodule.span (oF F) (Set.range (hb.form.dualBasis hb.nondeg E))) = Submodule.span (oF F) (Set.range E) := by
  set D := hb.form.dualBasis hb.nondeg E
  have hD : ∀ x i, D.repr x i = β x (E i) := fun x i => LinearMap.BilinForm.dualBasis_repr_apply _ _ _ _
  have hDE : ∀ i j, β (D i) (E j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left (B := hb.form) hb.nondeg E i j
  have hE : ∀ x i, E.repr x i = β x (D i) := by
    intro x i
    conv_rhs => rw [← E.sum_repr x]
    rw [hb.sum_l]
    simp only [hb.smul, hb.symm (E _) (D i), hDE]
    simp
  constructor
  · ext y
    rw [mem_perp_span hb, mem_span_basis D]
    constructor
    · intro h i; rw [hD, hb.symm]; exact h _ ⟨i, rfl⟩
    · rintro h _ ⟨i, rfl⟩; rw [hb.symm, ← hD]; exact h i
  · ext y
    rw [mem_perp_span hb, mem_span_basis E]
    constructor
    · intro h i; rw [hE, hb.symm]; exact h _ ⟨i, rfl⟩
    · rintro h _ ⟨i, rfl⟩; rw [hb.symm, ← hE]; exact h i

theorem lat_perp [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) {M : Submodule (oF F) V} (hM : Lat M) : Lat (perp β M) := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  rw [(perp_basis hb E).1]
  exact lat_basis_span _

theorem perp_perp [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) {M : Submodule (oF F) V} (hM : Lat M) :
    perp β (perp β M) = M := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hM
  rw [(perp_basis hb E).1, (perp_basis hb E).2]

variable {ψ : AddChar F ℂ}

theorem psi_ne_zero (x : F) : ψ x ≠ 0 := by
  intro e
  have := AddChar.map_add_eq_mul ψ x (-x)
  rw [e, zero_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
  exact one_ne_zero this

theorem psi_eq_of_sub {a b : F} (h : ψ (a - b) = 1) : ψ a = ψ b := by
  have := AddChar.map_add_eq_mul ψ (a - b) b
  rwa [sub_add_cancel, h, one_mul] at this

theorem psi_sub_of_eq {a b : F} (h : ψ a = ψ b) : ψ (a - b) = 1 := by
  have := AddChar.map_add_eq_mul ψ (a - b) b
  rw [sub_add_cancel, h] at this
  exact (mul_right_cancel₀ (psi_ne_zero b) (by rw [one_mul]; exact this)).symm

theorem psi_perp (hψ : HasUnitConductor₂ ϖ ψ) (hb : Good β) {M : Submodule (oF F) V} {x y : V} (hx : x ∈ M) (hy : y ∈ perp β M) :
    ψ (β x y) = 1 := hψ.1 _ ((mem_perp hb).1 hy x hx)

theorem exists_char_ne (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M : Submodule (oF F) V} {y : V} (hy : y ∉ perp β M) :
    ∃ m ∈ M, ψ (β m y) ≠ 1 := by
  rw [mem_perp hb] at hy
  push Not at hy
  obtain ⟨m, hm, h1⟩ := hy
  obtain ⟨x, hx, hψx⟩ := hψ.2
  set z := β m y
  have hz0 : z ≠ 0 := by intro e; rw [e] at h1; simp at h1; linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 : ‖z⁻¹‖ ≤ ‖ϖ‖ := h.disc _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1)
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  have h3 : ‖x / z‖ ≤ 1 := by
    rw [div_eq_mul_inv, norm_mul]
    calc ‖x‖ * ‖z⁻¹‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := mul_le_mul hx h2 (norm_nonneg _) (inv_pos.2 hp).le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  refine ⟨(x / z) • m, smul_mem_of_norm_le_one M h3 hm, ?_⟩
  rw [hb.smul, div_mul_cancel₀ _ hz0]
  exact hψx

theorem latticeIndex_pos (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) : 0 < ix M N := by
  haveI := fin_quot h hM hN
  exact Nat.card_pos

theorem ix_perp_perp_le [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M N : Submodule (oF F) V}
    (hM : Lat M) (hN : Lat N) (hNM : N ≤ M) : ix (perp β N) (perp β M) ≤ ix M N := by
  haveI := fin_quot h hM hN
  haveI := fin_quot h (lat_perp h hb hN) (lat_perp h hb hM)
  let G := M ⧸ N.comap M.subtype
  let H := perp β N ⧸ (perp β M).comap (perp β N).subtype
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  have key : ∀ (y : V), y ∈ perp β N → ∀ m m' : M, (Submodule.Quotient.mk m : G) = Submodule.Quotient.mk m' →
      ψ (β m y) = ψ (β m' y) := by
    intro y hy m m' e
    have e2 : (m : V) - m' ∈ N := by simpa using (Submodule.Quotient.eq _).1 e
    apply psi_eq_of_sub
    rw [← hb.sub_l]
    exact psi_perp hψ hb e2 hy
  have mkout : ∀ t : G, (Submodule.Quotient.mk (Quotient.out t) : G) = t := fun t => Quotient.out_eq t
  let chi : ∀ y : perp β N, AddChar G ℂ := fun y =>
    { toFun := fun t => ψ (β (Quotient.out t : M) y)
      map_zero_eq_one' := by
        have := key y y.2 (Quotient.out (0 : G)) 0 (by rw [mkout]; rfl)
        rw [this]
        simp [hb.zero_l]
      map_add_eq_mul' := fun s t => by
        rw [← AddChar.map_add_eq_mul, ← hb.add]
        have := key y y.2 (Quotient.out (s + t)) (Quotient.out s + Quotient.out t)
          (by rw [mkout, Submodule.Quotient.mk_add, mkout, mkout])
        simpa using this }
  have chi_mk : ∀ (y : perp β N) (m : M), chi y (Submodule.Quotient.mk m) = ψ (β m y) := fun y m =>
    key y y.2 _ _ (mkout _)
  let g : H → AddChar G ℂ := fun s => chi (Quotient.out s)
  have gi : Function.Injective g := by
    intro s s' e
    have hmem : ((Quotient.out s : perp β N) : V) - (Quotient.out s' : perp β N) ∈ perp β M := by
      by_contra hn
      obtain ⟨m, hm, hne⟩ := exists_char_ne h hb hψ hn
      apply hne
      rw [hb.sub_r]
      apply psi_sub_of_eq
      have := DFunLike.congr_fun e (Submodule.Quotient.mk (⟨m, hm⟩ : M))
      simpa [g, chi_mk] using this
    have mkoutH : ∀ t : H, (Submodule.Quotient.mk (Quotient.out t) : H) = t := fun t => Quotient.out_eq t
    rw [← mkoutH s, ← mkoutH s']
    exact (Submodule.Quotient.eq _).2 (by simpa using hmem)
  have := Fintype.card_le_of_injective g gi
  rw [AddChar.card_eq] at this
  change Nat.card H ≤ Nat.card G
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem ix_perp_perp_eq [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M N : Submodule (oF F) V}
    (hM : Lat M) (hN : Lat N) (hNM : N ≤ M) : ix (perp β N) (perp β M) = ix M N := by
  refine le_antisymm (ix_perp_perp_le h hb hψ hM hN hNM) ?_
  have := ix_perp_perp_le h hb hψ (lat_perp h hb hN) (lat_perp h hb hM) (perp_anti hb hNM)
  rwa [perp_perp h hb hM, perp_perp h hb hN] at this

theorem latticeIndex_eq_relIndex (M N : Submodule (oF F) V) : ix M N = N.toAddSubgroup.relIndex M.toAddSubgroup := rfl

theorem latticeIndex_self (M : Submodule (oF F) V) : ix M M = 1 := by
  rw [latticeIndex_eq_relIndex]; exact AddSubgroup.relIndex_self _

theorem ratio_mul (h : LF F q ϖ) {M N P : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) (hP : Lat P) (hNM : N ≤ M) :
    (ix N P : ℝ) / ix P N * ix M N = ix M P / ix P M := by
  have p1 := latticeIndex_pos h hP hN
  have p2 := latticeIndex_pos h hP hM
  rw [latticeIndex_eq_relIndex] at p1 p2
  simp only [latticeIndex_eq_relIndex]
  set n := N.toAddSubgroup
  set m := M.toAddSubgroup
  set p := P.toAddSubgroup
  have hnm : n ≤ m := hNM
  have t1 := AddSubgroup.relIndex_mul_relIndex (n ⊓ p) n m inf_le_left hnm
  have t2 := AddSubgroup.relIndex_mul_relIndex (n ⊓ p) (m ⊓ p) m (inf_le_inf_right _ hnm) inf_le_left
  have t3 := AddSubgroup.relIndex_mul_relIndex (n ⊓ p) (m ⊓ p) p (inf_le_inf_right _ hnm) inf_le_right
  have e1 : (n ⊓ p).relIndex p = n.relIndex p := AddSubgroup.inf_relIndex_right n p
  have e2 : (m ⊓ p).relIndex p = m.relIndex p := AddSubgroup.inf_relIndex_right m p
  have e3 : (n ⊓ p).relIndex n = p.relIndex n := by rw [inf_comm]; exact AddSubgroup.inf_relIndex_right p n
  have e4 : (m ⊓ p).relIndex m = p.relIndex m := by rw [inf_comm]; exact AddSubgroup.inf_relIndex_right p m
  rw [e3] at t1
  rw [e4] at t2
  rw [e1, e2] at t3
  have i0 : (n ⊓ p).relIndex (m ⊓ p) ≠ 0 := by
    intro e; rw [e, zero_mul] at t3; omega
  have c1 : (p.relIndex n : ℝ) * n.relIndex m = ((n ⊓ p).relIndex (m ⊓ p) : ℝ) * p.relIndex m := by
    exact_mod_cast t1.trans t2.symm
  have c3 : ((n ⊓ p).relIndex (m ⊓ p) : ℝ) * m.relIndex p = n.relIndex p := by exact_mod_cast t3
  have r0 : ((n ⊓ p).relIndex (m ⊓ p) : ℝ) ≠ 0 := by exact_mod_cast i0
  have r1 : (n.relIndex p : ℝ) ≠ 0 := by exact_mod_cast p1.ne'
  have r2 : (m.relIndex p : ℝ) ≠ 0 := by exact_mod_cast p2.ne'
  rw [← c3, div_mul_eq_mul_div, c1]
  field_simp

theorem vol_le [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M N : Submodule (oF F) V}
    (hM : Lat M) (hN : Lat N) (hNM : N ≤ M) : vol β N * ix M N = vol β M := by
  have hMp := lat_perp h hb hM
  have hNp := lat_perp h hb hN
  have r1 := ratio_mul h hM hN hNp hNM
  have r2 := ratio_mul h hNp hMp hM (perp_anti hb hNM)
  rw [ix_perp_perp_eq h hb hψ hM hN hNM] at r2
  have a1 : (0 : ℝ) < ix M (perp β N) := by exact_mod_cast latticeIndex_pos h hM hNp
  have a2 : (0 : ℝ) < ix (perp β N) M := by exact_mod_cast latticeIndex_pos h hNp hM
  have a3 : (0 : ℝ) < ix (perp β M) M := by exact_mod_cast latticeIndex_pos h hMp hM
  have a4 : (0 : ℝ) < ix M (perp β M) := by exact_mod_cast latticeIndex_pos h hM hMp
  have a5 : (0 : ℝ) < ix M N := by exact_mod_cast latticeIndex_pos h hM hN
  have a6 : (0 : ℝ) < ix N (perp β N) := by exact_mod_cast latticeIndex_pos h hN hNp
  have a7 : (0 : ℝ) < ix (perp β N) N := by exact_mod_cast latticeIndex_pos h hNp hN
  have key : (ix N (perp β N) : ℝ) / ix (perp β N) N * (ix M N : ℝ) ^ 2 = ix M (perp β M) / ix (perp β M) M := by
    have r3 : (ix M (perp β N) : ℝ) / ix (perp β N) M * ((ix (perp β M) M : ℝ) / ix M (perp β M) * ix M N) = 1 := by
      rw [r2]; field_simp
    rw [pow_two, ← mul_assoc, r1]
    field_simp at r3 ⊢
    linarith
  unfold vol
  rw [← key, Real.sqrt_mul (by positivity), Real.sqrt_sq a5.le]

theorem vol_perp [FiniteDimensional F V] (h : LF F q ϖ) (hb : Good β) {M : Submodule (oF F) V} (hM : Lat M) :
    vol β M * vol β (perp β M) = 1 := by
  have hMp := lat_perp h hb hM
  have a3 : (0 : ℝ) < ix (perp β M) M := by exact_mod_cast latticeIndex_pos h hMp hM
  have a4 : (0 : ℝ) < ix M (perp β M) := by exact_mod_cast latticeIndex_pos h hM hMp
  unfold vol
  rw [perp_perp h hb hM, ← Real.sqrt_mul (by positivity)]
  have : (ix M (perp β M) : ℝ) / ix (perp β M) M * (ix (perp β M) M / ix M (perp β M)) = 1 := by field_simp
  rw [this, Real.sqrt_one]

theorem vol_self {M : Submodule (oF F) V} (hM : perp β M = M) : vol β M = 1 := by
  unfold vol
  rw [hM, latticeIndex_self]; simp

end UnitaryTraceFormula.Fl.LatticeVolumeRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.LatticeVolumeRatio
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

def J (M : Submodule (oF F) V) (Φ : V → ℂ) : ℂ := ∑ᶠ x : V ⧸ M, Φ (Quotient.out x)

def Per (M : Submodule (oF F) V) (Φ : V → ℂ) : Prop := ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x

theorem per_sub {M : Submodule (oF F) V} {Φ : V → ℂ} (hP : Per M Φ) {x y : V} (hxy : x - y ∈ M) : Φ x = Φ y := by
  have := hP y (x - y) hxy
  rwa [add_sub_cancel] at this

theorem mk_out' {M : Submodule (oF F) V} (t : V ⧸ M) : Submodule.Quotient.mk (Quotient.out t) = t := Quotient.out_eq t

theorem out_sub (M : Submodule (oF F) V) (x : V) : Quotient.out (Submodule.Quotient.mk x : V ⧸ M) - x ∈ M :=
  (Submodule.Quotient.eq M).1 (mk_out' _)

theorem schwartz_periodic {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : ∃ M : Submodule (oF F) V, Lat M ∧ Per M Φ := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  exact ⟨M, hM, hP⟩

theorem isSchwartzBruhat_finite_support (h : LF F q ϖ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) {M : Submodule (oF F) V} (hM : Lat M) :
    (Function.support fun t : V ⧸ M => Φ (Quotient.out t)).Finite := by
  obtain ⟨M0, W, hM0, hW, hMW, hP, hs⟩ := hS
  have hW' := lat_sup hW hM
  haveI := fin_quot h hW' hM
  let g : ((W ⊔ M : Submodule (oF F) V) ⧸ M.comap (W ⊔ M).subtype) → V ⧸ M :=
    fun s => Submodule.Quotient.mk ((Quotient.out s : (W ⊔ M : Submodule (oF F) V)) : V)
  refine (Set.finite_range g).subset ?_
  intro t ht
  have hw : Quotient.out t ∈ W := by
    by_contra hn
    exact ht (hs _ hn)
  let w : (W ⊔ M : Submodule (oF F) V) := ⟨Quotient.out t, Submodule.mem_sup_left hw⟩
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  have e : Quotient.out (Submodule.Quotient.mk w : (W ⊔ M : Submodule (oF F) V) ⧸ M.comap (W ⊔ M).subtype) - w ∈ M.comap (W ⊔ M).subtype :=
    (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
  have e2 : ((Quotient.out (Submodule.Quotient.mk w : (W ⊔ M : Submodule (oF F) V) ⧸ M.comap (W ⊔ M).subtype) : (W ⊔ M : Submodule (oF F) V)) : V) - Quotient.out t ∈ M := by
    simpa [w] using e
  change Submodule.Quotient.mk _ = t
  rw [(Submodule.Quotient.eq M).2 e2, mk_out']

theorem finsum_fibre {G H : Type} (π : G → H) (n : ℕ) (hn : ∀ y, Nat.card {g // π g = y} = n) (hpos : 0 < n) (f : H → ℂ)
    (hf : (Function.support f).Finite) : ∑ᶠ g, f (π g) = n * ∑ᶠ y, f y := by
  have hfin : ∀ y, (π ⁻¹' {y}).Finite := fun y => by
    have : Nat.card {g // π g = y} ≠ 0 := by rw [hn]; omega
    haveI := Nat.finite_of_card_ne_zero this
    exact Set.finite_coe_iff.1 (show Finite ↑(π ⁻¹' {y}) from ‹Finite {g // π g = y}›)
  have hT := hf.preimage' (f := π) (fun y _ => hfin y)
  rw [finsum_eq_sum_of_support_subset (s := hT.toFinset) (fun g => f (π g)) (fun g hg => by simpa using hg),
    finsum_eq_sum_of_support_subset (s := hf.toFinset) f (fun g hg => by simpa using hg)]
  rw [← Finset.sum_fiberwise_of_maps_to' (t := hf.toFinset) (g := π) (fun i hi => by simpa using hi) f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← hn y]
  refine (Nat.subtype_card _ fun x => ?_).symm
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage]
  constructor
  · exact fun hx => hx.2
  · intro hx
    exact ⟨by rw [hx]; simpa using hy, hx⟩

theorem J_fibre (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) (hNM : N ≤ M) {Φ : V → ℂ}
    (hP : Per M Φ) (hS : IsSchwartzBruhat₄ (F := F) Φ) : J N Φ = ix M N * J M Φ := by
  let π : V ⧸ N → V ⧸ M := fun s => Submodule.Quotient.mk (Quotient.out s)
  have e1 : ∀ s : V ⧸ N, Φ (Quotient.out (π s)) = Φ (Quotient.out s) := fun s => per_sub hP (out_sub M _)
  have exists_place_above₆ : ∀ t, Nat.card {s // π s = t} = ix M N := by
    intro t
    symm
    have hπ : ∀ y : V, y - Quotient.out t ∈ M → π (Submodule.Quotient.mk y) = t := by
      intro y hy
      have : Quotient.out (Submodule.Quotient.mk y : V ⧸ N) - Quotient.out t ∈ M := by
        have := M.add_mem (hNM (out_sub N y)) hy
        simpa using this
      change Submodule.Quotient.mk _ = t
      rw [(Submodule.Quotient.eq M).2 this, mk_out']
    refine Nat.card_eq_of_bijective (fun u => ⟨Submodule.Quotient.mk (Quotient.out t + ((Quotient.out u : M) : V)),
      hπ _ (by simp)⟩) ⟨?_, ?_⟩
    · intro u u' e
      have e2 := congrArg Subtype.val e
      have e3 := (Submodule.Quotient.eq N).1 e2
      have mko : ∀ u : M ⧸ N.comap M.subtype, (Submodule.Quotient.mk (Quotient.out u) : M ⧸ N.comap M.subtype) = u :=
        fun u => Quotient.out_eq u
      rw [← mko u, ← mko u']
      refine (Submodule.Quotient.eq _).2 ?_
      simpa using e3
    · rintro ⟨s, hs⟩
      have hm : Quotient.out s - Quotient.out t ∈ M := by
        refine (Submodule.Quotient.eq M).1 ?_
        rw [mk_out']; exact hs
      let m : M := ⟨_, hm⟩
      refine ⟨Submodule.Quotient.mk m, Subtype.ext ?_⟩
      have e : Quotient.out (Submodule.Quotient.mk m : M ⧸ N.comap M.subtype) - m ∈ N.comap M.subtype :=
        (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
      have e2 : ((Quotient.out (Submodule.Quotient.mk m : M ⧸ N.comap M.subtype) : M) : V) - (Quotient.out s - Quotient.out t) ∈ N := by
        simpa [m] using e
      change Submodule.Quotient.mk _ = s
      rw [← mk_out' s]
      refine (Submodule.Quotient.eq N).2 ?_
      have : Quotient.out t + ((Quotient.out (Submodule.Quotient.mk m : M ⧸ N.comap M.subtype) : M) : V) - Quotient.out s =
          ((Quotient.out (Submodule.Quotient.mk m : M ⧸ N.comap M.subtype) : M) : V) - (Quotient.out s - Quotient.out t) := by abel
      rw [this]; exact e2
  have := finsum_fibre π (ix M N) exists_place_above₆ (latticeIndex_pos h hM hN) (fun t => Φ (Quotient.out t)) (isSchwartzBruhat_finite_support h hS hM)
  unfold J
  rw [← this]
  exact finsum_congr fun s => (e1 s).symm

variable {β : V → V → F} {ψ : AddChar F ℂ} [FiniteDimensional F V]
variable (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ)
include h hb hψ

theorem S_le {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) (hNM : N ≤ M) {Φ : V → ℂ}
    (hP : Per M Φ) (hS : IsSchwartzBruhat₄ (F := F) Φ) : (vol β N : ℂ) * J N Φ = vol β M * J M Φ := by
  rw [J_fibre h hM hN hNM hP hS, ← vol_le h hb hψ hM hN hNM]
  push_cast
  ring

theorem S_eq {M N : Submodule (oF F) V} (hM : Lat M) (hN : Lat N) {Φ : V → ℂ}
    (hP : Per M Φ) (hP' : Per N Φ) (hS : IsSchwartzBruhat₄ (F := F) Φ) : (vol β M : ℂ) * J M Φ = vol β N * J N Φ := by
  rw [← S_le h hb hψ hM (lat_inf h hM hN) inf_le_left hP hS, ← S_le h hb hψ hN (lat_inf h hM hN) inf_le_right hP' hS]

theorem schwartzIntegral_eq_of_periodic {M : Submodule (oF F) V} (hM : Lat M) {Φ : V → ℂ} (hP : Per M Φ) (hS : IsSchwartzBruhat₄ (F := F) Φ) :
    sint β Φ = vol β M * J M Φ := by
  have ex : ∃ M : Submodule (oF F) V, Lat M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x := schwartz_periodic hS
  have hs := Classical.epsilon_spec ex
  exact S_eq h hb hψ hs.1 hM hs.2 hP hS

omit hb hψ h in
theorem isSchwartzBruhat_add {Φ Ψ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hT : IsSchwartzBruhat₄ (F := F) Ψ) (h : LF F q ϖ) :
    IsSchwartzBruhat₄ (F := F) (fun v => Φ v + Ψ v) := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  obtain ⟨M', W', hM', hW', hMW', hP', hs'⟩ := hT
  refine ⟨M ⊓ M', W ⊔ W', lat_inf h hM hM', lat_sup hW hW', ?_, ?_, ?_⟩
  · exact inf_le_left.trans (hMW.trans le_sup_left)
  · intro x m hm
    beta_reduce
    rw [hP x m hm.1, hP' x m hm.2]
  · intro x hx
    beta_reduce
    rw [hs x fun e => hx (Submodule.mem_sup_left e), hs' x fun e => hx (Submodule.mem_sup_right e), add_zero]

omit hb hψ h in
theorem isSchwartzBruhat_smul (c : ℂ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : IsSchwartzBruhat₄ (F := F) (fun v => c * Φ v) := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  refine ⟨M, W, hM, hW, hMW, fun x m hm => by beta_reduce; rw [hP x m hm], fun x hx => by beta_reduce; rw [hs x hx, mul_zero]⟩

omit hb hψ in
theorem isSchwartzBruhat_translate {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (a : V) : IsSchwartzBruhat₄ (F := F) (fun v => Φ (v + a)) := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  refine ⟨M, W ⊔ Submodule.span (oF F) {a}, hM, lat_add_vec hW a, hMW.trans le_sup_left, ?_, ?_⟩
  · intro x m hm
    beta_reduce
    rw [show x + m + a = x + a + m by abel, hP _ m hm]
  · intro x hx
    refine hs _ fun e => hx ?_
    have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := Submodule.span (oF F) {a}) e)
      (Submodule.mem_sup_right (S := W) (Submodule.mem_span_singleton_self a))
    simpa using this

theorem per_lat {M : Submodule (oF F) V} (hM : Lat M) (y : V) :
    ∃ N : Submodule (oF F) V, Lat N ∧ N ≤ M ∧ ∀ m ∈ N, ‖β m y‖ ≤ 1 := by
  refine ⟨M ⊓ perp β (M ⊔ Submodule.span (oF F) {y}), lat_inf h hM (lat_perp h hb (lat_add_vec hM y)), inf_le_left, ?_⟩
  intro m hm
  rw [hb.symm]
  exact (mem_perp hb).1 hm.2 y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))

theorem schwartz_char {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (y : V) : IsSchwartzBruhat₄ (F := F) (fun v => Φ v * ψ (β v y)) := by
  obtain ⟨M, W, hM, hW, hMW, hP, hs⟩ := hS
  obtain ⟨N, hN, hNM, hy⟩ := per_lat h hb hψ hM y
  refine ⟨N, W, hN, hW, hNM.trans hMW, ?_, fun x hx => by beta_reduce; rw [hs x hx, zero_mul]⟩
  intro x m hm
  beta_reduce
  rw [hP x m (hNM hm), hb.add, AddChar.map_add_eq_mul, hψ.1 _ (hy m hm), mul_one]

theorem schwartzIntegral_add {Φ Ψ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hT : IsSchwartzBruhat₄ (F := F) Ψ) :
    sint β (fun v => Φ v + Ψ v) = sint β Φ + sint β Ψ := by
  obtain ⟨M, hM, hPM⟩ := schwartz_periodic hS
  obtain ⟨N, hN, hPN⟩ := schwartz_periodic hT
  have hI := lat_inf h hM hN
  have p1 : Per (M ⊓ N) Φ := fun x m hm => hPM x m hm.1
  have p2 : Per (M ⊓ N) Ψ := fun x m hm => hPN x m hm.2
  have p3 : Per (M ⊓ N) (fun v => Φ v + Ψ v) := fun x m hm => by
    beta_reduce; rw [p1 x m hm, p2 x m hm]
  rw [schwartzIntegral_eq_of_periodic h hb hψ hI p3 (isSchwartzBruhat_add hS hT h), schwartzIntegral_eq_of_periodic h hb hψ hI p1 hS, schwartzIntegral_eq_of_periodic h hb hψ hI p2 hT, ← mul_add]
  congr 1
  exact finsum_add_distrib (isSchwartzBruhat_finite_support h hS hI) (isSchwartzBruhat_finite_support h hT hI)

theorem schwartzIntegral_smul (c : ℂ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : sint β (fun v => c * Φ v) = c * sint β Φ := by
  obtain ⟨M, hM, hP⟩ := schwartz_periodic hS
  have p3 : Per M (fun v => c * Φ v) := fun x m hm => by beta_reduce; rw [hP x m hm]
  rw [schwartzIntegral_eq_of_periodic h hb hψ hM p3 (isSchwartzBruhat_smul c hS), schwartzIntegral_eq_of_periodic h hb hψ hM hP hS, mul_left_comm]
  congr 1
  exact (mul_finsum' _ c (isSchwartzBruhat_finite_support h hS hM)).symm

theorem schwartzIntegral_translate {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (a : V) : sint β (fun v => Φ (v + a)) = sint β Φ := by
  obtain ⟨M, hM, hP⟩ := schwartz_periodic hS
  have p3 : Per M (fun v => Φ (v + a)) := fun x m hm => by
    beta_reduce; rw [show x + m + a = x + a + m by abel, hP _ m hm]
  rw [schwartzIntegral_eq_of_periodic h hb hψ hM p3 (isSchwartzBruhat_translate h hS a), schwartzIntegral_eq_of_periodic h hb hψ hM hP hS]
  congr 1
  unfold J
  have e : ∀ t : V ⧸ M, Φ (Quotient.out t + a) = Φ (Quotient.out (t + Submodule.Quotient.mk a)) := fun t => by
    refine per_sub hP ((Submodule.Quotient.eq M).1 ?_)
    rw [Submodule.Quotient.mk_add, mk_out', mk_out']
  rw [finsum_congr e]
  exact finsum_comp_equiv (Equiv.addRight (Submodule.Quotient.mk a : V ⧸ M)) (f := fun t => Φ (Quotient.out t))

end UnitaryTraceFormula.Fl.LatticeVolumeRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.LatticeVolumeRatio
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]
variable {β : V → V → F} {ψ : AddChar F ℂ} [FiniteDimensional F V]

def bas (β : V → V → F) (ψ : AddChar F ℂ) (x : V) (M : Submodule (oF F) V) (z v : V) : ℂ := if v - x ∈ M then ψ (β v z) else 0

def PP (β : V → V → F) (ψ : AddChar F ℂ) (Φ : V → ℂ) : Prop :=
  IsSchwartzBruhat₄ (F := F) (four β ψ Φ) ∧ ∀ x, four β ψ (four β ψ Φ) x = Φ (-x)

variable (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ)
include h hb hψ

theorem schwartz_bas {M : Submodule (oF F) V} (hM : Lat M) (x z : V) : IsSchwartzBruhat₄ (F := F) (bas β ψ x M z) := by
  obtain ⟨N, hN, hNM, hy⟩ := per_lat h hb hψ hM z
  refine ⟨N, M ⊔ Submodule.span (oF F) {x}, hN, lat_add_vec hM x, hNM.trans le_sup_left, ?_, ?_⟩
  · intro v m hm
    unfold bas
    have e : v + m - x ∈ M ↔ v - x ∈ M := by
      rw [show v + m - x = v - x + m by abel]
      exact M.add_mem_iff_left (hNM hm)
    simp only [e]
    split_ifs
    · rw [hb.add, AddChar.map_add_eq_mul, hψ.1 _ (hy m hm), mul_one]
    · rfl
  · intro v hv
    unfold bas
    rw [if_neg]
    intro e
    apply hv
    have := Submodule.add_mem _ (Submodule.mem_sup_left (T := Submodule.span (oF F) {x}) e)
      (Submodule.mem_sup_right (S := M) (Submodule.mem_span_singleton_self x))
    simpa using this

theorem bas_char (M : Submodule (oF F) V) (x z y : V) :
    (fun v => bas β ψ x M z v * ψ (β v y)) = bas β ψ x M (z + y) := by
  funext v
  unfold bas
  split_ifs
  · rw [hb.add_r, AddChar.map_add_eq_mul]
  · rw [zero_mul]

theorem per_bas {M : Submodule (oF F) V} (x : V) {w : V} (hw : w ∈ perp β M) : Per M (bas β ψ x M w) := by
  intro v m hm
  unfold bas
  have e : v + m - x ∈ M ↔ v - x ∈ M := by
    rw [show v + m - x = v - x + m by abel]
    exact M.add_mem_iff_left hm
  simp only [e]
  split_ifs
  · rw [hb.add, AddChar.map_add_eq_mul, psi_perp hψ hb hm hw, mul_one]
  · rfl

theorem schwartzIntegral_character_on_coset {M : Submodule (oF F) V} (hM : Lat M) (x w : V) :
    sint β (bas β ψ x M w) = if w ∈ perp β M then (vol β M : ℂ) * ψ (β x w) else 0 := by
  split_ifs with hw
  · rw [schwartzIntegral_eq_of_periodic h hb hψ hM (per_bas h hb hψ x hw) (schwartz_bas h hb hψ hM x w)]
    congr 1
    unfold J
    rw [finsum_eq_single _ (Submodule.Quotient.mk x : V ⧸ M)]
    · rw [per_sub (per_bas h hb hψ x hw) (out_sub M x)]
      simp [bas]
    · intro t ht
      unfold bas
      rw [if_neg]
      intro e
      apply ht
      rw [← mk_out' t]
      exact (Submodule.Quotient.eq M).2 e
  · obtain ⟨m, hm, hne⟩ := exists_char_ne h hb hψ hw
    have hS := schwartz_bas h hb hψ hM x w (ψ := ψ)
    have h1 := schwartzIntegral_translate h hb hψ hS m
    have fn : (fun v => bas β ψ x M w (v + m)) = fun v => ψ (β m w) * bas β ψ x M w v := by
      funext v
      unfold bas
      have e : v + m - x ∈ M ↔ v - x ∈ M := by
        rw [show v + m - x = v - x + m by abel]
        exact M.add_mem_iff_left hm
      simp only [e]
      split_ifs
      · rw [hb.add, AddChar.map_add_eq_mul, mul_comm]
      · simp
    rw [fn, schwartzIntegral_smul h hb hψ _ hS] at h1
    have h2 : (ψ (β m w) - 1) * sint β (bas β ψ x M w) = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

theorem four_bas {M : Submodule (oF F) V} (hM : Lat M) (x z : V) :
    four β ψ (bas β ψ x M z) = fun y => ((vol β M : ℂ) * ψ (β x z)) * bas β ψ (-z) (perp β M) x y := by
  funext y
  unfold four
  rw [bas_char h hb hψ, schwartzIntegral_character_on_coset h hb hψ hM]
  unfold bas
  rw [show y - -z = z + y by abel]
  split_ifs
  · rw [hb.add_r, AddChar.map_add_eq_mul, hb.symm y x]; ring
  · simp

theorem four_add {Φ Ψ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hT : IsSchwartzBruhat₄ (F := F) Ψ) (y : V) :
    four β ψ (fun v => Φ v + Ψ v) y = four β ψ Φ y + four β ψ Ψ y := by
  unfold four
  simp only [add_mul]
  exact schwartzIntegral_add h hb hψ (schwartz_char h hb hψ hS y) (schwartz_char h hb hψ hT y)

theorem four_smul (c : ℂ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (y : V) :
    four β ψ (fun v => c * Φ v) y = c * four β ψ Φ y := by
  unfold four
  simp only [mul_assoc]
  exact schwartzIntegral_smul h hb hψ c (schwartz_char h hb hψ hS y)

theorem PP_bas_of_lattice {M : Submodule (oF F) V} (hM : Lat M) (x z : V) : PP β ψ (bas β ψ x M z) := by
  have hMp := lat_perp h hb hM
  refine ⟨?_, fun w => ?_⟩
  · rw [four_bas h hb hψ hM]
    exact isSchwartzBruhat_smul _ (schwartz_bas h hb hψ hMp _ _)
  · rw [four_bas h hb hψ hM, four_smul h hb hψ _ (schwartz_bas h hb hψ hMp _ _), four_bas h hb hψ hMp,
      perp_perp h hb hM]
    have hv : (vol β M : ℂ) * vol β (perp β M) = 1 := by exact_mod_cast vol_perp h hb hM
    have hc : ψ (β x z) * ψ (β (-z) x) = 1 := by
      rw [← AddChar.map_add_eq_mul, hb.neg_l, hb.symm z x, add_neg_cancel, AddChar.map_zero_eq_one]
    have e : bas β ψ (-x) M (-z) w = bas β ψ x M z (-w) := by
      unfold bas
      have e1 : w - -x ∈ M ↔ -w - x ∈ M := by
        rw [show -w - x = -(w - -x) by abel]
        exact (M.neg_mem_iff).symm
      simp only [e1]
      rw [hb.neg_r, hb.neg_l]
    beta_reduce
    rw [e]
    calc _ = ((vol β M : ℂ) * vol β (perp β M)) * (ψ (β x z) * ψ (β (-z) x)) * bas β ψ x M z (-w) := by ring
      _ = _ := by rw [hv, hc]; ring

theorem PP_smul_of_schwartz (c : ℂ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hP : PP β ψ Φ) : PP β ψ (fun v => c * Φ v) := by
  have e : four β ψ (fun v => c * Φ v) = fun y => c * four β ψ Φ y := funext (four_smul h hb hψ c hS)
  refine ⟨?_, fun x => ?_⟩
  · rw [e]; exact isSchwartzBruhat_smul c hP.1
  · rw [e, four_smul h hb hψ c hP.1, hP.2]

theorem isSchwartzBruhat_property_add {Φ Ψ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (hT : IsSchwartzBruhat₄ (F := F) Ψ) (hP : PP β ψ Φ) (hQ : PP β ψ Ψ) :
    PP β ψ (fun v => Φ v + Ψ v) := by
  have e : four β ψ (fun v => Φ v + Ψ v) = fun y => four β ψ Φ y + four β ψ Ψ y := funext (four_add h hb hψ hS hT)
  refine ⟨?_, fun x => ?_⟩
  · rw [e]; exact isSchwartzBruhat_add hP.1 hQ.1 h
  · rw [e, four_add h hb hψ hP.1 hQ.1, hP.2, hQ.2]

theorem isSchwartzBruhat_sum_lattice_cosets {M : Submodule (oF F) V} (hM : Lat M) {ι : Type} (S : Finset ι) (c : ι → ℂ) (o : ι → V) :
    IsSchwartzBruhat₄ (F := F) (fun v => ∑ t ∈ S, c t * bas β ψ (o t) M 0 v) ∧ PP β ψ (fun v => ∑ t ∈ S, c t * bas β ψ (o t) M 0 v) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : (fun v => ∑ t ∈ (∅ : Finset ι), c t * bas β ψ (o t) M 0 v) = fun v => (0 : ℂ) * bas β ψ 0 M 0 v := by
      funext v; simp
    rw [e]
    exact ⟨isSchwartzBruhat_smul 0 (schwartz_bas h hb hψ hM 0 0), PP_smul_of_schwartz h hb hψ 0 (schwartz_bas h hb hψ hM 0 0) (PP_bas_of_lattice h hb hψ hM 0 0)⟩
  | insert a s ha ih =>
    have e : (fun v => ∑ t ∈ insert a s, c t * bas β ψ (o t) M 0 v) =
        fun v => c a * bas β ψ (o a) M 0 v + ∑ t ∈ s, c t * bas β ψ (o t) M 0 v := by
      funext v; exact Finset.sum_insert ha
    rw [e]
    have h1 := isSchwartzBruhat_smul (c a) (schwartz_bas h hb hψ hM (o a) 0 (ψ := ψ))
    exact ⟨isSchwartzBruhat_add h1 ih.1 h, isSchwartzBruhat_property_add h hb hψ h1 ih.1
      (PP_smul_of_schwartz h hb hψ _ (schwartz_bas h hb hψ hM _ _) (PP_bas_of_lattice h hb hψ hM _ _)) ih.2⟩

theorem PP_of_schwartz {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : PP β ψ Φ := by
  obtain ⟨M, hM, hP⟩ := schwartz_periodic hS
  have hf := isSchwartzBruhat_finite_support h hS hM
  have e : Φ = fun v => ∑ t ∈ hf.toFinset, Φ (Quotient.out t) * bas β ψ (Quotient.out t) M 0 v := by
    funext v
    have e1 : ∀ t : V ⧸ M, bas β ψ (Quotient.out t) M 0 v = if Submodule.Quotient.mk v = t then 1 else 0 := by
      intro t
      unfold bas
      rw [hb.zero_r, AddChar.map_zero_eq_one]
      refine if_congr ?_ rfl rfl
      rw [← Submodule.Quotient.eq, mk_out']
    simp only [e1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    have e2 : Φ (Quotient.out (Submodule.Quotient.mk v : V ⧸ M)) = Φ v := per_sub hP (out_sub M v)
    split_ifs with hv
    · exact e2.symm
    · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hv
      rw [← e2, hv]
  rw [e]
  exact (isSchwartzBruhat_sum_lattice_cosets h hb hψ hM _ _ _).2

theorem schwartz_fourier {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : IsSchwartzBruhat₄ (F := F) (four β ψ Φ) := (PP_of_schwartz h hb hψ hS).1

theorem four_four {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (x : V) : four β ψ (four β ψ Φ) x = Φ (-x) :=
  (PP_of_schwartz h hb hψ hS).2 x

theorem four_ind {M : Submodule (oF F) V} (hM : Lat M) (x : V) :
    four β ψ (fun v => if v - x ∈ M then 1 else 0) = fun y => if y ∈ perp β M then (vol β M : ℂ) * ψ (β x y) else 0 := by
  have e : (fun v => if v - x ∈ M then (1 : ℂ) else 0) = bas β ψ x M 0 := by
    funext v
    unfold bas
    rw [hb.zero_r, AddChar.map_zero_eq_one]
  rw [e, four_bas h hb hψ hM]
  funext y
  unfold bas
  simp only [neg_zero, sub_zero, hb.zero_r, AddChar.map_zero_eq_one, mul_one]
  split_ifs
  · rw [hb.symm y x]
  · simp

theorem four_self {M : Submodule (oF F) V} (hM : Lat M) (hs : perp β M = M) :
    four β ψ (fun x => if x ∈ M then 1 else 0) = fun x => if x ∈ M then 1 else 0 := by
  have := four_ind h hb hψ hM 0
  simp only [sub_zero, hb.zero_l, AddChar.map_zero_eq_one, mul_one, vol_self hs, hs] at this
  simpa using this

end UnitaryTraceFormula.Fl.LatticeVolumeRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.LatticeVolumeRatio
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A]

theorem good_splitPairing {lam : A →ₗ[F] F} (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) : Good (splitPairing lam) where
  add x x' y := by
    unfold splitPairing
    rw [← map_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  smul c x y := by
    unfold splitPairing
    rw [show ∀ z : A, c * lam z = lam (c • z) from fun z => by rw [map_smul, smul_eq_mul]]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd]
    simp only [Algebra.smul_def]
    ring
  symm x y := by
    unfold splitPairing
    congr 1
    ring
  nd y hy := by
    by_cases h1 : y.1 = 0
    · have h2 : y.2 ≠ 0 := fun e => hy (Prod.ext h1 e)
      obtain ⟨x, hx⟩ := hnd _ h2
      refine ⟨(x, 0), ?_⟩
      simpa [splitPairing] using hx
    · obtain ⟨x, hx⟩ := hnd _ h1
      refine ⟨(0, x), ?_⟩
      simpa [splitPairing, mul_comm] using hx

theorem disc_ne (h : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) : b ^ 2 + 4 * a ≠ 0 := by
  intro e
  haveI := h.ch
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hc : (b / 2) ^ 2 = -a := by
    field_simp
    linear_combination e
  have hn : ‖b / 2‖ ≤ 1 := by
    have h3 : ‖b / 2‖ ^ 2 = ‖a‖ := by rw [← norm_pow, hc, norm_neg]
    by_contra hn
    have : 1 < ‖b / 2‖ ^ 2 := one_lt_pow₀ (not_le.1 hn) two_ne_zero
    rw [h3] at this
    linarith [hq.1]
  have := hq.2.2 _ hn
  have z : (b / 2) ^ 2 - b * (b / 2) - a = 0 := by
    have : b * (b / 2) = 2 * (b / 2) ^ 2 := by field_simp
    rw [this, hc]; ring
  rw [z, norm_zero] at this
  exact zero_ne_one this

theorem unitaryPairing_eq (lam : A →ₗ[F] F) (h : A) (x y : QuadraticBaseChange₂ a b A) : bU lam h x y =
    lam (h * (2 * x.re * y.re + algebraMap F A b * (x.im * y.re + x.re * y.im) - 2 * algebraMap F A a * x.im * y.im)) := by
  unfold bU trB
  congr 1
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

theorem good_unitaryPairing (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) {lam : A →ₗ[F] F} (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (u : Aˣ) :
    Good (bU (a := a) (b := b) lam (u : A)) where
  add x x' y := by
    simp only [unitaryPairing_eq]
    rw [← map_add]
    congr 1
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ring
  smul c x y := by
    simp only [unitaryPairing_eq]
    rw [show ∀ z : A, c * lam z = lam (c • z) from fun z => by rw [map_smul, smul_eq_mul]]
    congr 1
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul]
    simp only [Algebra.smul_def]
    ring
  symm x y := by
    simp only [unitaryPairing_eq]
    congr 1
    ring
  nd y hy := by
    set a' := algebraMap F A a
    set b' := algebraMap F A b
    set s := 2 * y.re + b' * y.im with hs
    set t := b' * y.re - 2 * a' * y.im with ht
    have hD := disc_ne hF hq
    have hinj : ∀ z : A, (b ^ 2 + 4 * a) • z = 0 → z = 0 := fun z hz =>
      (smul_eq_zero.1 hz).resolve_left hD
    have hDa : ∀ z : A, (b ^ 2 + 4 * a) • z = (b' ^ 2 + 4 * a') * z := fun z => by
      rw [Algebra.smul_def]; simp [a', b', map_ofNat]
    have hst : s ≠ 0 ∨ t ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hy
      have e0 : (b' ^ 2 + 4 * a') * y.re = 2 * a' * s + b' * t := by rw [hs, ht]; ring
      have e1 : (b' ^ 2 + 4 * a') * y.im = b' * s - 2 * t := by rw [hs, ht]; ring
      ext
      · apply hinj; rw [hDa, e0, hc.1, hc.2]; simp
      · apply hinj; rw [hDa, e1, hc.1, hc.2]; simp
    have hu : ∀ z : A, z ≠ 0 → (u : A) * z ≠ 0 := fun z hz => by
      rwa [Ne, Units.mul_right_eq_zero]
    rcases hst with h1 | h1
    · obtain ⟨x, hx⟩ := hnd _ (hu _ h1)
      refine ⟨⟨x, 0⟩, ?_⟩
      rw [unitaryPairing_eq]
      convert hx using 2
      simp only [hs]
      ring
    · obtain ⟨x, hx⟩ := hnd _ (hu _ h1)
      refine ⟨⟨0, x⟩, ?_⟩
      rw [unitaryPairing_eq]
      convert hx using 2
      simp only [ht]
      ring

end UnitaryTraceFormula.Fl.LatticeVolumeRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl

theorem w0 : W0 := by
  unfold W0 AllG
  intro F _ q ϖ a b A _ _ lam ψ hW
  obtain ⟨h, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := h.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  have g2 := fun u : Aˣ => LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) h hq hnd u
  exact ⟨fun Φ hS => ⟨LatticeVolumeRatio.schwartz_fourier h g1 hψ hS, LatticeVolumeRatio.four_four h g1 hψ hS⟩,
    fun u φ hS => ⟨LatticeVolumeRatio.schwartz_fourier h (g2 u) hψ hS, LatticeVolumeRatio.four_four h (g2 u) hψ hS⟩,
    fun M hM hs => LatticeVolumeRatio.four_self h g1 hψ hM hs,
    fun u M hM hs => LatticeVolumeRatio.four_self h (g2 u) hψ hM hs⟩

end UnitaryTraceFormula.Fl
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] {q : ℕ} {ϖ : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]

lemma coord_bound {ι : Type} [Fintype ι] (b : Module.Basis ι F E) : ∃ C : ℝ, 0 < C ∧ ∀ z i, ‖b.repr z i‖ ≤ C * ‖z‖ := by
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨1 + ∑ i, ‖c i‖, by positivity, fun z i => ?_⟩
  have h1 : ‖c i z‖ ≤ ‖c i‖ * ‖z‖ := (c i).le_opNorm z
  have h2 : ‖c i‖ ≤ ∑ j, ‖c j‖ := Finset.single_le_sum (f := fun j => ‖c j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : c i z = b.repr z i := rfl
  rw [← h3]
  nlinarith [norm_nonneg z, norm_nonneg (c i)]

lemma lat_ball (h : LF F q ϖ) {M : Submodule (oF F) E} (hM : Lat M) : ∃ r : ℝ, 0 < r ∧ ∀ z, ‖z‖ ≤ r → z ∈ M := by
  obtain ⟨ι, _, b, rfl⟩ := lat_basis h hM
  obtain ⟨C, hC, hb⟩ := coord_bound b
  refine ⟨1 / C, by positivity, fun z hz => (mem_span_basis b).2 fun i => (hb z i).trans ?_⟩
  have := mul_le_mul_of_nonneg_left hz hC.le
  rwa [mul_one_div_cancel hC.ne'] at this

lemma lat_bdd (h : LF F q ϖ) {M : Submodule (oF F) E} (hM : Lat M) : ∃ R : ℝ, ∀ z ∈ M, ‖z‖ ≤ R := by
  obtain ⟨ι, _, b, rfl⟩ := lat_basis h hM
  refine ⟨∑ i, ‖b i‖, fun z hz => ?_⟩
  have hc := (mem_span_basis b).1 hz
  conv_lhs => rw [← b.sum_repr z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc i)

lemma scaled (h : LF F q ϖ) {M : Submodule (oF F) E} (hM : Lat M) {c : F} (hc : c ≠ 0) :
    ∃ M' : Submodule (oF F) E, Lat M' ∧ ∀ z, z ∈ M' ↔ c⁻¹ • z ∈ M := by
  obtain ⟨ι, _, b, rfl⟩ := lat_basis h hM
  refine ⟨_, lat_basis_span (b.map (LinearEquiv.smulOfNeZero F E c hc)), fun z => ?_⟩
  rw [mem_span_basis, mem_span_basis]
  have e : (LinearEquiv.smulOfNeZero F E c hc).symm z = c⁻¹ • z := rfl
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, e]

lemma small_pow (h : LF F q ϖ) {t : ℝ} (ht : 0 < t) : ∃ n : ℕ, ‖ϖ‖ ^ n < t :=
  exists_pow_lt_of_lt_one ht h.lt

lemma ex_lat_in (h : LF F q ϖ) {r : ℝ} (hr : 0 < r) : ∃ M : Submodule (oF F) E, Lat M ∧ ∀ z ∈ M, ‖z‖ ≤ r := by
  have hL := lat_basis_span (Module.finBasis F E)
  obtain ⟨R0, hR0⟩ := lat_bdd h hL
  obtain ⟨n, hn⟩ := small_pow h (t := r / (|R0| + 1)) (by positivity)
  have hc : ϖ ^ n ≠ 0 := pow_ne_zero _ h.ne
  obtain ⟨M', hM', hz⟩ := scaled h hL hc
  refine ⟨M', hM', fun z hzM => ?_⟩
  have h1 := hR0 _ ((hz z).1 hzM)
  have h2 : z = ϖ ^ n • ((ϖ ^ n)⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h2, norm_smul, norm_pow]
  rw [lt_div_iff₀ (by positivity)] at hn
  have h3 : R0 ≤ |R0| + 1 := by linarith [le_abs_self R0]
  have h4 : 0 ≤ ‖ϖ‖ ^ n := by positivity
  nlinarith [norm_nonneg ((ϖ ^ n)⁻¹ • z)]

lemma ex_lat_out (h : LF F q ϖ) (R : ℝ) : ∃ M : Submodule (oF F) E, Lat M ∧ ∀ z, ‖z‖ ≤ R → z ∈ M := by
  have hL := lat_basis_span (Module.finBasis F E)
  obtain ⟨r0, hr0, hb⟩ := lat_ball h hL
  obtain ⟨n, hn⟩ := small_pow h (t := r0 / (|R| + 1)) (by positivity)
  have hc : ϖ ^ n ≠ 0 := pow_ne_zero _ h.ne
  obtain ⟨M', hM', hz⟩ := scaled h hL (inv_ne_zero hc)
  refine ⟨M', hM', fun z hzR => (hz z).2 (hb _ ?_)⟩
  rw [inv_inv, norm_smul, norm_pow]
  rw [lt_div_iff₀ (by positivity)] at hn
  have h3 : R ≤ |R| + 1 := by linarith [le_abs_self R]
  have h4 : 0 ≤ ‖ϖ‖ ^ n := by positivity
  nlinarith [norm_nonneg z]

lemma exists_ball_of_schwartzBruhat (h : LF F q ϖ) {Φ : E → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) : ∃ r R : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ R ∧
    (∀ a b, ‖a - b‖ ≤ r → Φ a = Φ b) ∧ ∀ a, Φ a ≠ 0 → ‖a‖ ≤ R := by
  obtain ⟨M, M', hM, hM', -, hper, hsup⟩ := hS
  obtain ⟨r0, hr0, hb⟩ := lat_ball h hM
  obtain ⟨R0, hR0⟩ := lat_bdd h hM'
  refine ⟨min r0 1, max R0 1, lt_min hr0 one_pos, min_le_right _ _, le_max_right _ _, fun a b hab => ?_, fun a ha => ?_⟩
  · have := hper b (a - b) (hb _ (hab.trans (min_le_left _ _)))
    rwa [add_sub_cancel] at this
  · by_contra hc
    exact ha (hsup a fun hm => hc ((hR0 a hm).trans (le_max_left _ _)))

lemma schwartzBruhat_of_ball (h : LF F q ϖ) {Φ : E → ℂ} {r R : ℝ} (hr : 0 < r) (hper : ∀ a b, ‖a - b‖ ≤ r → Φ a = Φ b)
    (hsup : ∀ a, Φ a ≠ 0 → ‖a‖ ≤ R) : IsSchwartzBruhat₄ (F := F) Φ := by
  obtain ⟨M, hM, h1⟩ := ex_lat_in (E := E) h hr
  obtain ⟨M', hM', h2⟩ := ex_lat_out (E := E) h (max R r)
  refine ⟨M, M', hM, hM', fun z hz => h2 z ((h1 z hz).trans (le_max_right _ _)), fun x m hm => ?_, fun x hx => ?_⟩
  · exact hper _ _ (by simpa using h1 m hm)
  · by_contra hc
    exact hx (h2 x ((hsup x hc).trans (le_max_left _ _)))

end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.SelfDualFunctionalCount
open UnitaryTraceFormula.Fl

def topCoefficientFunctional {F : Type} [NormedField F] (f0 : (oF F)[X]) (hf0 : f0.Monic) :
    AdjoinRoot (f0.map (algebraMap (oF F) F)) →ₗ[F] F :=
  (lcoeff F (f0.natDegree - 1)).comp (AdjoinRoot.modByMonicHom (hf0.map (algebraMap (oF F) F)))

def LastCoeffSelfDual : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F), LF F q ϖ →
  ∀ (f0 : (oF F)[X]) (hf0 : f0.Monic), IsSelfDualOrder (topCoefficientFunctional f0 hf0) (AdjoinRoot.root (f0.map (algebraMap (oF F) F)))

def SelfDualNondegenerate : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (A : Type) [CommRing A] [Algebra F A] (X : A)
  (lam : A →ₗ[F] F), LF F q ϖ → FiniteDimensional F A → IsIntegral (oF F) X → IsSelfDualOrder lam X →
  ∀ z : A, (∀ y, lam (z * y) = 0) → z = 0

end UnitaryTraceFormula.SelfDualFunctionalCount
end
end
