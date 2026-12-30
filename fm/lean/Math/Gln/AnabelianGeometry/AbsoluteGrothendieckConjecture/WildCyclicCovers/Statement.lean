import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DecompositionGroup

namespace AbsoluteGrothendieck.WildCyclicCovers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial MeasureTheory
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

structure Loc : Prop where
  ext : ∀ (q : ℕ) [Fact q.Prime], KummerClassesFrobenius.ExtensionStatement q
  locN : ∀ (q : ℕ) [Fact q.Prime], KummerClassesFrobenius.DecompositionGroupNumberField q
  chi : ∀ (q : ℕ) [Fact q.Prime] (D : Type) [Group D] [MulSemiringAction D ℂ_[q]], KummerClassesFrobenius.CyclotomicCharacterLaws q D
  fin : ∀ (q : ℕ) [Fact q.Prime] (D : Type) [Group D] [MulSemiringAction D ℂ_[q]], KummerClassesFrobenius.FinitenessProperties q D

section Tate
variable (q : ℕ) [Fact q.Prime]
def ResidueMapExists : Prop := ∃ rs : ℂ_[q] → Fb q, IsResidueMapComplexPadic rs
def ReductionStatement : Prop := ∀ rs : ℂ_[q] → Fb q, IsResidueMapComplexPadic rs →
  (∀ φ : TateAlgebra₂ q, ‖φ‖ ≤ 1 → ∃! p : (Fb q)[X], IsRed rs φ p) ∧
  (∀ (φ : TateAlgebra₂ q) (p : (Fb q)[X]), IsRed rs φ p → (p = 0 ↔ ‖φ‖ < 1)) ∧
  (∀ φ : TateAlgebra₂ q, ∃ a : ClosedUnitDisc q, ‖evT φ a‖ = ‖φ‖) ∧ (∀ φ ψ : TateAlgebra₂ q, ‖φ * ψ‖ = ‖φ‖ * ‖ψ‖) ∧
  ∀ (φ : TateAlgebra₂ q) (S : Set (ClosedUnitDisc q)) (b : ℝ), Dense S → (∀ a ∈ S, ‖evT φ a‖ ≤ b) → ‖φ‖ ≤ b
def DivisibilityStatement : Prop := ∀ (φ : TateAlgebra₂ q) (a : ClosedUnitDisc q), evT φ a = 0 →
  ∃ ψ : TateAlgebra₂ q, φ = (sT q - algebraMap ℂ_[q] (TateAlgebra₂ q) a.1) * ψ ∧ ‖ψ‖ = ‖φ‖
def ZerosStatement : Prop := ∀ (rs : ℂ_[q] → Fb q) (φ : TateAlgebra₂ q) (p : (Fb q)[X]) (d : Fb q), IsResidueMapComplexPadic rs → IsRed rs φ p →
  p.eval d = 0 → p ≠ 0 → ∃ a : ClosedUnitDisc q, rs a.1 = d ∧ evT φ a = 0
def RootStatement : Prop := ∀ (d : ℕ) (ζ : ℂ_[q]) (M : TateAlgebra₂ q), 1 ≤ d → IsPrimitiveRoot ζ q → ‖M‖ ≤ 1 →
  ∃ M' : TateAlgebra₂ q, ‖M' - M‖ < 1 ∧ (1 + (ζ - 1) ^ q • M') ^ d = 1 + ((d : ℂ_[q]) * (ζ - 1) ^ q) • M
def Pts {q : ℕ} [Fact q.Prime] (ζ : ℂ_[q]) (M : TateAlgebra₂ q) : Set (ClosedUnitDisc q × ℂ_[q]) :=
  {x | (1 + (ζ - 1) * x.2) ^ q = 1 + (ζ - 1) ^ q * evT M x.1}
def ArtinSchreierAffinoid : Prop := q ≠ 2 → ∀ (rs : ℂ_[q] → Fb q) (A : ASC q) (ζ : ℂ_[q]) (M : TateAlgebra₂ q), IsResidueMapComplexPadic rs → IsPrimitiveRoot ζ q →
  ‖M - sT q ^ 2‖ < 1 →
  (∀ x ∈ Pts ζ M, ‖x.2‖ ≤ 1 ∧ rs x.2 ^ q - rs x.2 = rs x.1.1 ^ 2) ∧
  (∀ (a : ClosedUnitDisc q) (d : Fb q), d ^ q - d = rs a.1 ^ 2 → ∃! b : ℂ_[q], (a, b) ∈ Pts ζ M ∧ rs b = d) ∧
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ_[q] L) (θ : TateAlgebra₂ q →ₐ[ℂ_[q]] L) (η : L)
    (V : ClosedUnitDisc q × ℂ_[q] → ValuationSubring L) (o : ClosedUnitDisc q × ℂ_[q] → L → ℤ), Function.Injective θ ∧
    (1 + (ζ - 1) • η) ^ q = 1 + (ζ - 1) ^ q • θ M ∧
    (∀ x ∈ Pts ζ M, (∀ c : ℂ_[q], algebraMap ℂ_[q] L c ∈ V x) ∧
      (∀ φ : TateAlgebra₂ q, (V x).valuation (θ φ - algebraMap ℂ_[q] L (evT φ x.1)) < 1) ∧
      (V x).valuation (η - algebraMap ℂ_[q] L x.2) < 1 ∧
      ∀ h : L, h ≠ 0 → (V x).valuation h = (V x).valuation (θ (sT q) - algebraMap ℂ_[q] L x.1.1) ^ o x h) ∧
    ∀ h : L, h ≠ 0 → {x : ClosedUnitDisc q × ℂ_[q] | x ∈ Pts ζ M ∧ o x h ≠ 0}.Finite ∧ ∃ hb : A.C.F, hb ≠ 0 ∧
      ∀ (W : Place (Fb q) A.C.F) (a b : Fb q), A.IsPlaceAtPoint₂ W a b →
        ord W hb = ∑ᶠ x ∈ {x : ClosedUnitDisc q × ℂ_[q] | x ∈ Pts ζ M ∧ rs x.1.1 = a ∧ rs x.2 = b}, o x h
def CurveStatement : Prop := q ≠ 2 → Nonempty (ASC q) ∧ ∀ A : ASC q,
  (∀ W : Place (Fb q) A.C.F, W ≠ A.inf ↔ ∃ a b : Fb q, A.IsPlaceAtPoint₂ W a b) ∧
  (∀ (W : Place (Fb q) A.C.F) (a b : Fb q), A.IsPlaceAtPoint₂ W a b → b ^ q - b = a ^ 2 ∧ IsUnif W (A.s - algebraMap (Fb q) A.C.F a) ∧
    ∀ a' b' : Fb q, A.IsPlaceAtPoint₂ W a' b' → a' = a ∧ b' = b) ∧
  (∀ a b : Fb q, b ^ q - b = a ^ 2 → ∃! W : Place (Fb q) A.C.F, A.IsPlaceAtPoint₂ W a b) ∧
  (∀ p : Fin q → (Fb q)[X], ∑ i : Fin q, aeval A.s (p i) * A.e ^ (i : ℕ) = 0 → p = 0) ∧
  (∀ c : Fb q, c ^ q = c → ∃ ν : RingAut A.C.F, Semi (X := A.C) (Y := A.C) id ν ∧ ν A.s = A.s ∧
    ν A.e = A.e + algebraMap (Fb q) A.C.F c) ∧
  ∀ n : ℕ, 1 ≤ n → ∃ π : RingAut A.C.F, IsFr A.C n π ∧ π A.s = A.s ∧ π A.e = A.e
def ArtinSchreierTateModule : Prop := q ≠ 2 → ∀ (A : ASC q) (l : ℕ) [Fact l.Prime], l ≠ q →
  FiniteDimensional ℚ_[l] (RationalTateModule l (J A.C)) ∧ q - 1 ≤ Module.finrank ℚ_[l] (RationalTateModule l (J A.C)) ∧
  ∀ (c : Fb q) (ν : RingAut A.C.F), c ≠ 0 → Semi (X := A.C) (Y := A.C) id ν → ν A.s = A.s →
    ν A.e = A.e + algebraMap (Fb q) A.C.F c → ∀ u : RationalTateModule l (J A.C), rationalTateModuleAction l ν u = u → u = 0
end Tate

def RationalTraceCharpolyCyclotomic : Prop := ∀ (F V : Type) [Field F] [CharZero F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) (N : ℕ), 1 ≤ N → aeval T (cyclotomic N F) = 0 →
  (∀ n : ℕ, ∃ t : ℚ, LinearMap.trace F V (T ^ n) = t) → ∃ a : ℕ, T.charpoly = cyclotomic N F ^ a
def CyclicUnramifiedCovers : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (X : Cv K) (N : ℕ) (x : J X) (f : X.F) (ω : K), (N : K) ≠ 0 →
  (addOrderOf x = N → (∃ E : Dv K X.F, Rep x E ∧ IsDiv X f (N • E)) → IsPrimitiveRoot ω N → Nonempty (Cy X N x f ω)) ∧
  ∀ c : Cy X N x f ω, Module.finrank c.i.fieldRange c.Y.F = N ∧ Semi (X := c.Y) (Y := c.Y) id c.σ ∧ orderOf c.σ = N ∧
    (∀ p : Fin N → X.F, ∑ n : Fin N, c.i (p n) * c.y ^ (n : ℕ) = 0 → p = 0) ∧
    (∀ z : c.Y.F, ∃ p : Fin N → X.F, z = ∑ n : Fin N, c.i (p n) * c.y ^ (n : ℕ)) ∧
    (∀ (P : Place K c.Y.F) (V : Place K X.F) (t : X.F), P.1.comap c.i.toRingHom = V.1 → IsUnif V t → IsUnif P (c.i t)) ∧
    (∀ g : ℤ, IsRiemannGenus K X.F g → IsRiemannGenus K c.Y.F (N * (g - 1) + 1)) ∧
    (∀ (τ : K ≃+* K) (σ₀ : RingAut X.F) (h : X.F), Semi (X := X) (Y := X) τ σ₀ → σ₀ f = f * h ^ N →
      ∃ s : RingAut c.Y.F, c.Lift σ₀ h s ∧ Semi (X := c.Y) (Y := c.Y) τ s ∧ (τ ω = ω → s * c.σ = c.σ * s)) ∧
    ∀ d n : ℕ, N = d * n → ∃ (c' : Cy X n (d • x) f (ω ^ d)) (b : c'.Y.F →ₐ[K] c.Y.F),
      ∀ z : c.Y.F, (c.σ ^ n) z = z ↔ z ∈ Set.range b
def WildDiscStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (q : ℕ) [Fact q.Prime] (j : Kb k →+* Qb q)
    (X : Cv (Kb k)) (N : ℕ) (x : J X) (f : X.F) (ω ζ ξ : Kb k) (c : Cy X N x f ω) (w : WildClosedDisc (j := j) N ζ f)
    (rs : ℂ_[q] → Fb q) (A : ASC q), q ≠ 2 → q ∣ N → N ≠ 0 → IsPrimitiveRoot ζ q → ξ ^ N = 1 → IsResidueMapComplexPadic rs →
  ∃ red : Place (Kb k) c.Y.F → Place (Fb q) A.C.F, w.IsSheetReduction c.i c.y ξ rs A red ∧ Aff (w.CoverSheet c.i c.y ξ) red A.inf
def ClassReductionEquivariant : Prop := ∀ (K κ : Type) [Field K] [IsAlgClosed K] [Field κ] [IsAlgClosed κ] (Y : Cv K) (C : Cv κ)
    (inf : Place κ C.F) (A : Set (Place K Y.F)) (red : Place K Y.F → Place κ C.F), Aff A red inf →
  (∃! ρ : J Y →+ J C, IsClassReduction A red inf ρ) ∧
  ∀ (A' : Set (Place K Y.F)) (red' : Place K Y.F → Place κ C.F) (ρ ρ' : J Y →+ J C) (τ : K ≃+* K) (τ' : κ ≃+* κ)
    (σ : RingAut Y.F) (π : RingAut C.F), IsClassReduction A red inf ρ → IsClassReduction A' red' inf ρ' → Semi (X := Y) (Y := Y) τ σ →
    Semi (X := C) (Y := C) τ' π → Tr π inf inf → Mov σ π A A' red red' → ρ'.comp (aJ σ) = (aJ π).comp ρ
def TateModuleOntoOfTorsionOnto : Prop := ∀ (l : ℕ) [Fact l.Prime] (A ι : Type) [AddCommGroup A] [Fintype ι] (B : ι → Type)
    [∀ a : ι, AddCommGroup (B a)] (ρ : ∀ a : ι, A →+ B a), {x : A | l • x = 0}.Finite →
  (∀ (n : ℕ) (y : ∀ a : ι, B a), (∀ a : ι, l ^ n • y a = 0) → ∃ (n' : ℕ) (x : A), l ^ n' • x = 0 ∧ ∀ a : ι, ρ a x = y a) →
  ∀ v : ∀ a : ι, RationalTateModule l (B a), ∃ u : RationalTateModule l A, ∀ a : ι, RationalTateModuleMap l (ρ a) u = v a
def GaloisTheoryStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (q : ℕ) [Fact q.Prime] (j : Kb k →+* Qb q)
    (Γ : Subgroup (AbsGaloisGroup₂ k)), IsOpen (Γ : Set (AbsGaloisGroup₂ k)) →
  (∃ γ ∈ Γ, ∃ n : ℕ, 1 ≤ n ∧ Dec j γ ∧ ∀ c : Kb k, ‖j c‖ ≤ 1 → ‖j (γ c - c ^ q ^ n)‖ < 1) ∧
  ∃ γ ∈ Γ, Dec j γ ∧ (∀ c : Kb k, ‖j c‖ ≤ 1 → ‖j (γ c - c)‖ < 1) ∧
    cyclotomicCharacter (Kb k) q (γ : Kb k ≃ₐ[k] Kb k).toRingEquiv ≠ 1
def AffinoidReductionSurjective₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (q l : ℕ) [Fact q.Prime] [Fact l.Prime] (j : Kb k →+* Qb q)
    (Y : Cv (Kb k)) (C : Cv (Fb q)) (inf : Place (Fb q) C.F) (ι : Type) [Fintype ι] (A : ι → Set (Place (Kb k) Y.F))
    (red : ι → Place (Kb k) Y.F → Place (Fb q) C.F) (ρ : ι → J Y →+ J C), l ≠ q →
  (∀ a : ι, Aff (A a) (red a) inf ∧ IsClassReduction (A a) (red a) inf (ρ a)) → (∀ a b : ι, a ≠ b → Disjoint (A a) (A b)) →
  (∃ (T : Finset Y.F), ∀ (τ : Kb k ≃+* Kb k) (σ : RingAut Y.F) (n : ℕ), 1 ≤ n → Semi (X := Y) (Y := Y) τ σ → Dec j τ →
    (∀ t ∈ T, σ t = t) → (∀ c : Kb k, ‖j c‖ ≤ 1 → ‖j (τ c - c ^ q ^ n)‖ < 1) →
    ∃ π : RingAut C.F, IsFr C n π ∧ Tr π inf inf ∧ ∀ a : ι, Mov σ π (A a) (A a) (red a) (red a)) →
  ∀ v : ι → RationalTateModule l (J C), ∃ u : RationalTateModule l (J Y), ∀ a : ι, RationalTateModuleMap l (ρ a) u = v a
def WeightZeroOneDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (q l : ℕ) [Fact q.Prime] [Fact l.Prime] (j : Kb k →+* Qb q)
    (X : Cv (Kb k)) (g m r : ℕ) (x : J X) (f : X.F) (ω ζ : Kb k) (c : Cy X (q ^ m * r) x f ω)
    (w : Fin (2 * g - 2) → WildClosedDisc (j := j) (q ^ m * r) ζ f) (P : Type) (γ : P → El X j (q ^ m * r) f)
    (s : P → RingAut c.Y.F) (a : Fin (2 * g - 2) → P → ℕ),
  q ≠ 2 → l ≠ q → 1 ≤ m → r.Prime → 3 ≤ r → r ≠ q → 2 ≤ g → IsRiemannGenus (Kb k) X.F g → IsPrimitiveRoot ζ q → Dsj w →
  (∀ t : P, c.Lift (γ t).σ (γ t).h (s t)) → (∀ (i : Fin (2 * g - 2)) (t : P), (γ t).PreservesDiscWithCharacter (w i) (ω ^ a i t)) →
  ∃ W : Fin (2 * g - 2) → Submodule ℚ_[l] (RationalTateModule l (J c.Y)), Spl l (q ^ m * r) c.σ s a W
def Prj (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {Y : Cv K} (N : ℕ) (σ : RingAut Y.F) {ι : Type}
    (W : ι → Submodule ℚ_[l] (RationalTateModule l (J Y))) (n : ℕ) (e : ι → J Y →+ J Y) : Prop := n ≠ 0 ∧ ∀ i : ι, Cor Y Y (e i) (e i) ∧
  (∀ u ∈ W i, RationalTateModuleMap l (e i) u = n • u) ∧ (∀ i' : ι, i' ≠ i → ∀ u ∈ W i', RationalTateModuleMap l (e i) u = 0) ∧
  ∀ u : RationalTateModule l (J Y), RationalTateModuleMap l (e i) (aeval (rationalTateModuleAction l σ) (cyclotomic N ℚ_[l]) u) = 0
def UnmatchedProjectorsAreCorrespondences : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (l : ℕ) [Fact l.Prime] (Y Y' : Cv K) (N : ℕ)
    (σ : RingAut Y.F) (σ' : RingAut Y'.F) (ι ι' P : Type) [Fintype ι] [Fintype ι'] (τ : P → K ≃+* K)
    (s : P → RingAut Y.F) (s' : P → RingAut Y'.F) (a : ι → P → ℕ) (a' : ι' → P → ℕ)
    (W : ι → Submodule ℚ_[l] (RationalTateModule l (J Y))) (W' : ι' → Submodule ℚ_[l] (RationalTateModule l (J Y'))) (φ : J Y →+ J Y') (ψ : J Y' →+ J Y),
  1 ≤ N → σ ^ N = 1 → σ' ^ N = 1 → Semi (X := Y) (Y := Y) id σ → Semi (X := Y') (Y := Y') id σ' →
  (∀ t : P, Semi (X := Y) (Y := Y) (τ t) (s t) ∧ Semi (X := Y') (Y := Y') (τ t) (s' t) ∧
    cyclotomicCharacter K l (τ t) = 1 ∧ s t * σ = σ * s t ∧ s' t * σ' = σ' * s' t) →
  Spl l N σ s a W → Spl l N σ' s' a' W' → Cor Y Y' φ ψ → Function.Bijective (RationalTateModuleMap l φ) →
  φ.comp (aJ σ) = (aJ σ').comp φ → (∀ i i' : ι, i ≠ i' → ∃ t : P, ¬ a i t ≡ a i' t [MOD N]) →
  (∀ (i i' : ι) (n n' : ι'), i ≠ i' → ∃ t : P, ¬ a i t + a' n' t ≡ a i' t + a' n t [MOD N]) →
  ∃ (n : ℕ) (e : ι → J Y →+ J Y), Prj l N σ W n e
def PosPRankProjectorNotCorrespondence : Prop := ∀ (k : Type) [Field k] [NumberField k] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (j : Kb k →+* Qb p)
    (Y : Cv (Kb k)) (Yb : Cv (Fb p)) (R : RankOneReductionValuation Y Yb) (N : ℕ) (σ : RingAut Y.F) (σb : RingAut Yb.F) (ι P : Type) [Fintype ι]
    (s : P → RingAut Y.F) (a : ι → P → ℕ) (W : ι → Submodule ℚ_[l] (RationalTateModule l (J Y))) (n : ℕ) (e : ι → J Y →+ J Y) (y : J Yb),
  ¬ p ∣ N → (∃ b : ℕ, (p : ZMod N) ^ b = -1) → σ ^ N = 1 → Semi (X := Y) (Y := Y) id σ → R.Good → R.Reg → R.Nrm j →
  R.Eqv σ σb → y ≠ 0 → p • y = 0 → aeval (show AddMonoid.End (J Yb) from aJ σb) (cyclotomic N ℤ) y = 0 →
  Spl l N σ s a W → ¬ Prj l N σ W n e
def OrderStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g N : ℕ) (x : J X) (f : X.F) (ω : Fb p)
    (c : Cy X N x f ω), ¬ p ∣ N → 2 ≤ g → IsRiemannGenus (Fb p) X.F g → (∀ n : ℕ, n.Coprime N → ¬ DivisorClassCondition p X (n • x)) →
  ∃ y : J c.Y, y ≠ 0 ∧ p • y = 0 ∧ aeval (show AddMonoid.End (J c.Y) from aJ c.σ) (cyclotomic N ℤ) y = 0
def PlaceReductionUnique : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (p : ℕ) [Fact p.Prime] (X : Cv K)
    (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y) (red : Place K X.F → Place (Fb p) Y.F) (ρ : J X →+ J Y),
  R.Good → R.Red red → IsReductionOfDivisorClasses red ρ →
  (∀ f : X.F, f ≠ 0 → ∃ (c : K) (h : algebraMap K X.F c * f ∈ R.O), R.r ⟨_, h⟩ ≠ 0) ∧ Function.Surjective red ∧
  (∀ red' : Place K X.F → Place (Fb p) Y.F, R.Red red' → red' = red) ∧
  (∀ n : ℕ, 1 ≤ n → Set.SurjOn ρ (Tor X n) (Tor Y n) ∧ (¬ p ∣ n → Set.InjOn ρ (Tor X n))) ∧
  ∀ (τ : K ≃+* K) (σ : RingAut X.F) (σb : RingAut Y.F), Semi (X := X) (Y := X) τ σ → R.Eqv σ σb →
    (∃ τ' : Fb p ≃+* Fb p, Semi (X := Y) (Y := Y) τ' σb ∧ (τ = RingEquiv.refl K → τ' = RingEquiv.refl (Fb p))) ∧
    (∀ P P' : Place K X.F, Tr σ P P' → Tr σb (red P) (red P')) ∧ ρ.comp (aJ σ) = (aJ σb).comp ρ
def CyclicCoverGoodReduction : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (p : ℕ) [Fact p.Prime] (X : Cv K)
    (Xb : Cv (Fb p)) (R : RankOneReductionValuation X Xb) (red : Place K X.F → Place (Fb p) Xb.F) (ρ : J X →+ J Xb) (N : ℕ) (x : J X) (f : X.F)
    (ω : K) (c : Cy X N x f ω), R.Good → R.Reg → R.Red red → IsReductionOfDivisorClasses red ρ → ¬ p ∣ N →
  ∃ (fb : Xb.F) (ωb : Fb p) (cb : Cy Xb N (ρ x) fb ωb) (R' : RankOneReductionValuation c.Y cb.Y), R'.Good ∧ R'.Reg ∧
    R.ReductionLiesOver R' c.i.toRingHom cb.i.toRingHom ∧ R'.Eqv c.σ cb.σ
def ResidueClassGivesDisc : Prop := ∀ (k : Type) [Field k] [NumberField k] (q : ℕ) [Fact q.Prime] [Algebra (Kb k) ℂ_[q]]
    (j : Kb k →+* Qb q) (G : Type) [Group G] [Fintype G] (S : CurveWithActionReduction (Kb k) q G) (g N : ℕ) (v : G → ℤ)
    (R : GoodReductionLogForms.GoodReductionData₂ S.XC S.Y) (W : Place (Fb q) S.Y.F) (u : S.X.F),
  (∀ c : Kb k, algebraMap (Kb k) ℂ_[q] c = jc j c) → S.Ok j g v N → Cmp S R → R.IsDiscCoordinate W (S.ι u) →
  ∃ D : OpenDiscChart S.X j, D.u = u ∧ (∀ (a : Kb k) (Q : Place ℂ_[q] S.XC.F), ‖j a‖ < 1 → R.red Q = W → Val Q (S.ι u) (jc j a) →
      Q.1.comap S.ι = (D.pl a).1 ∧ ∀ h : S.X.F, ord Q (S.ι h) = ord (D.pl a) h) ∧
    ∀ (Q : Place ℂ_[q] S.XC.F) (h : S.X.F), R.red Q = W → ord Q (S.ι h) ≠ 0 → ∃ a : Kb k, Val Q (S.ι u) (jc j a)
def AuxiliaryPrimeExists : Prop := ∀ (q p B : ℕ), q.Prime → p.Prime → q % 4 = 3 → orderOf (p : ZMod (q ^ 2)) = q * (q - 1) →
  ∃ r : ℕ, r.Prime ∧ B < r ∧ ∀ m : ℕ, ∃ b : ℕ, (p : ZMod (q ^ m * r)) ^ b = -1
def FewClassesWithMultipleOnTheta : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (p q : ℕ) [Fact p.Prime] (X : Cv K)
    (Xb : Cv (Fb p)) (R : RankOneReductionValuation X Xb) (red : Place K X.F → Place (Fb p) Xb.F) (ρ : J X →+ J Xb) (g : ℕ) (G : Type) [Group G]
    [Fintype G] (a : G →* RingAut X.F) (u : G → ℤ) (N : ℕ), q.Prime → p ≠ q → ¬ q ∣ N → 2 ≤ g → IsRiemannGenus K X.F g →
  R.Good → R.Reg → R.Red red → IsReductionOfDivisorClasses red ρ → Idem u N →
  (∀ (s : G) (c : RatFunc K), a s (algebraMap (RatFunc K) X.F c) = algebraMap (RatFunc K) X.F c) →
  ∃ B : ℕ, ∀ r : ℕ, r.Prime → B < r → ∃ (L : J X) (c : ℕ), addOrderOf L = r ∧ ∀ m : ℕ,
    {x : J X | x ∈ Tor X (q ^ m) ∧ uJ a u x = N • x ∧ ∃ n : ℕ, n.Coprime (q ^ m * r) ∧ DivisorClassCondition p Xb (n • ρ (x + L))}.ncard * q ^ m ≤
      c * {x : J X | x ∈ Tor X (q ^ m) ∧ uJ a u x = N • x}.ncard
def MeasurePigeonhole : Prop := ∀ (V : Type) [MeasurableSpace V] (μ : Measure V) (B : Set V) (ι : Type) [Fintype ι]
    (E : ι → ℕ → Set V) (Z : ℕ → Set V), μ B ≠ 0 → (∀ᶠ m in Filter.atTop, B ⊆ Z m ∪ ⋃ i : ι, E i m) →
  Filter.Tendsto (fun m : ℕ => μ (Z m)) Filter.atTop (nhds 0) →
  ∃ (i : ι) (c : ENNReal), c ≠ 0 ∧ ∃ᶠ m in Filter.atTop, c ≤ μ (E i m)
def CharactersMatch : Prop := ∀ (k : Type) [Field k] [NumberField k] (l q p : ℕ) [Fact l.Prime] [Fact q.Prime] [Fact p.Prime]
    (j : Kb k →+* Qb q) (jp : Kb k →+* Qb p) (X X' : Cv (Kb k)) (g m r : ℕ) (x : J X) (x' : J X') (f : X.F) (f' : X'.F)
    (ζ : Kb k) (w : Fin (2 * g - 2) → WildClosedDisc (j := j) (q ^ m * r) ζ f) (w' : Fin (2 * g - 2) → WildClosedDisc (j := j) (q ^ m * r) ζ f')
    (P : Type) (γ : P → El X j (q ^ m * r) f) (γ' : P → El X' j (q ^ m * r) f') (δ δ' : Fin (2 * g - 2) → P → Kb k)
    (Xb : Cv (Fb p)) (R : RankOneReductionValuation X Xb) (red : Place (Kb k) X.F → Place (Fb p) Xb.F) (ρ : J X →+ J Xb),
  q ≠ 2 → l ≠ q → p ≠ q → p ≠ r → 1 ≤ m → r.Prime → 3 ≤ r → r ≠ q → 2 ≤ g → IsRiemannGenus (Kb k) X.F g → IsRiemannGenus (Kb k) X'.F g →
  addOrderOf x = q ^ m * r → addOrderOf x' = q ^ m * r →
  (∃ E : Dv (Kb k) X.F, Rep x E ∧ IsDiv X f ((q ^ m * r) • E)) →
  (∃ E : Dv (Kb k) X'.F, Rep x' E ∧ IsDiv X' f' ((q ^ m * r) • E)) → CyclicCoversIsogenous l x x' → IsPrimitiveRoot ζ q → Dsj w → Dsj w' →
  (∀ t : P, (γ' t).τK = (γ t).τK ∧ ∀ i : Fin (2 * g - 2), (γ t).PreservesDiscWithCharacter (w i) (δ i t) ∧ (γ' t).PreservesDiscWithCharacter (w' i) (δ' i t)) →
  (∃ b : ℕ, (p : ZMod (q ^ m * r)) ^ b = -1) → R.Good → R.Reg → R.Nrm jp → R.Red red → IsReductionOfDivisorClasses red ρ →
  (∀ n : ℕ, n.Coprime (q ^ m * r) → ¬ DivisorClassCondition p Xb (n • ρ x)) →
  (∀ i i' : Fin (2 * g - 2), i ≠ i' → ∃ t : P, δ i t ≠ δ i' t) →
  ∃ i i' n n' : Fin (2 * g - 2), i ≠ i' ∧ n ≠ n' ∧ ∀ t : P, δ i t * δ' n' t = δ i' t * δ' n t
def KummerCharactersMatchAtZeros : Prop := ∀ (k : Type) [Field k] [NumberField k] (l q p : ℕ) [Fact l.Prime] [Fact q.Prime] [Fact p.Prime]
    [Algebra (Kb k) ℂ_[q]] (j : Kb k →+* Qb q) (jp : Kb k →+* Qb p) (G : Type) [Group G] [Fintype G]
    (S S' : CurveWithActionReduction (Kb k) q G) (g N : ℕ) (v : G → ℤ) (R : GoodReductionLogForms.GoodReductionData₂ S.XC S.Y) (R' : GoodReductionLogForms.GoodReductionData₂ S'.XC S'.Y) (δ : ℝ),
  (∀ c : Kb k, algebraMap (Kb k) ℂ_[q] c = algebraMap (Qb q) ℂ_[q] (j c)) → q ≠ 2 → l ≠ q → p ≠ q → 2 ≤ g → 0 < δ →
  S.Ok j g v N → S'.Ok j g v N → Cmp S R → Cmp S' R' → ∃ m₀ : ℕ, ∀ (m r : ℕ) (ζ : Kb k) (x L : J S.X) (x' L' : J S'.X)
    (d : SimpleZerosData S R (2 * g - 2) m ζ δ x) (d' : SimpleZerosData S' R' (2 * g - 2) m ζ δ x') (P : Type) (τK : P → Kb k ≃+* Kb k)
    (τ : P → ℂ_[q] ≃+* ℂ_[q]) (σ : P → RingAut S.X.F) (σC : P → RingAut S.XC.F) (σ' : P → RingAut S'.X.F)
    (σC' : P → RingAut S'.XC.F) (Xb : Cv (Fb p)) (Rp : RankOneReductionValuation S.X Xb) (red : Place (Kb k) S.X.F → Place (Fb p) Xb.F)
    (ρ : J S.X →+ J Xb),
  m₀ ≤ m → r.Prime → 3 ≤ r → r ≠ q → r ≠ p → IsPrimitiveRoot ζ q → addOrderOf x = q ^ m → addOrderOf x' = q ^ m →
  addOrderOf L = r → addOrderOf L' = r → (∀ n : ℕ, CyclicCoversIsogenous l (n • (x + L)) (n • (x' + L'))) →
  (∀ t : P, (∀ c : Kb k, τ t (algebraMap (Kb k) ℂ_[q] c) = algebraMap (Kb k) ℂ_[q] (τK t c)) ∧
    (∀ c : ℂ_[q], ‖c‖ ≤ 1 → ‖τ t c - c‖ < 1) ∧ (∀ ξ : Kb k, ξ ^ q ^ m = 1 → τK t ξ = ξ) ∧
    d.Fix L (τK t) (τ t) (σ t) (σC t) ∧ d'.Fix L' (τK t) (τ t) (σ' t) (σC' t)) →
  (∃ b : ℕ, (p : ZMod (q ^ m * r)) ^ b = -1) → Rp.Good → Rp.Reg → Rp.Nrm jp → Rp.Red red → IsReductionOfDivisorClasses red ρ →
  (∀ n : ℕ, n.Coprime (q ^ m * r) → ¬ DivisorClassCondition p Xb (n • ρ (x + L))) →
  (∀ i i' : Fin (2 * g - 2), i ≠ i' → ∃ t : P,
    ¬ GoodReductionLogForms.Kap (q ^ m) (τ t) (σC t) (d.φ.at ((q : ℚ_[q]) ^ m)⁻¹) (d.Z i) (d.Z i') 1) →
  ∃ i i' n n' : Fin (2 * g - 2), i ≠ i' ∧ n ≠ n' ∧ ∀ t : P, ∃ κ : ℂ_[q],
    GoodReductionLogForms.Kap (q ^ m) (τ t) (σC t) (d.φ.at ((q : ℚ_[q]) ^ m)⁻¹) (d.Z i) (d.Z i') κ ∧
    GoodReductionLogForms.Kap (q ^ m) (τ t) (σC' t) (d'.φ.at ((q : ℚ_[q]) ^ m)⁻¹) (d'.Z n) (d'.Z n') κ
structure GoodReductionFacts : Prop where
  ext : ∀ (q : ℕ) [Fact q.Prime] (X : Cv ℂ_[q]), GoodReductionLogForms.ExtensionStatement X
  tay : ∀ (q : ℕ) [Fact q.Prime] (X : Cv ℂ_[q]), GoodReductionLogForms.PlaceTaylorExpansions X
  kap : ∀ (q : ℕ) [Fact q.Prime] (X : Cv ℂ_[q]), GoodReductionLogForms.KummerCocycleProperties X
  gr : ∀ (q : ℕ) [Fact q.Prime] (X : Cv ℂ_[q]) (Y : Cv (Fb q)) (R : GoodReductionLogForms.GoodReductionData₂ X Y), GoodReductionLogForms.ValueGroupAndPlaceReductionOnto R ∧ GoodReductionLogForms.ReductionEquivariant R ∧
    GoodReductionLogForms.DiscStatement R ∧ GoodReductionLogForms.ResidueDiscExpansions R ∧ GoodReductionLogForms.FormNormRegularApproximation R ∧ GoodReductionLogForms.LogDerivValuesNearSimpleZero R q
def WildCyclicCoverStatement : Prop := Inputs → KummerCharactersMatchAtZeros ∧ FewClassesWithMultipleOnTheta ∧ PlaceReductionUnique ∧ CurvePicardCorrespondences.CyclicUnramifiedCoverGoodReduction

end
end AbsoluteGrothendieck.WildCyclicCovers
