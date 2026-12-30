import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
abbrev Pl (k : Type) [Field k] [NumberField k] := AdelicSymplecticBasics.Pl k
section places
variable {k k' : Fld} [NumberField k] [NumberField k']
def below (f : k →+* k') (w : Pl k') : Pl k := Classical.epsilon fun v =>
  ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal
abbrev und (h : k ≤ k') (w : Pl k') : Pl k := below (incl h) w
def fd (h : k ≤ k') (w : Pl k') : ℕ := Nat.log (Ideal.absNorm (und h w).asIdeal) (Ideal.absNorm w.asIdeal)
def SplitIn (h : k ≤ k') (v : Pl k) : Prop := {w | und h w = v}.ncard = k.relfinrank k'
def UnrIn (h : k ≤ k') (v : Pl k) : Prop := ∑ᶠ w ∈ {w | und h w = v}, fd h w = k.relfinrank k'
def ovr (S : Set (Pl k)) : Set (Ideal Zb) := {P | P.IsMaximal ∧ ∃ v ∈ S, P.under (𝓞 k) = v.asIdeal}
def cv [IsCMField k] (v : Pl k) : Pl k := below (IsCMField.complexConj k).toRingEquiv.toRingHom v
def Split [IsCMField k] (v : Pl k) : Prop := cv v ≠ v
def IsUnramifiedCMField (k : Fld) [NumberField k] [IsCMField k] : Prop := ∀ v : Pl k,
  Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield k)) v.asIdeal
abbrev ψv (v : Pl k) := psi (ptV k v)
end places
section forms
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
def CF (k : Fld) [NumberField k] : Type := {p : Σ n : ℕ, Cusp k (Fin n) // 0 < p.1}
abbrev CF.rk (π : CF k) : ℕ := π.1.1
abbrev CF.f (π : CF k) : Cusp k (Fin π.rk) := π.1.2
abbrev cf (π : Cusp k (Fin n)) (h : 0 < n) : CF k := ⟨⟨n, π⟩, h⟩
abbrev Isob (k : Fld) [NumberField k] : Type := Multiset (CF k)
def rank (A : Isob k) : ℕ := (A.map CF.rk).sum
def Unit (A : Isob k) : Prop := ∀ π ∈ A, π.f.Unitary
def twI (χ : Hecke k) (A : Isob k) : Isob k := A.map fun π => cf (π.f.tw χ) π.2
def dualI (A : Isob k) : Isob k := A.map fun π => cf π.f.dual π.2
def sat {v : Pl k} (ρ : Rp (GLv (Fin n) v)) : Multiset ℂ := Classical.epsilon fun t => ∃ α, HeckeM ρ α ∧ t = ms α
def SphI (A : Isob k) (v : Pl k) : Prop := ∀ π ∈ A, (π.f.loc v).Sph
def satI (A : Isob k) (v : Pl k) : Multiset ℂ := A.bind fun π => sat (π.f.loc v)
abbrev localComponentClass (π : Cusp k (Fin n)) (v : Pl k) : Cl (ptV k v) := cl (x := ptV k v) (π.loc v)
def isobaricSupport (A : Isob k) (v : Pl k) : Multiset (Cl (ptV k v)) := A.bind fun π => supp (localComponentClass π.f v)
def tens (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
def IsWeakTensorProduct₂ (A B C : Isob k) : Prop := ∀ᶠ v in cofinite, satI C v = tens (satI A v) (satI B v)
def WBC (h : k ≤ k') (A : Isob k) (A' : Isob k') : Prop := ∀ᶠ w in cofinite, satI A' w = (satI A (und h w)).map (· ^ fd h w)
def eulerPolynomial₂ (s : Multiset ℂ) : Polynomial ℂ := (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod
def IsWeakAutomorphicInduction (h : k ≤ k') (A' : Isob k') (A : Isob k) : Prop := ∀ᶠ v in cofinite,
  eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w))
end forms
section conv
variable {k : Fld} [NumberField k] [IsCMField k] {n N : ℕ}
structure Types (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) where
  S1 : Finset (Pl k)
  ne : S1.Nonempty
  sp : ∀ w ∈ S1, cv w ∉ S1
  τ0 : ∀ w : Pl k, Cl (ptV k w)
  cu : ∀ w ∈ S1, Cu (τ0 w) ∧ dm (τ0 w) = N
def Types.S (T : Types k N) : Finset (Pl k) := T.S1 ∪ T.S1.image cv
structure ArithProgressionWeights (k : Fld) where
  c : (k →+* ℂ) → ℤ
  st : (k →+* ℂ) → ℕ
  c_conj : ∀ φ, c (ComplexEmbedding.conjugate φ) = -c φ
  st_conj : ∀ φ, st (ComplexEmbedding.conjugate φ) = st φ
def ArithProgressionWeights.a (l : ArithProgressionWeights k) (n : ℕ) (φ : k →+* ℂ) (i : Fin (2 * n + 1)) : ℤ := l.c φ + ((l.st φ : ℤ) - 1) * ((n : ℤ) - i)
def TwZ (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (τ : Cusp k (Fin (2 * n + 1))) (z : Pl k → ℂ) : Prop :=
  τ.Unitary ∧ τ.cj (IsCMField.complexConj k).toRingEquiv = τ.dual ∧ τ.Wt (l.a n) ∧
  ∀ w ∈ T.S1, localComponentClass τ w = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ (z w)) (T.τ0 w)
def Tw (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (τ : Cusp k (Fin (2 * n + 1))) : Prop := ∃ z, TwZ T l τ z
structure Datum (S : Finset (Pl k)) (n : ℕ) (b0 : ℝ) where
  fam : ∀ v : SymplecticTransfer.Pf k S, SymplecticTransfer.Fam n v.1
  z : ∀ v, Fin (fam v).β.r → ℂ
  lang : ∀ v, Antitone fun i => (z v i).re
  bd : ∀ v i, |(z v i).re| ≤ b0
  unr : ∀ᶠ v in cofinite, (fam v).Unr
variable {S : Finset (Pl k)} {b0 : ℝ}
def Datum.P (φ : Datum S n b0) : UnitaryConverseTheorem.LocalFunctionSpaces S n := fun v => (φ.fam v).FamilyWhittakerModel (ψv v.1) (φ.z v)
def Datum.HasRankinSelbergLocalFactors (φ : Datum S n b0) (τ : Cusp k (Fin N)) (P Pd : ∀ v, Fin (φ.fam v).β.r → Polynomial ℂ)
    (ε : ∀ v, Fin (φ.fam v).β.r → ℂ → ℂ) : Prop :=
  ∀ v i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (v := v.1) (τ.loc v.1) (reindexToFin (AutomorphicComparison.squareIntegrableRep ((φ.fam v).δ i))) (ψv v.1) (P v i) (Pd v i) (ε v i)
def Datum.IsFunctionalEquationContinuation (φ : Datum S n b0) (τ : Cusp k (Fin N)) (g E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧
  ∀ P Pd ε, φ.HasRankinSelbergLocalFactors τ P Pd ε → ∀ s : ℂ, b0 + 2 ≤ s.re → ∃ d,
    HasProd (fun v => (∏ i, evq v.1 (P v i) (s + φ.z v i))⁻¹) (E s) ∧
    HasProd (fun v => (∏ i, evq v.1 (Pd v i) (s - φ.z v i))⁻¹) d ∧
    E (1 - s) = g s * (∏ᶠ v, ∏ i, ε v i (1 - s + φ.z v i)) * d
def Nice (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {n' : ℕ} (φ : Datum T.S n' b0) : Prop := ∃ (g : ℂ → ℂ) (κ : Pl k → ℤ),
  ∀ τ z, TwZ T l τ z → ∃ E, φ.IsFunctionalEquationContinuation τ (fun s => g s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(κ w * z w))) E
end conv
def Conv : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)) (b0 : ℝ), IsUnramifiedCMField k →
  1 ≤ n → (2 * n + 1).Prime → 0 ≤ b0 → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
  ∀ φ : Datum T.S n b0, Nice T l φ → UnitaryConverseTheorem.Concl φ.P
section tower
inductive Tower (B : Set (Ideal Zb)) : Fld → Fld → Prop
  | refl (k : Fld) : Tower B k k
  | step (k k' k'' : Fld) [NumberField k'] [IsCMField k'] [NumberField k''] [IsCMField k''] (d : ℕ) (s σ η)
      (C : CycExt k' k'' d s σ η) : Tower B k k' → d.Prime → IsUnramifiedCMField k'' →
      (∀ v : Pl k', Split v ∨ SplitIn C.le v ∨ (UnrIn C.le v ∧ Disjoint (ovr {v}) B)) → Tower B k k''
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def Par (v : Pl k) (β : SymplecticTransfer.Blocks n) : Subgroup (GLv (Fin n) v) := Subgroup.closure
  {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ∀ a b, β.blk b < β.blk a → ‖g.val a b‖ < 1}
def sz (β : SymplecticTransfer.Blocks n) (i : ℕ) : ℕ := (Finset.univ.filter fun a => (β.blk a : ℕ) = i).card
def HilbertNinetyTowerProperty (S : Finset (Pl k)) (A : Isob k) : Prop := ∀ X : Fld, FiniteDimensional ℚ X → GalOver k X →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k'), Tower (ovr {v | ¬ SphI A v}) k k' ∧ LinearlyDisjointFromGalois k k' X ∧ (∀ v ∈ S, SplitIn h v) ∧
    ∀ π ∈ A, ∃ π' : Cusp k' (Fin π.rk), π'.Unitary ∧ WBC h {π} {cf π' π.2} ∧
      ∀ w, und h w ∉ S → Fixes (π'.loc w) (Iw w _) ∧ (Split w ∨ (π'.loc w).Sph)
end tower
end AutomorphicTensorProduct
