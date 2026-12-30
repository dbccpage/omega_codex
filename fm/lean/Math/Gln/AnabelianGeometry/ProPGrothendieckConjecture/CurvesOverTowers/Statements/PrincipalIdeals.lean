import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
section
variable {p : ℕ} [Fact p.Prime]
def IsCompatibleRootsOfUnity₃ (r : ℕ) (ζ : ℕ → Qb p) : Prop := ∀ m, IsPrimitiveRoot (ζ m) (r ^ m) ∧ ζ (m + 1) ^ r = ζ m
def HasKummerExponent {r : ℕ} [Fact r.Prime] (ζ : ℕ → Qb p) (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) (a : ℤ_[r]) : Prop := x ≠ 0 ∧ ∀ m y, y ^ r ^ m = x → σ • y = (ζ m : ℂ_[p]) ^ (PadicInt.toZModPow m a).val * y
def ClosedSubfieldGeneratedBy {I : Type} (x : I → ℂ_[p]) : Subfield ℂ_[p] := (Subfield.closure (Set.range x)).topologicalClosure
def StabilizerUnitCondition {I : Type} (ζ : ℕ → Qb p) (x : I → ℂ_[p]) (S : Set (padicAbsGaloisGroup p)) : Prop := (∀ σ ∈ S, (∀ m, σ (ζ m) = ζ m) ∧ ∀ i, σ • x i = x i) ∧ ∃ σ ∈ S, ∃ u ∈ ClosedSubfieldGeneratedBy x, ‖u - 1‖ * p ≤ 1 ∧ ¬ HasKummerExponent ζ σ u (0 : ℤ_[p])
def ser (φ : ℕ → ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] := ∑' k, φ k * z ^ k
def th (φ : ℕ → ℂ_[p]) (k : ℕ) : ℂ_[p] := k * φ k
def Bd (φ : ℕ → ℂ_[p]) (ρ : ℝ) : Prop := φ 0 = 0 ∧ ∀ k, ‖φ k‖ * (p * ρ) ^ k ≤ 1
def IsSimpleZeroOfDlogForm (r : ℤ_[p]) (φ : ℕ → ℂ_[p]) (z : ℂ_[p]) : Prop := z ≠ 0 ∧ zC p r + ser (th φ) z = 0 ∧ ser (th (th φ)) z ≠ 0
variable (p)
abbrev PrimeFieldAlgClosure : Type := AbsoluteGrothendieck.ClassGroupPTorsion.Fb p
def IsResidueReductionMap (r : Qb p → PrimeFieldAlgClosure p) : Prop := r 1 = 1 ∧ (∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → r (a + b) = r a + r b ∧ r (a * b) = r a * r b ∧ (r a = 0 ↔ ‖a‖ < 1)) ∧ ∀ c, ∃ a, ‖a‖ ≤ 1 ∧ r a = c
def QuadraticArtinSchreierPoint : Type := {x : PrimeFieldAlgClosure p × PrimeFieldAlgClosure p // x.2 ^ p - x.2 = x.1 ^ 2}
abbrev Rb : Type := AdjoinRoot (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X])
variable {p}
def mE (E : QuadraticArtinSchreierPoint p →₀ ℤ) : Ideal (Rb p) := E.prod fun x n => Ideal.span {AdjoinRoot.mk _ (C (X - C x.1.1)), AdjoinRoot.mk _ (X - C (C x.1.2))} ^ n.toNat
variable (p)
def PrincipalDivisors₃ : AddSubgroup (QuadraticArtinSchreierPoint p →₀ ℤ) := .closure {E | 0 ≤ E ∧ (mE E).IsPrincipal}
abbrev DivisorClassGroup₂ : Type := (QuadraticArtinSchreierPoint p →₀ ℤ) ⧸ PrincipalDivisors₃ p
variable {p}
def InducesDivisorClassMap (f : PrimeFieldAlgClosure p × PrimeFieldAlgClosure p → PrimeFieldAlgClosure p × PrimeFieldAlgClosure p) (F : Module.End ℤ (DivisorClassGroup₂ p)) : Prop := ∀ x y : QuadraticArtinSchreierPoint p, y.1 = f x.1 → F (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) = (Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ)
end
def HasCyclotomicAnnihilator {M : Type} [AddCommGroup M] (q n : ℕ) (o : Module.End ℤ M) (c : M) : Prop := ∀ f : ℤ[X], aeval o f c = 0 ↔ cyclotomic n (ZMod q) ∣ f.map (Int.castRingHom _)
def IsDivisibleWithFiniteTorsion (q : ℕ) (D : Type) [AddCommGroup D] : Prop := (∀ x : D, ∃ y, q • y = x) ∧ {x : D | q • x = 0}.Finite
def ForallOddPrimes (T : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → T p
def KummerExponentsExist : Prop := ForallOddPrimes fun p _ => ∀ (r : ℕ) [Fact r.Prime], (∃ ζ : ℕ → Qb p, IsCompatibleRootsOfUnity₃ r ζ) ∧ ∀ ζ, IsCompatibleRootsOfUnity₃ r ζ → ∀ (σ : padicAbsGaloisGroup p) x, ((∀ m, σ (ζ m) = ζ m) → x ≠ 0 → σ • x = x → ∃! a : ℤ_[r], HasKummerExponent ζ σ x a) ∧ ∀ a b : ℤ_[r], HasKummerExponent ζ σ x a →
  (∀ y, HasKummerExponent ζ σ y b → HasKummerExponent ζ σ (x * y) (a + b)) ∧ (∀ τ, HasKummerExponent ζ τ x b → HasKummerExponent ζ (σ * τ) x (a + b)) ∧ (r = p → ∀ n, ‖x - 1‖ * p ^ (n + 1) ≤ 1 → (r : ℤ_[r]) ^ n ∣ a) ∧ (r ≠ p → σ ∈ padicInertiaSubgroup p → ‖x‖ = 1 → a = 0)
def SU : Prop := ForallOddPrimes fun p _ => ∀ d (x x' : Fin d → ℂ_[p]) ζ ζ' (c : ℤ_[p]ˣ) (S : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) (k : ℕ) (β : Fin d → ℤ_[p]), IsCompatibleRootsOfUnity₃ p ζ → IsCompatibleRootsOfUnity₃ p ζ' → StabilizerUnitCondition ζ x (Prod.fst '' S) → StabilizerUnitCondition ζ' x' (Prod.snd '' S) →
  ∑ i, zC p (β i) * x i = 1 → ∑ i, zC p (β i) * x' i = 1 → (∀ g ∈ S, ∀ a : Fin d → ℤ_[p], ‖a - β‖ * p ^ k ≤ 1 → ∀ u u' : ℤ_[p], HasKummerExponent ζ g.1 (∑ i, zC p (a i) * x i) u → HasKummerExponent ζ' g.2 (∑ i, zC p (a i) * x' i) u' → u = c * u') →
  ∃ τ : padicAbsGaloisGroup p, ∀ i, τ • x i = x' i
def KummerClosedFieldProperty : Prop := ForallOddPrimes fun p _ => ∀ (I : Type) (x : I → ℂ_[p]), (∀ x' : I → ℂ_[p], IsClosed {σ : padicAbsGaloisGroup p | ∀ i, σ • x i = x' i}) ∧ ∀ u : Qb p, (∀ σ : padicAbsGaloisGroup p, (∀ i, σ • x i = x i) → σ u = u) → (u : ℂ_[p]) ∈ ClosedSubfieldGeneratedBy x
def LieExtensionDivisibleUnitsBound : Prop := ForallOddPrimes fun p _ => ∀ d ζ (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* GL (Fin d) ℤ_[p]), IsCompatibleRootsOfUnity₃ p ζ → Continuous ρ → ∃ n : ℕ, ∀ v : Fin n → Qb p, (∀ i, ‖v i‖ * p ≤ 1 ∧ ∀ σ : U, ρ σ = 1 → HasKummerExponent ζ σ.1 (NormedSpace.exp (v i : ℂ_[p])) (0 : ℤ_[p])) → ¬ LinearIndependent ℚ_[p] v
def LieExtensionStabilizerUnit : Prop := ForallOddPrimes fun p _ => ∀ n d ζ (B H : Subgroup (padicAbsGaloisGroup p)) (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* GL (Fin d) ℤ_[p]), IsCompatibleRootsOfUnity₃ p ζ → Birational₂.IsSubnormalUpToFiniteIndex n B → Continuous ρ → IsClosed (H : Set (padicAbsGaloisGroup p)) → H.relIndex B = 0 →
  (∀ σ : U, (∀ h ∈ H, σ.1 * h * σ.1⁻¹ ∈ H) ∧ (ρ σ = 1 → σ.1 ∈ H ∧ ∀ m, σ.1 (ζ m) = ζ m)) → ∃ (σ : U) (u : Qb p), σ.1 ∈ B ∧ ρ σ = 1 ∧ (∀ h ∈ H, h u = u) ∧ ‖u - 1‖ * p ≤ 1 ∧ ¬ HasKummerExponent ζ σ.1 u (0 : ℤ_[p])
def WildInertiaAndTameGroup : Prop := ForallOddPrimes fun p _ => ∀ σ : padicAbsGaloisGroup p, ((∀ m (y : Qb p), ¬ p ∣ m → y ^ m = p → σ y = y) ↔ σ ∈ padicInertiaSubgroup p ∧ Tendsto (fun k => σ ^ p ^ k) atTop (𝓝 1)) ∧ (σ ∈ padicInertiaSubgroup p ↔ ∀ a : Qb p, ‖a‖ ≤ 1 → ‖σ a - a‖ < 1) ∧
  (∃ r, IsResidueReductionMap p r) ∧ ∀ U : OpenSubgroup (padicAbsGaloisGroup p), ∃ F ∈ U, ∃ n ≠ 0, ∀ a : Qb p, ‖a‖ ≤ 1 → ‖F a - a ^ p ^ n‖ < 1
def TM : Prop := ForallOddPrimes fun p _ => ∀ n (Γ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)), IsClosed (Γ : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) → (∀ g ∈ Γ, g.1 = 1 ↔ g.2 = 1) → Birational₂.IsSubnormalUpToFiniteIndex n (Γ.map (MonoidHom.fst _ _)) → Birational₂.IsSubnormalUpToFiniteIndex n (Γ.map (MonoidHom.snd _ _)) →
  (∃ g ∈ Γ, ∃ (m : ℕ) (y : Qb p), ¬ p ∣ m ∧ y ^ m = p ∧ g.1 y ≠ y) → ∃ (l : ℕ) (_ : Fact l.Prime), l ≠ p ∧ ∃ g ∈ Γ, g.1 ∈ padicInertiaSubgroup p ∧ g.2 ∈ padicInertiaSubgroup p ∧ Tendsto (fun k => g ^ l ^ k) atTop (𝓝 1) ∧ ¬ HasKummerExponent 1 g.1 p (0 : ℤ_[l])
def HenselSimpleZeros : Prop := ForallOddPrimes fun p _ => ∀ (φ ψ : ℕ → ℂ_[p]) ρ, 0 < ρ → Bd φ ρ → Bd ψ ρ → (∀ z, ‖z‖ ≤ ρ → IsSimpleZeroOfDlogForm 0 φ z → ∀ᶠ a : ℤ_[p] in 𝓝 0, ∃ z', ‖z'‖ = ‖z‖ ∧ IsSimpleZeroOfDlogForm 0 (φ + zC p a • ψ) z') ∧
  (∀ c : ℤ_[p]ˣ, φ 1 ≠ 0 → ∃ M : ℝ, ∀ᶠ a : ℤ_[p] in 𝓝[≠] 0, ∃ z, ‖z‖ ≤ ρ ∧ IsSimpleZeroOfDlogForm (a * c.1) (φ + zC p a • ψ) z ∧ ‖z * φ 1 + zC p (a * c.1)‖ ≤ M * ‖a‖ ^ 2 ∧ ‖ser (φ + zC p a • ψ) z + zC p (a * c.1)‖ ≤ M * ‖a‖ ^ 2) ∧
  ∀ r z w, ‖z‖ ≤ ρ → IsSimpleZeroOfDlogForm r φ z → w ^ 2 = ser (th (th φ)) z → ∀ Γ : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ Γ, ∀ k, σ • φ k = φ k) → (MulAction.stabilizer _ (z, w)).relIndex Γ ≠ 0
def F1 : Prop := ∀ (q : ℕ) (P T : Type) [AddCommGroup P] [AddCommGroup T] (s : P →+ T), q.Prime → IsDivisibleWithFiniteTorsion q P → (∀ x, ∃ (F : P →+ P) (F' : T →+ T), F x = x ∧ (∀ y, s (F y) = F' (s y)) ∧ {t | F' t = t}.Finite) →
  ∀ x k, q ^ k • s x = 0 → ∃ y j, q ^ j • y = 0 ∧ s y = s x
def F2 : Prop := ∀ (q : ℕ) (D T : Type) [AddCommGroup D] [AddCommGroup T] (s : D →+ T), q.Prime → IsDivisibleWithFiniteTorsion q D → (∀ x : D, ∃ k, q ^ k • x = 0) → {x : D | q • x = 0}.ncard ≤ {t ∈ s.range | q • t = 0}.ncard → Finite s.ker
def F3 : Prop := ∀ (q n : ℕ) (M : Type) [AddCommGroup M] (o : Module.End ℤ M), q.Prime → ¬ q ∣ n → o ^ n = 1 → (∀ k, ∃ e : ℤ[X], ∀ x : M, q ^ k • x = 0 → aeval o (cyclotomic n ℤ * e) x = 0 ∧ (aeval o (cyclotomic n ℤ) x = 0 → aeval o e x = x)) ∧
  ∀ r, 1 < n → (∀ d, d ∣ n → {x : M | q • x = 0 ∧ (o ^ d) x = x}.ncard = q ^ (r * d + 1)) → {x : M | q • x = 0 ∧ aeval o (cyclotomic n ℤ) x = 0}.ncard = q ^ (r * n.totient)
def F4 : Prop := ∀ (p q n j : ℕ) (M : Type) [AddCommGroup M] (τ : Module.End ℤ M) c, p.Prime → q.Prime → ¬ q ∣ n * p → ¬ p ∣ j → τ ^ p = 1 → HasCyclotomicAnnihilator q p τ c →
  (∃ h : ℤ → M, (∀ a, h (a + n) = (τ ^ j) (h a)) ∧ HasCyclotomicAnnihilator q (n * p) (LinearMap.funLeft ℤ M (· + (1 : ℤ))) h) ∧
  ∀ r (u : ℕ) (v : Fin r → ℕ), cyclotomic (n * p) (ZMod q) ∣ ∏ i, (X ^ u - X ^ v i) → ∃ i, u ≡ v i [MOD n * p]
def A0 : Prop := ForallOddPrimes fun p _ => (∀ (a : PrimeFieldAlgClosure p) (j n : ℕ), (a ^ 2) ^ (p - 1) = 1 → ∃! F, InducesDivisorClassMap (fun x => (a * x.1 ^ p ^ n, a ^ 2 * x.2 ^ p ^ n + (j : PrimeFieldAlgClosure p))) F) ∧
  ∀ (g : Rb p) E, g ≠ 0 → 0 ≤ E → (∀ x, g ∈ mE (Finsupp.single x (E x))) → ((Algebra.norm (PrimeFieldAlgClosure p)[X] g).natDegree : ℤ) ≤ E.degree → E ∈ PrincipalDivisors₃ p
def A1 : Prop := ForallOddPrimes fun p _ => ∀ n ≠ 0, ∀ F, InducesDivisorClassMap (p := p) (fun x => (x.1 ^ p ^ n, x.2 ^ p ^ n)) F → {c | F c = c}.Finite
def A2 : Prop := ForallOddPrimes fun p _ => ∀ q : ℕ, q.Prime → q ≠ p → ∃ c : DivisorClassGroup₂ p, c ≠ 0 ∧ q • c = 0
def A3 : Prop := ForallOddPrimes fun p _ => ∀ q : ℕ, q.Prime → q ≠ p → ∀ τ, InducesDivisorClassMap (p := p) (fun x => (x.1, x.2 + 1)) τ → τ ^ p = 1 ∧ ∃ c, HasCyclotomicAnnihilator q p τ c
def OfA : Prop := KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros ∧ F1 ∧ F2 ∧ F3 ∧ F4 ∧ A0 ∧ (KummerExponentsExist → SU ∧ LieExtensionDivisibleUnitsBound ∧ (LieExtensionDivisibleUnitsBound → LieExtensionStabilizerUnit) ∧ (WildInertiaAndTameGroup → TM)) ∧ (A0 → A1 ∧ A2 ∧ (A2 → A3))
end ProPGrothendieck.CurvesOverTowers
