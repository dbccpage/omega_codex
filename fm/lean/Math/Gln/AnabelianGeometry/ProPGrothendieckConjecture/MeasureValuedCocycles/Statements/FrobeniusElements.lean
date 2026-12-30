import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped nonZeroDivisors Pointwise
section
variable {K Ω A : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup A]
def IsFrobeniusElementAt (g : Ω ≃ₐ[K] Ω) (q : Ideal (𝓞 Ω)) : Prop := ∀ z : 𝓞 Ω, g • z - z ^ Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ∈ q
def Fd (m : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* A) (d : Ideal (𝓞 K) → A) : Prop :=
  ∀ g q, q.IsMaximal → (m : 𝓞 Ω) ∉ q → IsFrobeniusElementAt g q → d (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) = ψ g
def om (d : Ideal (𝓞 K) → A) (I : Ideal (𝓞 K)) : A := ((UniqueFactorizationMonoid.normalizedFactors I).map d).prod
def IsNonzeroCoprimeIdeal (m : ℕ) (I : Ideal (𝓞 K)) : Prop := I ≠ ⊥ ∧ I ⊔ Ideal.span {(m : 𝓞 K)} = ⊤
def IsTrivialOnRay (m : ℕ) (d : Ideal (𝓞 K) → A) : Prop := ∀ ν : 𝓞 K, ν ≠ 0 → (m : 𝓞 K) ∣ ν - 1 → om d (Ideal.span {ν}) = 1
open Classical in
def IdealLSeries (m : ℕ) (d : Ideal (𝓞 K) → Circle) (s : ℝ) : ℂ := ∑' I : Ideal (𝓞 K), if IsNonzeroCoprimeIdeal m I then ((om d I : Circle) : ℂ) * ((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) else 0
open Classical in
def Ps (f : Ideal (𝓞 K) → ℝ) (s : ℝ) : ℝ := ∑' q : Ideal (𝓞 K), if q.IsMaximal then f q * (Ideal.absNorm q : ℝ) ^ (-s) else 0
def rs (E : IntermediateField K Ω) : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω) := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
end
def ReciprocityWithLocalComponents : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (r : ℕ)
  (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))) (d : Ideal (𝓞 K) → Multiplicative (ZMod (p ^ r))), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) → Fd p ψ d →
  ∃ M : ℕ, ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {ν}) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
    MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨ ν - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) → om d (Ideal.span {ν}) = 1
def UnramifiedTotallyComplex : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (r : ℕ)
  (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))) (d : Ideal (𝓞 K) → Multiplicative (ZMod (p ^ r))), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) → Fd p ψ d →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker) → ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {ν}) → om d (Ideal.span {ν}) = 1
def FrobeniusElementProperties : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
  (∀ q : Ideal (𝓞 Ω), q.IsMaximal → ∃ g : (Ω ≃ₐ[K] Ω), IsFrobeniusElementAt g q) ∧ ∀ (A : Type) [CommGroup A] (m : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* A),
    (∃ d, Fd m ψ d) ↔ ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (m : 𝓞 Ω) ∉ q → q.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker
def NormFrobeniusCompatibility : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (E : IntermediateField K Ω) [NumberField E] (A : Type) [CommGroup A] (m : ℕ)
  (ψ : (Ω ≃ₐ[K] Ω) →* A) (d : Ideal (𝓞 K) → A), Fd m ψ d → Fd m (ψ.comp (rs E)) (fun q => om d (Ideal.relNorm (𝓞 K) q)) ∧
    ∀ I : Ideal (𝓞 E), I ≠ ⊥ → om (fun q => om d (Ideal.relNorm (𝓞 K) q)) I = om d (Ideal.relNorm (𝓞 K) I)
def HerbrandQuotientTorsion : Prop := ∀ (M : Type) [AddCommGroup M] [Module.Finite ℤ M] (σ N : Module.End ℤ M) (σ' : Module.End ℤ (M ⧸ Submodule.torsion ℤ M)) (n : ℕ),
  0 < n → σ ^ n = 1 → N = ∑ i ∈ Finset.range n, σ ^ i → (∀ a, σ' (Submodule.Quotient.mk a) = Submodule.Quotient.mk (σ a)) →
  (LinearMap.range (σ - 1)).toAddSubgroup.relIndex (LinearMap.ker N).toAddSubgroup * n ^ (2 * Module.finrank ℤ (LinearMap.ker (σ - 1))) =
    (LinearMap.det (σ' - 1 + ∑ i ∈ Finset.range n, σ' ^ i)).natAbs * (LinearMap.range N).toAddSubgroup.relIndex (LinearMap.ker (σ - 1)).toAddSubgroup
def HerbrandQuotientUnits : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F] (σ : L ≃ₐ[F] L) (D N : (𝓞 L)ˣ →* (𝓞 L)ˣ),
  (∀ g, g ∈ Subgroup.zpowers σ) → (∀ u, ((D u * u : (𝓞 L)ˣ) : 𝓞 L) = σ • (u : 𝓞 L)) → (∀ u, (N u : 𝓞 L) = ∏ g : L ≃ₐ[F] L, g • (u : 𝓞 L)) →
  N.range.relIndex D.ker ≠ 0 ∧ D.range.relIndex N.ker = Module.finrank F L * N.range.relIndex D.ker
def AmbiguousClasses : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F] [IsCyclic (L ≃ₐ[F] L)],
  (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) → ∃ H : Subgroup (ClassGroup (𝓞 F)), Module.finrank F L ≤ H.index ∧
    ∀ (J : Ideal (𝓞 L)) (h : Ideal.relNorm (𝓞 F) J ∈ (Ideal (𝓞 F))⁰), ClassGroup.mk0 ⟨_, h⟩ ∈ H
open Classical in
def WeightFunctionExistence : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (w : mixedEmbedding.mixedSpace K → ℝ) (c C : ℝ), 0 < c ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
  (∀ x, w x ≠ 0 → x ≠ 0 ∧ c * ‖x‖ ^ Module.finrank ℚ K ≤ mixedEmbedding.norm x) ∧ (∀ x y, |w x - w y| * ‖x‖ ≤ C * ‖x - y‖) ∧
  ∀ x, mixedEmbedding.norm x ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => w (u • x)) 1
def ExistsNonnegWeightOnIntegers : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℝ → 𝓞 K → ℝ, (∀ s a, 0 ≤ f s a) ∧ (∀ s, f s 0 = 0) ∧
  (∀ s a, a ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => f s (u * a)) ((Ideal.absNorm (Ideal.span {a}) : ℝ) ^ (-s))) ∧
  ∀ h : 𝓞 K, ∃ b : 𝓞 K → ℝ, Summable b ∧ ∀ s, 1 < s → s < 2 → ∀ a, |f s (a + h) - f s a| ≤ b a
def DedekindZetaPoleEstimate : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ c C : ℝ, 0 < c ∧ ∀ s, 1 < s → s < 2 →
  Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∧ c ≤ (s - 1) * ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) ∧
    (s - 1) * ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℝ) ^ (-s) ≤ C
def NontrivialRayCharacterEstimate : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (d : Ideal (𝓞 K) → Circle), m ≠ 0 → IsTrivialOnRay m d → (∃ I, IsNonzeroCoprimeIdeal m I ∧ om d I ≠ 1) →
  ∃ C, ∀ s, 1 < s → s < 2 → ‖IdealLSeries m d s‖ ≤ C
def EulerProductEstimate : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (d : Ideal (𝓞 K) → Circle), m ≠ 0 →
  ∃ C, ∀ s, 1 < s → s < 2 → IdealLSeries m d s ≠ 0 ∧ |Ps (fun q => (d q : ℂ).re) s - Real.log ‖IdealLSeries m d s‖| ≤ C
def IdealSetExtensionLemma : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (T : Set (Ideal (𝓞 K))) (m : ℕ) (t : ℝ), m ≠ 0 →
  (∀ Q : Ideal (𝓞 L), Q.IsMaximal → (m : 𝓞 L) ∉ Q → (Ideal.relNorm (𝓞 K) Q).IsMaximal → Ideal.relNorm (𝓞 K) Q ∈ T) →
  (∃ C, ∀ s, 1 < s → s < 2 → t * Ps (T.indicator 1) s ≤ Real.log (1 / (s - 1)) + C) → t ≤ Module.finrank K L
def FiniteAbelianIdealExtensionLemma : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (A : Type) [CommGroup A] [Finite A] (m : ℕ)
  (d : Ideal (𝓞 K) → A), m ≠ 0 → IsTrivialOnRay m d → (∀ a, ∃ I, IsNonzeroCoprimeIdeal m I ∧ om d I = a) →
  (∀ Q : Ideal (𝓞 L), Q.IsMaximal → (m : 𝓞 L) ∉ Q → om d (Ideal.relNorm (𝓞 K) Q) = 1) → Nat.card A ≤ Module.finrank K L
def FrobeniusGeneration : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) (m : ℕ), m ≠ 0 → IsOpen (H : Set (Ω ≃ₐ[K] Ω)) →
  (∀ g q, q.IsMaximal → (m : 𝓞 Ω) ∉ q → IsFrobeniusElementAt g q → g ∈ H) → H = ⊤
def TotallyComplexAbelianGroupLemma : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (A : Type) [CommGroup A] (m : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* A), m ≠ 0 →
  (∀ g : (Ω ≃ₐ[K] Ω), (∀ z : Ω, z ^ m = 1 → g z = z) → ψ g = 1) → ∃ d, Fd m ψ d ∧ IsTrivialOnRay m d
def ArtinMapKernel : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (A : Type) [CommGroup A] [Finite A] (m : ℕ)
  (c : Ideal (𝓞 K) → A), m ≠ 0 → IsTrivialOnRay m c →
  (∀ (g : (Ω ≃ₐ[K] Ω)) q, q.IsMaximal → (m : 𝓞 Ω) ∉ q → IsFrobeniusElementAt g q → ∀ i : ℕ, (∀ z : Ω, z ^ m = 1 → (g ^ i) z = z) → c (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ i = 1) →
  ∃ ρ : (Ω ≃ₐ[K] Ω) →* A, Fd m ρ c ∧ ∀ g : (Ω ≃ₐ[K] Ω), (∀ z : Ω, z ^ m = 1 → g z = z) → ρ g = 1
def AuxiliaryCharacterLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (r : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r)))
  (S : Finset ((Ω ≃ₐ[K] Ω) × Ideal (𝓞 Ω))) (g₀ : (Ω ≃ₐ[K] Ω)), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) →
  (∀ x ∈ S, x.2.IsMaximal ∧ (p : 𝓞 Ω) ∉ x.2 ∧ IsFrobeniusElementAt x.1 x.2) → ∃ (m : ℕ) (t : (Ω ≃ₐ[K] Ω)), m ≠ 0 ∧ ψ t = ψ g₀ ∧ ∀ x ∈ S, (m : 𝓞 Ω) ∉ x.2 ∧
    ∀ i j : ℤ, (∀ z : Ω, z ^ m = 1 → (t ^ i * x.1 ^ j) z = z) → ψ (t ^ i * x.1 ^ j) = 1
def GaloisSubgroupPrimeLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)), H.Normal → IsOpen (H : Set (Ω ≃ₐ[K] Ω)) →
  ∃ (f : Polynomial (𝓞 K)) (M : ℕ), f.Monic ∧ 0 < f.natDegree ∧ IsNonzeroCoprimeIdeal p (Ideal.span {f.coeff 0}) ∧ ∀ (e : 𝓞 K) (a : 𝓞 Ω) (w : Ideal (𝓞 Ω)) (g : (Ω ≃ₐ[K] Ω)),
    w.IsMaximal → (p : 𝓞 Ω) ∈ w → e ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M → Polynomial.aeval a (f + Polynomial.C e) = 0 → g • w = w → g • a = a → g ∈ H
end ProPGrothendieck.MeasureValuedCocycles
