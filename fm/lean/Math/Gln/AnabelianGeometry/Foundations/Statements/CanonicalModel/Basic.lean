import Mathlib
import Gln.AnabelianGeometry.Foundations.FuchsianUniformization.Statement
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.Reciprocity
noncomputable section
open Classical UpperHalfPlane NumberField IsDedekindDomain Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.Fuchs (FiniteAdelesOf₂ FiniteAdelicQuaternionAlgebra co IsIntegralQuaternion IsQuaternionUnitOneModLevel mr IsRationalImage IsTowerMeromorphicFunction MeromorphicFunctionField₂ IsCocompactFuchsian HasCentralStabilizer A3)
abbrev Qb : Type := algebraicClosure ℚ ℂ
def IsPadicPlaceOfComplex (p : ℕ) (O : ValuationSubring ℂ) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ →+* ℂ_[p]), (∀ c, c ∈ O ↔ ‖j c‖ ≤ 1) ∧ ∀ z, z ∈ j.range ↔ IsAlgebraic ℚ_[p] z
def S0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : ValuationSubring Qb), u.valuation (p : Qb) < 1 → ∃ j : Qb →+* PadicAlgCl p, (∀ c, c ∈ u ↔ ‖j c‖ ≤ 1) ∧
  ∀ (m : ℕ) (t : Fin m → ℂ) (a : Fin m → Qb), AlgebraicIndependent ℚ t → ∃ e : ℂ ≃+* PadicAlgCl p, (∀ c : Qb, e c = j c) ∧ ∀ s, ‖e (t s) - j (a s)‖ < 1
def AlmostAllPrimesValuationProperty : Prop := ∀ (T : Finset ℂ) (c : ℂ), ∃ n : ℕ, n ≠ 0 ∧ ∀ (p k : ℕ) (u : ValuationSubring Qb), p.Prime → ¬ p ∣ n → k ≠ 0 → u.valuation (p : Qb) < 1 →
  ∃ O, IsPadicPlaceOfComplex p O ∧ (∀ a : Qb, (a : ℂ) ∈ O ↔ a ∈ u) ∧ (∀ a ∈ T, a ∈ O) ∧ (Transcendental ℚ c → O.valuation (c ^ p ^ k - c) = 1)
def AlmostAllPrimesImplication : Prop := S0 → AlmostAllPrimesValuationProperty
abbrev AbsoluteGaloisGroupRationals : Type := Qb ≃ₐ[ℚ] Qb
def IsFrobeniusAtValuation₂ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (u : ValuationSubring Ω) (σ : Ω ≃ₐ[ℚ] Ω) : Prop := p.Prime ∧ u.valuation (p : Ω) < 1 ∧ ∀ z ∈ u, u.valuation (σ z - z ^ p) < 1
def jj (g : SL(2, ℝ)) (h : ℍ) : ℂ := ((g 1 0 : ℝ) * (h : ℂ) + (g 1 1 : ℝ)) ^ 2
def Fr (Γ : Subgroup SL(2, ℝ)) : Prop := IsCocompactFuchsian Γ ∧ -1 ∈ Γ ∧ ∀ z, HasCentralStabilizer Γ z
structure ShimuraDatum (G : Type) [Group G] where
  De : Subgroup (G × SL(2, ℝ))
  Z : Subgroup G
  V : ℕ+ → Subgroup G
  L : IntermediateField ℚ Qb
  pi : ℍ → ValuationSubring Qb → G
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def U (N : ℕ+) : Subgroup G := S.V N ⊔ S.Z
def ComponentFuchsianGroup (N : ℕ+) (y : G) : Subgroup SL(2, ℝ) := (S.De ⊓ ((S.U N).map (MulAut.conj y).toMonoidHom).prod ⊤).map (MonoidHom.snd _ _)
def LevelEquivalent (N : ℕ+) (z : ℍ) (y : G) (z' : ℍ) (y' : G) : Prop := ∃ d ∈ S.De, d.2 • z = z' ∧ y'⁻¹ * d.1 * y ∈ S.U N
def PointStabilizerSet (h : ℍ) : Set G := {γ | ∃ g, (γ, g) ∈ S.De ∧ g • h = h}
def StabilizerCentralizer (h : ℍ) : Subgroup G := Subgroup.centralizer (S.PointStabilizerSet h)
def IsCMPoint (h : ℍ) : Prop := ∃ d ∈ S.De, d.2 • h = h ∧ d.2 1 0 ≠ 0
def E (h : ℍ) : IntermediateField ℚ Qb := S.L ⊔ IntermediateField.adjoin ℚ {c | ∃ d ∈ S.De, d.2 • h = h ∧ (c : ℂ) = jj d.2 h}
def W (h : ℍ) : Subgroup AbsoluteGaloisGroupRationals := (S.E h).fixingSubgroup
def IsHeckeNeighbourSet (N : ℕ+) (p : ℕ) (Y H : Set G) : Prop := ∃ (la : G → Fin (p + 1)) (ac : S.U N →* Equiv.Perm (Fin (p + 1))),
  (∀ x ∈ H, x⁻¹ ∈ H ∧ (∀ k : S.U N, k * x ∈ H ∧ la (k * x) = ac k (la x)) ∧ (∀ x' ∈ H, la x = la x' ↔ x⁻¹ * x' ∈ S.U N) ∧
    ∀ m : ℕ, ∀ k ∈ S.U N, x⁻¹ * k * x ∈ S.U (3 ^ m * N) → k ∈ S.U (3 ^ m * N)) ∧
  ∀ y ∈ Y, ∀ i, ∃ d ∈ S.De, ∃ k : S.U N, y⁻¹ * d.1 * y = k ∧ ac k i ≠ i
def IsCMPointWithNeighbourElement (N : ℕ+) (p : ℕ) (u : ValuationSubring Qb) (H : Set G) (h : ℍ) (y : G) : Prop := S.IsCMPoint h ∧ S.pi h u ∈ S.StabilizerCentralizer h ∧ y⁻¹ * S.pi h u * y ∈ H ∧
  ∀ (k : ℕ), ∀ d ∈ S.De, d.2 • h = h → y⁻¹ * d.1⁻¹ * S.pi h u ^ k * y ∈ S.U N → ∃ c : Qb, (c : ℂ) = jj d.2 h ∧ u.valuation c = u.valuation (p : Qb) ^ k
structure Ok [TopologicalSpace G] : Prop where
  top : IsTopologicalGroup G ∧ T2Space G ∧ (∀ s ∈ 𝓝 (1 : G), ∃ N, (S.V N : Set G) ⊆ s) ∧ ∀ N, IsCompact (S.V N : Set G) ∧ IsOpen (S.V N : Set G) ∧
    (∀ N', N ∣ N' → S.V N' ≤ S.V N) ∧ ∀ y ∈ S.V N, y ^ 3 ∈ S.V (3 * N) ∧ ∀ x ∈ S.V 1, x * y * x⁻¹ ∈ S.V N
  cen : S.Z ≤ Subgroup.center G ∧ IsClosed (S.Z : Set G) ∧ (∀ γ ∈ S.Z, (γ, -1) ∈ S.De) ∧ ∀ d ∈ S.De, (d.1 ∈ S.Z ↔ d.2 = 1 ∨ d.2 = -1) ∧
    ∀ y N, (∀ m : ℕ, y⁻¹ * d.1 * y ∈ S.U (3 ^ m * N)) → d.1 ∈ S.Z
  fu : ∀ N y, Fr (S.ComponentFuchsianGroup N y)
  fin : ∃ R : Finset G, ∀ y, ∃ r ∈ R, ∃ d ∈ S.De, r⁻¹ * d.1 * y ∈ S.V 1
  cm : ∀ h, S.IsCMPoint h → FiniteDimensional ℚ (S.E h) ∧ (∀ s ∈ S.StabilizerCentralizer h, ∀ t ∈ S.StabilizerCentralizer h, s * t = t * s) ∧ S.PointStabilizerSet h ⊆ S.StabilizerCentralizer h ∧
    ∃ C : Set G, IsCompact C ∧ ∀ t ∈ S.StabilizerCentralizer h, ∃ s ∈ S.PointStabilizerSet h, s * t ∈ C
  inf : ∀ h : ℍ, ∃ C : Set ℍ, IsCompact C ∧ {z | z ∈ C ∧ ∃ d ∈ S.De, d.2 • h = z}.Infinite
  gen : (∃ h, S.IsCMPoint h) ∧ S.L.fixingSubgroup ≤ ⨆ (h) (_ : S.IsCMPoint h), S.W h
  sn : ∀ a : G × SL(2, ℝ), (∀ d ∈ S.De, a * d * a⁻¹ ∈ S.De) → a ∈ S.De
  pa : ∀ N (I : Finset (ℍ × G)) (Y : Finset G), ∃ n : ℕ, n ≠ 0 ∧ ∀ p u σ, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ n → σ ∈ S.L.fixingSubgroup →
    ∃ H, S.IsHeckeNeighbourSet N p Y H ∧ ∀ x ∈ I, S.IsCMPoint x.1 → σ ∈ S.W x.1 → S.IsCMPointWithNeighbourElement N p u H x.1 x.2
def IsEquivariantOfLevel (N : ℕ+) (φ : G → M) : Prop := (∀ d ∈ S.De, ∀ y, φ (d.1 * y) = X.act d.2 (φ y)) ∧ ∀ y, ∀ k ∈ S.U N, φ (y * k) = φ y
def Tr (R : Subalgebra ℂ (G → M)) : Prop := ∀ φ, φ ∈ R ↔ ∃ N, S.IsEquivariantOfLevel X N φ
def IsDoubleCosetRepresentatives (N : ℕ+) (c : G → G) : Prop := (Set.range c).Finite ∧ ∀ y, (∃ d ∈ S.De, y⁻¹ * d.1 * c y ∈ S.U N) ∧ ∀ d ∈ S.De, ∀ k ∈ S.U N, c (d.1 * y * k) = c y
end ShimuraDatum
def IsSemilinearEquivariantAut {G M : Type} [Group G] [Field M] [Algebra ℂ M] (R : Subalgebra ℂ (G → M)) (s : ℂ ≃+* ℂ) (f : R ≃+* R) : Prop :=
  (∀ c φ, f (c • φ) = s c • f φ) ∧ ∀ (w : G) (φ φ' : R), (∀ y, φ'.1 y = φ.1 (y * w)) → ∀ y, (f φ').1 y = (f φ).1 (y * w)
def DegreeOneFrobeniusDense : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRationals, IsOpen (W : Set AbsoluteGaloisGroupRationals) → (∀ n : ℕ, n ≠ 0 → ∃ p u, ∃ σ ∈ W, IsFrobeniusAtValuation₂ p u σ ∧ ¬ p ∣ n) ∧ ∀ H : Subgroup AbsoluteGaloisGroupRationals, IsClosed (H : Set AbsoluteGaloisGroupRationals) →
  (∀ σ, (∀ n : ℕ, n ≠ 0 → σ ∈ closure {σ' | σ' ∈ W ∧ ∃ p u, IsFrobeniusAtValuation₂ p u σ' ∧ ¬ p ∣ n}) → σ ∈ H) → W ≤ H
def ComplexAutExtendRestrict : Prop := (∀ σ : AbsoluteGaloisGroupRationals, ∃ s : ℂ ≃+* ℂ, ∀ c : Qb, s c = σ c) ∧ ∀ s : ℂ ≃+* ℂ, ∃ σ : AbsoluteGaloisGroupRationals, ∀ c : Qb, s c = σ c
def M0 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (z : ℍ), ∃ (P : ValuationSubring M) (e : P →+* ℂ), (∀ a c, X.HasMeromorphicValueAt a z c ↔ ∃ h, e ⟨a, h⟩ = c) ∧ (∀ c : ℂ, X.HasMeromorphicValueAt (algebraMap ℂ M c) z c) ∧
  (∀ a k, X.HasMeromorphicOrderAt a z k ↔ P.valuation a = P.valuation (X.ι X.τ - algebraMap ℂ M z) ^ k) ∧ X.act (-1) = 1 ∧
  ∀ g : SL(2, ℝ), X.HasMeromorphicValueAt (X.act g (X.ι X.τ - algebraMap ℂ M z) / (X.ι X.τ - algebraMap ℂ M (g • z : ℍ))) (g • z) (jj g z)
def T0 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] (S : ShimuraDatum G), S.Ok → ∀ N, (Equivalence fun x x' : ℍ × G => S.LevelEquivalent N x.1 x.2 x'.1 x'.2) ∧ (∃ c, S.IsDoubleCosetRepresentatives N c) ∧ (∀ p H c, S.IsDoubleCosetRepresentatives N c → S.IsHeckeNeighbourSet N p (Set.range c) H → S.IsHeckeNeighbourSet N p Set.univ H) ∧
  ∀ y h, (∀ y' N', Fr (S.ComponentFuchsianGroup N y ⊓ S.ComponentFuchsianGroup N' y')) ∧ (∀ J : Finset ℍ, ∃ d ∈ S.De, ∀ z ∈ J, ¬ S.LevelEquivalent N z y (d.2 • h) y) ∧ (S.IsCMPoint h → (∀ d ∈ S.De, S.IsCMPoint (d.2 • h)) ∧
    (∃ J : Finset G, ∀ t ∈ S.StabilizerCentralizer h, ∃ s ∈ J, s ∈ S.StabilizerCentralizer h ∧ S.LevelEquivalent N h (t * y) h (s * y)) ∧ (∃ k : ℕ, k ≠ 0 ∧ ∀ t ∈ S.StabilizerCentralizer h, S.LevelEquivalent N h (t ^ k * y) h y) ∧
    ∀ t ∈ S.StabilizerCentralizer h, (∀ y', S.LevelEquivalent N h y h y' → S.LevelEquivalent N h (t * y) h (t * y')) ∧ ∀ p u H, S.IsCMPointWithNeighbourElement N p u H h y → S.IsCMPointWithNeighbourElement N p u H h (t * y))
def LA : Prop := ∀ (k : Type) [Field k] (m : ℕ) (W : Submodule k (Fin m → k)), ∃ b : Fin m → Fin m → k, (∀ i, b i ∈ W) ∧ (∀ v ∈ W, v = ∑ i, v i • b i) ∧
  ∀ i j, b j = 0 ∨ b i j = if i = j then 1 else 0
def TowerFunctionSeparation : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ N, (∀ y, ∀ a ∈ X.K (S.ComponentFuchsianGroup N y), ∃ φ, S.IsEquivariantOfLevel X N φ ∧ φ y = a ∧ ∀ y', φ y' ≠ 0 → ∃ d ∈ S.De, y'⁻¹ * d.1 * y ∈ S.U N) ∧
  (∀ φ h, S.IsEquivariantOfLevel X N φ → ∀ y (J : Finset ℍ), (∀ d ∈ S.De, (∀ z ∈ J, ¬ S.LevelEquivalent N z y (d.2 • h) y) → X.HasMeromorphicValueAt (φ y) (d.2 • h) 0) → φ y = 0) ∧
  ∀ y y', (∀ z z', (∀ φ c, S.IsEquivariantOfLevel X N φ → X.HasMeromorphicValueAt (φ y) z c → X.HasMeromorphicValueAt (φ y') z' c) → S.LevelEquivalent N z y z' y') ∧
    ∀ g, (∀ φ, S.IsEquivariantOfLevel X N φ → X.act g (φ y) = φ y') → ∃ γ, (γ, g) ∈ S.De ∧ y'⁻¹ * γ * y ∈ S.U N
def R3 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ R f, S.Tr X R → IsSemilinearEquivariantAut R (RingEquiv.refl ℂ) f → ∀ N, ∃ g y, ∀ φ : R, S.IsEquivariantOfLevel X N φ.1 → (f φ).1 1 = X.act g (φ.1 y)
def ShimuraFunctionRingProperty : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ R f, S.Tr X R → IsSemilinearEquivariantAut R (RingEquiv.refl ℂ) f → f = RingEquiv.refl _
def IsReciprocityMap {G : Type} [Group G] (S : ShimuraDatum G) (h : ℍ) (r : AbsoluteGaloisGroupRationals → G) : Prop := (∀ σ ∈ S.W h, r σ ∈ S.StabilizerCentralizer h) ∧ ∀ N y,
  (∀ σ ∈ S.W h, ∀ σ' ∈ S.W h, S.LevelEquivalent N h (r (σ * σ') * y) h (r σ * r σ' * y)) ∧ IsOpen {σ | σ ∈ S.W h ∧ S.LevelEquivalent N h (r σ * y) h y} ∧
  ∃ n : ℕ, n ≠ 0 ∧ ∀ p u, ∀ σ ∈ S.W h, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ n → S.LevelEquivalent N h (r σ * y) h (S.pi h u * y)
def TowerAutomorphismStatement : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ R (A : Subgroup (ℂ ≃+* ℂ)), S.Tr X R →
  (∀ s, s ∈ A ↔ ∀ c ∈ S.L, s (c : ℂ) = c) → ∃ f : A →* (R ≃+* R), (∀ s, IsSemilinearEquivariantAut R s.1 (f s)) ∧ (∀ φ, ∃ J : Finset ℂ, ∀ s : A, (∀ c ∈ J, s.1 c = c) → f s φ = φ) ∧
  ∀ h, S.IsCMPoint h → ∃ r, IsReciprocityMap S h r ∧ ∀ σ ∈ S.W h, ∀ s : A, (∀ c : Qb, s.1 c = σ c) → ∀ (φ : R) y c, X.HasMeromorphicValueAt (φ.1 y) h c → X.HasMeromorphicValueAt ((f s φ).1 (r σ * y)) h (s.1 c)
def MeromorphicOfFuchsImplication : Prop := Fuchs.OrdersValuesRootsChainRule → M0
def CanonicalTowerImplication : Prop := A3 → T0
def SeparationImplication₂ : Prop := TowerFunctionSeparation → R3 → ShimuraFunctionRingProperty
def PlaceLiesOverIdeal {Ω : Type} [Field Ω] [Algebra ℚ Ω] {K : IntermediateField ℚ Ω} (u : ValuationSubring Ω) (𝔮 : Ideal (𝓞 K)) : Prop :=
  𝔮 ≠ ⊥ ∧ ∀ c : 𝓞 K, u.valuation ((c : K) : Ω) < 1 ↔ c ∈ 𝔮
def RayGaloisCharactersAgree (K : IntermediateField ℚ Qb) (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)) : Prop :=
  IsTotallyComplex K ∧ IsOpen (ψ.ker : Set K.fixingSubgroup) ∧ 𝔪 ≠ ⊥ ∧ IsOfFinOrder d ∧ (∀ 𝔞 𝔟, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → d (𝔞 * 𝔟) = d 𝔞 * d 𝔟) ∧
  (∀ ν, ν ≠ 0 → ν - 1 ∈ 𝔪 → d (Ideal.span {ν}) = 1) ∧ ∃ n : ℕ, n ≠ 0 ∧ ∀ p u (σ : K.fixingSubgroup) 𝔮, IsFrobeniusAtValuation₂ p u σ.1 → ¬ p ∣ n → PlaceLiesOverIdeal u 𝔮 → ψ σ = d 𝔮
def GaloisCharacterReciprocity₂ : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)), RayGaloisCharactersAgree K ψ d 𝔪 → ∀ u 𝔮 (σ : K.fixingSubgroup) (f : ℕ), PlaceLiesOverIdeal u 𝔮 → ¬ 𝔪 ≤ 𝔮 →
  (∀ z ∈ u, u.valuation (σ.1 z - z ^ Ideal.absNorm 𝔮 ^ f) < 1) → ψ σ = d 𝔮 ^ f
def C0 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (q : ℕ) (ζ : ℂˣ), IsTotallyComplex K → 2 ≤ q → IsOfFinOrder ζ → ∃ (ψ : _) (d : _) (m : ℕ), q.Coprime m ∧
  RayGaloisCharactersAgree K ψ d (Ideal.span {(m : 𝓞 K)}) ∧ (∀ 𝔮, Ideal.absNorm 𝔮 = q → d 𝔮 = ζ) ∧ ∀ (u : ValuationSubring Qb) (σ : K.fixingSubgroup) (f : ℕ), u.valuation (q : Qb) < 1 →
    (∀ z ∈ u, u.valuation (σ.1 z - z ^ q ^ f) < 1) → ψ σ = ζ ^ f
def C1 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)), RayGaloisCharactersAgree K ψ d 𝔪 → ∀ (K' : IntermediateField ℚ Qb) [NumberField K'], K ≤ K' → ∃ ψ' d' 𝔪', RayGaloisCharactersAgree K' ψ' d' 𝔪' ∧
  (∀ (σ : K.fixingSubgroup) (σ' : K'.fixingSubgroup), σ.1 = σ'.1 → ψ' σ' = ψ σ) ∧ ∀ u 𝔮 𝔮', PlaceLiesOverIdeal u 𝔮 → PlaceLiesOverIdeal u 𝔮' → (𝔪' ≤ 𝔮' → 𝔪 ≤ 𝔮) ∧ (d 𝔮 = 1 → d' 𝔮' = 1)
def C2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ν : 𝓞 K), (Module.finrank ℚ K).factorial ∣ n → n ≠ 0 → ∃ ν' : 𝓞 K, ν' ≠ 0 ∧ (n : 𝓞 K) ∣ ν' - ν ∧
  ∀ 𝔮 : Ideal (𝓞 K), 𝔮.IsMaximal → ν' ∈ 𝔮 → (n : 𝓞 K) ∉ 𝔮 → (Ideal.absNorm 𝔮).Prime
def C3 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (d : Ideal (𝓞 K) → ℂˣ) (𝔪 : Ideal (𝓞 K)), RayGaloisCharactersAgree K ψ d 𝔪 → ∀ l : ℕ, ψ ^ l = 1 → ∀ 𝔞, 𝔞 ≠ ⊥ → IsCoprime 𝔞 𝔪 → d 𝔞 ^ l = 1
def AuxiliaryPrimeCharacterProperty (Ω : Type) [Field Ω] [Algebra ℚ Ω] (l : ℕ) : Prop := ∀ (K : IntermediateField ℚ Ω) [NumberField K] (ψ : K.fixingSubgroup →* ℂˣ) (ζ : K) (u : ValuationSubring Ω)
  (𝔮 𝔪 : Ideal (𝓞 K)) (σ : K.fixingSubgroup) (n : ℕ), IsTotallyComplex K → IsOpen (ψ.ker : Set K.fixingSubgroup) → ψ ^ l = 1 → IsPrimitiveRoot ζ l → PlaceLiesOverIdeal u 𝔮 → ¬ 𝔪 ≤ 𝔮 →
  (∀ z, σ.1 z ∈ u ↔ z ∈ u) → ψ σ ≠ 1 → n ≠ 0 → ∃ (ν : 𝓞 K) (p k e : ℕ) (u' : _) (σ' : K.fixingSubgroup) (𝔮' 𝔞 : Ideal (𝓞 K)), ν ≠ 0 ∧ ν - 1 ∈ 𝔪 ∧ IsFrobeniusAtValuation₂ p u' σ'.1 ∧ ¬ p ∣ n ∧
    PlaceLiesOverIdeal u' 𝔮' ∧ ψ σ' ≠ 1 ∧ ¬ l ∣ k ∧ Ideal.span {ν} = 𝔮' ^ k * 𝔮 ^ e * 𝔞 ^ l
def CharacterStepImplication : Prop := C2 → C3
def CharacterLocalGlobalImplication : Prop := C0 → C1 → C3 → (∀ l : ℕ, l.Prime → AuxiliaryPrimeCharacterProperty Qb l) → GaloisCharacterReciprocity₂
structure IndefiniteQuaternionData {L : Type} [Field L] (a b : 𝓞 L) where
  τ : L →+* ℝ
  τ' : L →+* Qb
  s : ℝ
  ok : IsTotallyReal L ∧ (∀ x, (τ' x : ℂ) = τ x) ∧ s ^ 2 = τ a ∧ (∀ σ : L →+* ℝ, σ ≠ τ → σ a < 0 ∧ σ b < 0) ∧
    ∀ x : Fin 4 → 𝓞 L, x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0
section D
variable {L : Type} [Field L] [NumberField L] {a b : 𝓞 L} (q : IndefiniteQuaternionData a b)
abbrev FinitePrime₇ (L : Type) [Field L] := HeightOneSpectrum (𝓞 L)
def IsIntegralAdele₃ (r : FiniteAdelesOf₂ L) : Prop := ∀ v, r v ∈ v.adicCompletionIntegers L
def nr (y : FiniteAdelicQuaternionAlgebra (a : L) b) : FiniteAdelesOf₂ L := (y * star y).re
def IsIntegralQuaternionAt (𝔭 : FinitePrime₇ L) (y : FiniteAdelicQuaternionAlgebra (a : L) b) : Prop := ∀ i, Valued.v (co y i 𝔭) ≤ 1
def Lo (𝔭 : FinitePrime₇ L) (γ t : FiniteAdelicQuaternionAlgebra (a : L) b) : Prop := ∀ i v, (v = 𝔭 → co (t - γ) i v = 0) ∧ (v ≠ 𝔭 → co (t - 1) i v = 0)
def PlaceLiesOverPrime (u : ValuationSubring Qb) (𝔭 : FinitePrime₇ L) : Prop := ∀ c : 𝓞 L, u.valuation (q.τ' c) < 1 ↔ c ∈ 𝔭.asIdeal
def FixesPointWithAutomorphyFactor (h : ℍ) (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (j : Qb) : Prop := ∃ x g, IsRationalImage q.τ q.s x γ g ∧ g • h = h ∧ (j : ℂ) = mr q.τ b q.s x 1 0 * (h : ℂ) + mr q.τ b q.s x 1 1
def IsReciprocityElementAtPlace (h : ℍ) (u : ValuationSubring Qb) (t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) : Prop := ∃ γ j 𝔭, FixesPointWithAutomorphyFactor q h γ j ∧ PlaceLiesOverPrime q u 𝔭 ∧ IsIntegralQuaternion γ.1 ∧ u.valuation j < 1 ∧
  Valued.v (nr γ.1 𝔭) = WithZero.exp (-1 : ℤ) ∧ Lo 𝔭 γ.1 t.1
def IsQuaternionShimuraDatum (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) : Prop := (∀ z, z ∈ S.Z ↔ ∃ r, z.1 = algebraMap (FiniteAdelesOf₂ L) _ r) ∧ (∀ d, d ∈ S.De ↔ ∃ x γ, IsRationalImage q.τ q.s x γ d.2 ∧ γ⁻¹ * d.1 ∈ S.Z) ∧
  (∀ N y, y ∈ S.V N ↔ IsQuaternionUnitOneModLevel (3 * N) y) ∧ (∀ c, c ∈ S.L ↔ c ∈ q.τ'.range) ∧ ∀ h u, (∃ t, IsReciprocityElementAtPlace q h u t) → IsReciprocityElementAtPlace q h u (S.pi h u)
def HeckeCosetAt (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (N : ℕ+) (𝔭 : FinitePrime₇ L) : Set (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ :=
  {x | ∃ t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ, t⁻¹ * x ∈ S.U N ∧ Lo 𝔭 t.1 t.1 ∧ IsIntegralQuaternionAt 𝔭 t.1 ∧ Valued.v (nr t.1 𝔭) = WithZero.exp (-1 : ℤ)}
def LocalCommutingElements (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (𝔭 : FinitePrime₇ L) (ρ : FiniteAdelesOf₂ L) (f : ℤ) : Set (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ := {t | Commute t γ ∧ (∀ i v, v ≠ 𝔭 → co (t.1 - 1) i v = 0) ∧
  (t.1 - 1) * (γ.1 - algebraMap _ _ ρ) = 0 ∧ Valued.v (nr t.1 𝔭) = WithZero.exp (-f)}
def IsCMPointLocalData (h : ℍ) (γ : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (j : Qb) (𝔭 : FinitePrime₇ L) (ρ : FiniteAdelesOf₂ L) (u : ValuationSubring Qb) : Prop := FixesPointWithAutomorphyFactor q h γ j ∧ (j : ℂ).im ≠ 0 ∧
  ∀ c d : L, u.valuation (q.τ' c * j + q.τ' d) < 1 ↔ Valued.v ((algebraMap L _ c * ρ + algebraMap L _ d : FiniteAdelesOf₂ L) 𝔭) < 1
def IsCMFieldEmbedding (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (h : ℍ) (e : S.E h →+* FiniteAdelicQuaternionAlgebra (a : L) b) : Prop := ∀ γ j, FixesPointWithAutomorphyFactor q h γ j ↔ ∃ hj, γ.1 = e ⟨j, hj⟩
end D
def IsLevelSubgroupSystem {G : Type} [Group G] (V : ℕ+ → Subgroup G) : Prop := (∀ N N', N ∣ N' → V N' ≤ V N ∧ (V N').relIndex (V N) ≠ 0) ∧ (∀ N x, ∃ N', ∀ y ∈ V N', x * y * x⁻¹ ∈ V N) ∧
  (∀ y, (∀ N, y ∈ V N) → y = 1) ∧ ∀ y : ℕ+ → G, (∀ N N', N ∣ N' → (y N)⁻¹ * y N' ∈ V N) → ∃ x, ∀ N, (y N)⁻¹ * x ∈ V N
def IsTopologyOfLevelSubgroups {G : Type} [Group G] [TopologicalSpace G] (V : ℕ+ → Subgroup G) : Prop := IsTopologicalGroup G ∧ T2Space G ∧ (∀ s ∈ 𝓝 (1 : G), ∃ N, (V N : Set G) ⊆ s) ∧
  ∀ N, IsCompact (V N : Set G) ∧ IsOpen (V N : Set G)
def LevelTopologyExists : Prop := ∀ (G : Type) [Group G] (V : ℕ+ → Subgroup G), IsLevelSubgroupSystem V → ∃ _ : TopologicalSpace G, IsTopologyOfLevelSubgroups V
def FiniteAdeleProperties : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ r : FiniteAdelesOf₂ L, (∃ k : ℕ, k ≠ 0 ∧ IsIntegralAdele₃ (k • r)) ∧ ((∀ k : ℕ+, ∃ z, IsIntegralAdele₃ z ∧ r = (k : ℕ) • z) → r = 0) ∧
    (IsIntegralAdele₃ r → ∀ k : ℕ, k ≠ 0 → ∃ (c : 𝓞 L) (z : FiniteAdelesOf₂ L), IsIntegralAdele₃ z ∧ r = algebraMap L _ (c : L) + k • z) ∧
    (∀ c : L, (∀ v, Valued.v (r v) ≤ Valued.v ((algebraMap L (FiniteAdelesOf₂ L) c) v)) → ∃ z, IsIntegralAdele₃ z ∧ r = algebraMap L _ c * z) ∧ ∀ 𝔭, ∃ z : FiniteAdelesOf₂ L, z 𝔭 = r 𝔭 ∧ ∀ v ≠ 𝔭, z v = 0) ∧
  (∀ c : L, IsIntegralAdele₃ (algebraMap L (FiniteAdelesOf₂ L) c) ↔ IsIntegral ℤ c) ∧
  ∀ r : ℕ+ → FiniteAdelesOf₂ L, (∀ N N', N ∣ N' → ∃ z : FiniteAdelesOf₂ L, IsIntegralAdele₃ z ∧ r N' - r N = (N : ℕ) • z) → ∃ x, ∀ N, ∃ z : FiniteAdelesOf₂ L, IsIntegralAdele₃ z ∧ x - r N = (N : ℕ) • z
def OrderPigeonhole : Prop := ∀ (A : Type) [Ring A] (R : Subring A), Module.Finite ℤ R → IsDomain R → CharZero R → (∀ (k : ℕ) (y : A), k ≠ 0 → ∃ x ∈ R, ∃ z, y = x + k • z) →
  ∃ C : ℕ, C ≠ 0 ∧ ∀ (y y' : A) (k : ℕ), k ≠ 0 → y * y' = k → IsLeftRegular y → ∃ z z', y * z ∈ R ∧ y * z ≠ 0 ∧ z * z' = C
def ProjectiveLineLabelling : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ (la : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin (p + 1)) (ac : GL (Fin 2) (ZMod p) →* Equiv.Perm (Fin (p + 1))),
  (∀ g, (∃ c : ZMod p, g.1 = c • 1) → ac g = 1) ∧ (∀ g g' i, ac g i = i → ac g' i = i → (g * g' * g⁻¹ * g'⁻¹).1.trace = 2) ∧
  ∀ A, A ≠ 0 → A.det = 0 → (∀ g, la (g.1 * A) = ac g (la A) ∧ la (A * g.1) = la A) ∧ ∀ A', A' ≠ 0 → A'.det = 0 → (la A = la A' ↔ A.adjugate * A' = 0)
def QuaternionAtDegreeOnePrime : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (p : ℕ) (𝔭 : FinitePrime₇ L), p.Prime → Ideal.absNorm 𝔭.asIdeal = p → 2 * a * b ∉ 𝔭.asIdeal →
  ∃ (R : Subring (FiniteAdelicQuaternionAlgebra (a : L) b)) (ρ : R →+* Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ y, y ∈ R ↔ IsIntegralQuaternionAt 𝔭 y) ∧ ∀ y : R, (ρ y = 0 ↔ ∀ i, Valued.v (co y.1 i 𝔭) < 1) ∧
    ((ρ y).det = 0 ↔ Valued.v (nr y.1 𝔭) < 1) ∧ ((ρ y).trace = 0 ↔ Valued.v (co y.1 0 𝔭) < 1) ∧ ∀ y' : R, y'.1 = star y.1 → ρ y' = (ρ y).adjugate
def I0 : Prop := (∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b), ∃ S, IsQuaternionShimuraDatum q S) ∧ Nonempty (IndefiniteQuaternionData (3 : 𝓞 ℚ) (-1))
def I1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → IsLevelSubgroupSystem S.V ∧ ∀ N, ∀ y ∈ S.V N, y ^ 3 ∈ S.V (3 * N) ∧ ∀ x ∈ S.V 1, x * y * x⁻¹ ∈ S.V N
def I2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → S.Z = Subgroup.center _ ∧ (∀ γ ∈ S.Z, (γ, -1) ∈ S.De) ∧ ∀ d ∈ S.De, (d.1 ∈ S.Z ↔ d.2 = 1 ∨ d.2 = -1) ∧
  ∀ y N, ((∀ m : ℕ, y⁻¹ * d.1 * y ∈ S.U (3 ^ m * N)) → d.1 ∈ S.Z) ∧ (y⁻¹ * d.1 * y ∈ S.U N → IsOfFinOrder d.2 → d.1 ∈ S.Z)
def I3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ N y, Fr (S.ComponentFuchsianGroup N y)
def I4 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ C : ℕ, C ≠ 0 → ∃ R : Finset (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ, ∀ y : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ, IsIntegralQuaternion (C • y.1) → IsIntegralQuaternion (C • (y⁻¹).1) → ∃ r ∈ R, r⁻¹ * y ∈ S.V 1
def I5 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∃ R : Finset _, ∀ y, ∃ r ∈ R, ∃ d ∈ S.De, r⁻¹ * d.1 * y ∈ S.V 1
def CMFieldFinite : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ h, S.IsCMPoint h → FiniteDimensional ℚ (S.E h) ∧ IsTotallyComplex (S.E h) ∧ (S.W h).relIndex S.L.fixingSubgroup = 2 ∧ ∃ e, IsCMFieldEmbedding q S h e ∧
  (∀ ν ≠ 0, IsUnit (e ν)) ∧ (∃ k : ℕ, k ≠ 0 ∧ ∀ ν, IsIntegral ℤ ν → IsIntegralQuaternion (k • e ν)) ∧ (∀ s, s ∈ S.PointStabilizerSet h ↔ ∃ γ j, FixesPointWithAutomorphyFactor q h γ j ∧ γ⁻¹ * s ∈ S.Z) ∧
  ∀ γ j, FixesPointWithAutomorphyFactor q h γ j → (j : ℂ).im ≠ 0 → S.E h = S.L ⊔ IntermediateField.adjoin ℚ {j} ∧ ∀ t, (t ∈ S.StabilizerCentralizer h ↔ Commute t γ) ∧ (t ∈ S.StabilizerCentralizer h ↔ ∃ r r' : FiniteAdelesOf₂ L, t.1 = algebraMap _ _ r + r' • γ.1)
def I6 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ h, S.IsCMPoint h → ∃ R : Finset _, ∀ t ∈ S.StabilizerCentralizer h, ∃ r ∈ R, ∃ s ∈ S.PointStabilizerSet h, r⁻¹ * s * t ∈ S.V 1
def I7 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ h : ℍ, ∃ C : Set ℍ, IsCompact C ∧ {z | z ∈ C ∧ ∃ d ∈ S.De, d.2 • h = z}.Infinite
def I8 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∃ h h', S.IsCMPoint h ∧ S.IsCMPoint h' ∧ S.E h ≠ S.E h'
def I9 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ x : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ × SL(2, ℝ), (∀ d ∈ S.De, x * d * x⁻¹ ∈ S.De) → x ∈ S.De
def RationalPointApproximation₂ : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ N y, ∃ d ∈ S.De, ∃ d' ∈ S.De, ∃ c ≠ (1 : L), y⁻¹ * d.1 * y ∈ S.V N ∧ y⁻¹ * d'.1 * y ∈ S.V N ∧
  co (d.1 * d'.1 * d.1⁻¹ * d'.1⁻¹).1 0 = algebraMap L _ c
def QuaternionDatumNeighbourSets : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∀ N (Y : Finset (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), ∃ n : ℕ, n ≠ 0 ∧ ∀ (p : ℕ) (𝔭 : FinitePrime₇ L), p.Prime → ¬ p ∣ n → Ideal.absNorm 𝔭.asIdeal = p → S.IsHeckeNeighbourSet N p (Y : Set (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (HeckeCosetAt S N 𝔭)
def QuaternionShimuraDatumProperty : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → (∀ p u σ, IsFrobeniusAtValuation₂ p u σ → σ ∈ S.L.fixingSubgroup → ∃ 𝔭, PlaceLiesOverPrime q u 𝔭 ∧ Ideal.absNorm 𝔭.asIdeal = p) ∧ ∀ N h y, S.IsCMPoint h → ∃ n : ℕ, n ≠ 0 ∧
  ∀ p u 𝔭, ∀ σ ∈ S.W h, IsFrobeniusAtValuation₂ p u σ → ¬ p ∣ n → PlaceLiesOverPrime q u 𝔭 → IsReciprocityElementAtPlace q h u (S.pi h u) ∧ S.IsCMPointWithNeighbourElement N p u (HeckeCosetAt S N 𝔭) h y
def QuaternionDatumAdmissible : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ), IsQuaternionShimuraDatum q S → ∃ _ : TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ, S.Ok
def L1 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) [TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ], IsQuaternionShimuraDatum q S → S.Ok → ∀ h γ j 𝔭 ρ u, IsCMPointLocalData q h γ j 𝔭 ρ u → S.IsCMPoint h ∧ PlaceLiesOverPrime q u 𝔭 ∧ (∀ f, IsCompact (LocalCommutingElements γ 𝔭 ρ f) ∧ ∀ f', ∀ t ∈ LocalCommutingElements γ 𝔭 ρ f, ∀ t' ∈ LocalCommutingElements γ 𝔭 ρ f', t * t'⁻¹ ∈ LocalCommutingElements γ 𝔭 ρ (f - f')) ∧
  (∀ σ ∈ S.L.fixingSubgroup, (∀ z ∈ u, σ z ∈ u) → σ ∈ S.W h) ∧ (∀ 𝔮 : Ideal (𝓞 (S.E h)), PlaceLiesOverIdeal u 𝔮 → Nat.card (_ ⧸ 𝔮) = Ideal.absNorm 𝔭.asIdeal ∧ ∃ ν ∈ 𝔮, ∃ γ', FixesPointWithAutomorphyFactor q h γ' ((ν : S.E h) : Qb) ∧ Valued.v (nr γ'.1 𝔭) = WithZero.exp (-1 : ℤ)) ∧
  ∀ γ' j' (t : (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) (c c' : L), FixesPointWithAutomorphyFactor q h γ' j' → Lo 𝔭 γ'.1 t.1 → u.valuation j' = u.valuation (q.τ' c) → nr γ'.1 = algebraMap L _ (c * c') →
    ∃ z ∈ S.Z, z * t ∈ LocalCommutingElements γ 𝔭 ρ (WithZero.log (𝔭.valuation L (c' / c)))
def L2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) [TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ], IsQuaternionShimuraDatum q S → S.Ok → ∀ N h (χ : S.StabilizerCentralizer h →* ℂˣ) 𝔭 e, S.IsCMPoint h → IsCMFieldEmbedding q S h e → (∀ t : S.StabilizerCentralizer h, S.LevelEquivalent N h t h 1 → χ t = 1) →
  (∀ (ν : 𝓞 (S.E h)) (t : S.StabilizerCentralizer h), Lo 𝔭 (e ν) t.1.1 → Valued.v (nr (e ν) 𝔭) = 1 → χ t = 1) → ∃ (d : Ideal (𝓞 (S.E h)) → ℂˣ) (m : 𝓞 L), m ∉ 𝔭.asIdeal ∧ IsOfFinOrder d ∧
    (∀ 𝔞 𝔟, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → d (𝔞 * 𝔟) = d 𝔞 * d 𝔟) ∧ (∀ ν z : 𝓞 (S.E h), ν ≠ 0 → ((ν : S.E h) : Qb) - 1 = q.τ' m * ((z : S.E h) : Qb) → d (Ideal.span {ν}) = 1) ∧
    ∀ (v : FinitePrime₇ L) (𝔮 : Ideal (𝓞 (S.E h))) (ν : 𝓞 (S.E h)) (t : S.StabilizerCentralizer h) u, m ∉ v.asIdeal → PlaceLiesOverPrime q u v → PlaceLiesOverIdeal u 𝔮 → ν ∈ 𝔮 → Valued.v (nr (e ν) v) = WithZero.exp (-1 : ℤ) → Lo v (e ν) t.1.1 → d 𝔮 = χ t
def L3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (q : IndefiniteQuaternionData a b) (S : ShimuraDatum (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ) [TopologicalSpace (FiniteAdelicQuaternionAlgebra (a : L) b)ˣ], IsQuaternionShimuraDatum q S → S.Ok → ∀ h γ j 𝔭 ρ u r (f : ℕ), IsCMPointLocalData q h γ j 𝔭 ρ u → IsReciprocityMap S h r → ∀ σ ∈ S.L.fixingSubgroup,
  (∀ z ∈ u, u.valuation (σ z - z ^ Ideal.absNorm 𝔭.asIdeal ^ f) < 1) → σ ∈ S.W h ∧ ∃ t ∈ LocalCommutingElements γ 𝔭 ρ f, ∀ N y, S.LevelEquivalent N h (r σ * y) h (t * y)
def CanonicalModelFirstImplication : Prop := FiniteAdeleProperties → I1
def CanonicalModelSecondImplication : Prop := FiniteAdeleProperties → I2
def CanonicalModelThirdImplication : Prop := Fuchs.A3 → Fuchs.QuaternionCongruenceUnitsFuchsian → FiniteAdeleProperties → I1 → I2 → I3
def CanonicalModelFourthImplication : Prop := FiniteAdeleProperties → I4
def CanonicalModelFifthImplication : Prop := FiniteAdeleProperties → OrderPigeonhole → I4 → I5
def CanonicalModelSixthImplication : Prop := FiniteAdeleProperties → OrderPigeonhole → I4 → CMFieldFinite → I6
def CanonicalModelEighthImplication : Prop := DegreeOneFrobeniusDense → CMFieldFinite → I8
def ImplicationOfRationalPointApproximation : Prop := FiniteAdeleProperties → ProjectiveLineLabelling → QuaternionAtDegreeOnePrime → RationalPointApproximation₂ → QuaternionDatumNeighbourSets
def ISOf : Prop := FiniteAdeleProperties → CMFieldFinite → QuaternionShimuraDatumProperty
def CanonicalModelCombinedImplication : Prop := LevelTopologyExists → I1 → I2 → I3 → I5 → CMFieldFinite → I6 → I7 → I8 → I9 → QuaternionDatumNeighbourSets → QuaternionShimuraDatumProperty → QuaternionDatumAdmissible
def CanonicalModelSeventhImplication : Prop := FiniteAdeleProperties → I4 → CMFieldFinite → L1
def CanonicalModelEighthImplication₂ : Prop := FiniteAdeleProperties → T0 → CMFieldFinite → L2
def CanonicalModelNinthImplication : Prop := FiniteAdeleProperties → T0 → CMFieldFinite → QuaternionShimuraDatumProperty → GaloisCharacterReciprocity₂ → L1 → L2 → L3
def CanonicalModelTenthImplication : Prop := FiniteAdeleProperties → I1 → I2 → I3 → RationalPointApproximation₂
def CMOf : Prop := Fuchs.OrdersValuesRootsChainRule → I0 → QuaternionDatumAdmissible → TowerAutomorphismStatement → L1 → L3 → Fuchs.CanonicalModelReciprocity
def CMLocalDataExampleAtFive : Prop := ∃ (q : IndefiniteQuaternionData (3 : 𝓞 ℚ) (-1)), ∃ h γ j 𝔭 ρ u, ∃ σ : AbsoluteGaloisGroupRationals, IsCMPointLocalData q h γ j 𝔭 ρ u ∧ Ideal.absNorm 𝔭.asIdeal = 5 ∧ IsFrobeniusAtValuation₂ 5 u σ
def CanonicalModelConjunction : Prop := AlmostAllPrimesValuationProperty ∧ ComplexAutExtendRestrict ∧ M0 ∧ T0 ∧ LA ∧ SeparationImplication₂ ∧ I0 ∧ CMLocalDataExampleAtFive ∧ (DegreeOneFrobeniusDense → QuaternionDatumAdmissible) ∧ (DegreeOneFrobeniusDense → (∀ l : ℕ, l.Prime → AuxiliaryPrimeCharacterProperty Qb l) → TowerAutomorphismStatement → Fuchs.CanonicalModelReciprocity)
end PadicSections.G.ShimuraCanonicalModel
