import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.Statement
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
section
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL LocalHarmonicAnalysis SymmetricPowerDeduction.Loc
abbrev Pl (K : Type) [Field K] [NumberField K] := AdelicSymplecticBasics.Pl K
section anyK
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def Sat (π : Cusp K (Fin n)) (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) : Prop := ∀ v ∉ S, HeckeM (π.loc v) (α v)
def eul (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) : ℂ := ∏ i, ∏ j, (1 - α i * β j * x)
def IsPartialRankinSelbergL (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) (β : Pl K → Fin m → ℂ) (L : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 < s.re →
  HasProd (fun v : {v // v ∉ S} => (eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L s)
def Poly (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ N
def Du (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (t : ℝ) : Prop := ∃ h : n = m, π'.twAbs (t * Complex.I) = h ▸ π.dual
end anyK
def JacquetShalikaBound₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) S α, 0 < n → π.Unitary → Sat π S α →
  (∀ v ∉ S, ∀ i, ‖α v i‖ ^ 2 < SymplecticTransfer.qv v) ∧ ∀ s : ℝ, 1 < s →
    Summable fun x : {v // v ∉ S} × ℕ => ‖∑ i, α x.1 i ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s)) / (x.2 + 1)
def Part : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) S α β,
  0 < n → 0 < m → π.Unitary → π'.Unitary → Sat π S α → Sat π' S β →
  ((∀ t, ¬ Du π π' t) → ∃ L, Differentiable ℂ L ∧ Poly L ∧ IsPartialRankinSelbergL S α β L ∧ ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧
  ∀ t, Du π π' t → ∃ f L, Differentiable ℂ f ∧ Poly f ∧ IsPartialRankinSelbergL S α β L ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s
section FE
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n m : ℕ}
def AreFiniteLocalFactors (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ) : Prop :=
  ∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (P v) (Pd v) (ε v)
def HasEulerProductFarRight (P : Pl k → Polynomial ℂ) (Q f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a,
  HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a ∧ f s = Q s * a
def Gam (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (a b : ℂ → ℂ) : Prop := Differentiable ℂ a ∧ Differentiable ℂ b ∧
  a ≠ 0 ∧ b ≠ 0 ∧ ∀ P Pd ε, AreFiniteLocalFactors π π' P Pd ε → ∃ f g Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ Q ∧
    Q ≠ 0 ∧ HasEulerProductFarRight P Q f ∧ HasEulerProductFarRight Pd (fun s => Q (1 - s)) g ∧ ∀ s, f s * b s = a s * (∏ᶠ v, ε v s) * g (1 - s)
variable {k : Type} [Field k] [NumberField k]
def SameInf (π₁ π₂ : Cusp k (Fin n)) : Prop := (∀ w, ∃ M, ShintaniLocalBaseChange.Comp (jR w) π₁.1 M ∧ ShintaniLocalBaseChange.Comp (jR w) π₂.1 M) ∧
  ∀ w, ∃ M, ShintaniLocalBaseChange.Comp (jC w) π₁.1 M ∧ ShintaniLocalBaseChange.Comp (jC w) π₂.1 M
def Ind (π : Cusp k (Fin n)) (e : RP k → Fin n → ℕ) (u : RP k → Fin n → ℂ) (l : CP k → Fin n → ℤ) (z : CP k → Fin n → ℂ) : Prop :=
  (∀ w, ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e w i) (u w i)), IsGK P ∧ Maps (jR w) P π.1) ∧
  ∀ w, ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) (z w i)), IsGK P ∧ Maps (jC w) P π.1
def MaassInf (π : Cusp k (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ) : Prop :=
  Ind π (fun _ _ => e) (fun _ => ![u₁, u₂]) (fun _ _ => 0) fun _ => ![u₁, u₂]
def SgnInf (χ : Cusp k (Fin 1)) (e : RP k → ℕ) : Prop := Ind χ (fun w _ => e w) 0 0 0
def iR (e : ℕ) (s : ℂ) : ℂ := (Complex.Gammaℝ (s + (e % 2 : ℕ)))⁻¹
def iC (l : ℤ) (s : ℂ) : ℂ := (Complex.Gammaℂ (s + (l.natAbs : ℂ) / 2))⁻¹
end FE
def Ent : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) P Pd ε, 0 < n → 0 < m →
  π.Unitary → π'.Unitary → AreFiniteLocalFactors π π' P Pd ε → ((∀ t, ¬ Du π π' t) → ∃ f, Differentiable ℂ f ∧ Poly f ∧ HasEulerProductFarRight P 1 f) ∧
  ∀ t, Du π π' t → ∃ f, Differentiable ℂ f ∧ Poly f ∧ f (1 + t * Complex.I) ≠ 0 ∧ HasEulerProductFarRight P (fun s => s - 1 - t * Complex.I) f
def GlobalFunctionalEquation₂ : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)), 0 < n → 0 < m →
  π.Unitary → π'.Unitary → ∃ a b, ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → Gam π₁ π₁' a b
def GodementJacquetGammaFactor : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) e u l z e' u' l' z' a b,
  0 < n → π.Unitary → χ.Unitary → Ind π e u l z → Ind χ e' u' l' z' → Gam π χ a b → ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
    a s * ((∏ w, ∏ i, iR (e w i + e' w 0) (1 - s - (u w i + u' w 0))) * ∏ w, ∏ i, iC (l w i + l' w 0) (1 - s - (z w i + z' w 0))) =
      c * b s * ((∏ w, ∏ i, iR (e w i + e' w 0) (s + (u w i + u' w 0))) * ∏ w, ∏ i, iC (l w i + l' w 0) (s + (z w i + z' w 0)))
def GJ1 : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π : Cusp K.K (Fin n)) (χ : Cusp K.K (Fin 1)) a b, 0 < n →
  π.Unitary → χ.Unitary → Gam π χ a b → ∀ s,
    a s * ∏ w, ParameterLFactorInv (dualP (tR π χ w)) (1 - s) = b s * ∏ w, parameterEpsilon (tR π χ w) s * ParameterLFactorInv (tR π χ w) s
def ArchMultiplicativityGLnGL2 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin 2)) (χ : Cusp k (Fin 1))
  e u₁ u₂ a b a₁ b₁, 3 ≤ n → ρ.Unitary → π.Unitary → χ.Unitary → MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → SgnInf χ (fun _ => e) →
  Gam ρ π a b → Gam ρ χ a₁ b₁ → ∀ s, a s * (b₁ (s + u₁) * b₁ (s + u₂)) = b s * (a₁ (s + u₁) * a₁ (s + u₂))
def Pole : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin 2)) (χ : Cusp k (Fin 1)) e
  (ν : ℝ) (x : ℂ) a₁ b₁ P Pd ε f, 3 ≤ n → ρ.Unitary → π.Unitary → χ.Unitary → MaassInf π e ν (-ν) → 0 < ν → ν < 1 / 2 →
  SgnInf χ (fun _ => e) → Gam ρ χ a₁ b₁ → 0 < meromorphicOrderAt (a₁ / b₁) x → 0 < x.re → 1 / 2 < x.re + 2 * ν →
  AreFiniteLocalFactors ρ π P Pd ε → Differentiable ℂ f → HasEulerProductFarRight P 1 f → f (x + ν) = 0
def SymmetricSquareLowerBound {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ} (ψ : SymplecticTransfer.GlobalAddCharacter F S0)
    (φ : SymplecticTransfer.Datum F S0 n b0) : Prop := ∀ (T : Finset (SymplecticTransfer.Pf F S0)) (χ : ∀ v, (φ.fam v).Z),
  (∀ v ∉ T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v)) → ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1, s - 1 ≤ δ *
    ‖∏' v : {v // v ∉ T}, (SymplecticTransfer.iSym ((φ.fam v.1).y (χ v.1) (φ.z v.1)) ((SymplecticTransfer.qv v.1.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖
def Avg : Prop := ∀ (ι : Type) (D l : ℕ) (q : ι → ℝ) (y : ι → Fin D → ℂ) (z : ι → ℂ), l.Prime → (D + 2) ^ 2 < l →
  (∀ v, 2 ≤ q v) → (∀ v i, ‖y v i‖ = 1) → (∀ v, z v ^ l = 1) → {v | z v ≠ 1}.Infinite → (∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) →
  (∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, q v ^ (-s) ≤ Real.log (s - 1)⁻¹ + C) →
  (∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, q v ^ (-s) ≤ (l : ℝ)⁻¹ * Real.log (s - 1)⁻¹ + C) →
  ∃ r : ℕ, {v | ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Infinite ∧ ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1,
    s - 1 ≤ δ * ‖∏' v, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹‖
def Dens : Prop := ∀ (K : Type) [Field K] [NumberField K] (S T : Finset (Pl K)) (ϖ : ∀ v : Pl K, (AdelicSymplecticBasics.Fv K v)ˣ) (a : Pl K → ℤ),
  S ⊆ T → (∀ v, ‖(ϖ v : AdelicSymplecticBasics.Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹) → (∃ v ∈ S, a v ≠ 0) → ∃ χ : Hecke K, IsOfFinOrder χ.χ ∧
    (∀ x, χ.χ (x, 1) = 1) ∧ (∀ v ∈ T, ∀ x : (AdelicSymplecticBasics.Fv K v)ˣ, ‖(x : AdelicSymplecticBasics.Fv K v)‖ = 1 → χ.χ (localIdeleEmbedding₂ v x) = 1) ∧
    ∏ v ∈ S, χ.χ (localIdeleEmbedding₂ v (ϖ v)) ^ a v ≠ 1
def Nice' {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ} (ψ : SymplecticTransfer.GlobalAddCharacter F S0)
    (m : SymplecticTransfer.SymplecticMeasureData F S0 n) (σ0 : SymplecticTransfer.Sigma0 F S0 n κ) (ℒ : SymplecticTransfer.LT S0 n) (φ : SymplecticTransfer.Datum F S0 n b0) : Prop :=
  ∀ σ 𝒲, SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.IsComp ψ m σ 𝒲 → ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧
    (∀ a b : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧ ∀ s : ℂ, b0 + 2 ≤ s.re →
    E s = ∏' v, (SymplecticTransfer.iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i)⁻¹ ∧
    Ed s = ∏' v, (SymplecticTransfer.iLd ℒ (𝒲 v) (φ.fam v) fun i => s - φ.z v i)⁻¹ ∧
    E (1 - s) = LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (1 - s) * (∏ᶠ v, SymplecticTransfer.eps ℒ (𝒲 v) (φ.fam v) fun i => 1 - s + φ.z v i) * Ed s
def ArchimedeanComponentProperty : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| < 1 / 2) ∧ ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| < 1 / 2
def CrudeArchimedeanBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), π.Unitary →
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| ≤ n / 2) ∧ ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| ≤ n / 2
def H0 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π₁ π₂ : Cusp K (Fin n)),
  π₁.Unitary → π₂.Unitary → (∀ τ, π₁.inf τ = π₂.inf τ) → (∀ τ, (π₁.inf τ).Nodup ∧ ∀ p ∈ π₁.inf τ, ∀ p' ∈ π₁.inf τ,
    p ≠ p' → 2 * (n : ℝ) < |p.re - p'.re|) → SameInf π₁ π₂
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π₁ π₂ : Cusp K (Fin n)),
  π₁.Unitary → π₂.Unitary → (∀ τ, π₁.inf τ = π₂.inf τ) → (∀ τ, (π₁.inf τ).Nodup ∧ ∀ p ∈ π₁.inf τ, ∀ p' ∈ π₁.inf τ,
    p ≠ p' → 2 ≤ |p.re - p'.re|) → SameInf π₁ π₂
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π₁ π₂ : Cusp K (Fin n)),
  π₁.Unitary → π₂.Unitary → (∀ τ, π₁.inf τ = π₂.inf τ) → SameInf π₁ π₂
def H3 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (π π' : Cusp k (Fin n)), 0 < n →
  π.Unitary → π'.Unitary → (∀ (χ : Cusp k (Fin 1)) a b a' b', χ.Unitary → Gam π χ a b → Gam π' χ a' b' →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, a s * b' s = c * a' s * b s) → SameInf π π'
def LocalFactorsHaveNoPoles₂ : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) P Pd ε, 0 < n → 0 < m →
  π.Unitary → π'.Unitary → AreFiniteLocalFactors π π' P Pd ε → ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0
def Sha : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K) (ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle), 0 < n → Continuous ψ → ψ ≠ 1 →
  (π.loc v).Good ∧ Generic (π.loc v) ψ
def FiniteSegmentExponentBound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : Pl k) (β : SymplecticTransfer.Blocks n)
  (Δ : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) v)) (t : Fin β.r → ℝ), 0 < n → π.Unitary →
  (∀ i, ∃ (m : ℕ) (σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) v)) (l : ℕ), AutomorphicRepresentationsGL.IsSeg σ l (AutomorphicRepresentationsGL.reindexToFin (Δ i)) ∧ AutomorphicRepresentationsGL.HasCentralExponent₄ σ (t i)) →
  AutomorphicRepresentationsGL.IsIsomorphicRep (π.loc v) (AutomorphicRepresentationsGL.parabolicProduct β Δ) → ∀ i, |t i| < 1 / 2
example (K : SymmetricPowerDeduction.TotallyRealSubfield) {n m} (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε : AreFiniteLocalFactors π π' P Pd ε ↔ AutomorphicRepresentationsGL.AreRankinSelbergLocalFactors π π' P Pd ε := Iff.rfl
end RankinSelbergTheory
end
end
section
open NumberField
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
def Pole' : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin 2))
  (χ : Cusp k (Fin 1)) e (ν : ℝ) (x : ℂ) a₁ b₁ P Pd ε f, 3 ≤ n → ρ.Unitary → π.Unitary → χ.Unitary →
  (MaassInf π e ν (-ν) ∨ MaassInf π e (-ν) ν) → 0 < ν → ν < 1 / 2 →
  SgnInf χ (fun _ => e) → Gam ρ χ a₁ b₁ → 0 < meromorphicOrderAt (a₁ / b₁) x → 0 < x.re → 1 / 2 < x.re + 2 * ν →
  AreFiniteLocalFactors ρ π P Pd ε → Differentiable ℂ f → HasEulerProductFarRight P 1 f → f (x + ν) = 0
theorem Pole'.pole (h : Pole') : Pole := fun k _ _ n ρ π χ e ν x a b P Pd ε f h1 h2 h3 h4 h5 =>
  h k n ρ π χ e ν x a b P Pd ε f h1 h2 h3 h4 (.inl h5)
end RankinSelbergTheory
end
end
section
open Filter Topology
noncomputable section
namespace RankinSelbergTheory
theorem neg_log_norm_one_sub_bounds {a : ℂ} {x : ℝ} (h : ‖a‖ = x) (hx : x ≤ 1 / 2) :
    1 - a ≠ 0 ∧ -x ≤ -Real.log ‖1 - a‖ ∧ -Real.log ‖1 - a‖ ≤ x + 2 * x ^ 2 ∧ ‖(1 - a)⁻¹ - 1‖ ≤ 2 * x := by
  have x0 : 0 ≤ x := h ▸ norm_nonneg _
  have l : 1 - x ≤ ‖1 - a‖ := by have := norm_sub_norm_le 1 a; rwa [norm_one, h] at this
  have u : ‖1 - a‖ ≤ 1 + x := by have := norm_sub_le 1 a; rwa [norm_one, h] at this
  have p : 0 < ‖1 - a‖ := by linarith
  have ne := norm_pos_iff.1 p
  refine ⟨ne, by linarith [Real.log_le_sub_one_of_pos p], ?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos (inv_pos.2 p)
    rw [Real.log_inv] at this
    have : ‖1 - a‖⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ p]
      calc (1 : ℝ) ≤ (1 + x + 2 * x ^ 2) * (1 - x) := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx)]
        _ ≤ _ := by gcongr
    linarith
  · have : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp; ring
    rw [this, norm_div, div_le_iff₀ p, h]; nlinarith
theorem le_sum_neg_log_norm_one_sub_rootOfUnity {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) {z y : ℂ} (hz : z ^ l = 1) {x : ℝ} (h : ‖y‖ = x) (hx : x ≤ 1 / 2) :
    -((if z = 1 then l * x else 0) + x ^ 2) ≤ ∑ r ∈ Finset.range l, -Real.log ‖1 - z ^ (2 * r) * y‖ := by
  have x0 : 0 ≤ x := h ▸ norm_nonneg _
  have nz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hl.ne_zero
  have na : ∀ r, ‖z ^ (2 * r) * y‖ = x := fun r => by simp [nz, h]
  split_ifs with c
  · have := Finset.sum_le_sum fun r (_ : r ∈ Finset.range l) => (neg_log_norm_one_sub_bounds (na r) hx).2.1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    nlinarith [sq_nonneg x]
  · have : Fact l.Prime := ⟨hl⟩
    have p : IsPrimitiveRoot z l := orderOf_eq_prime hz c ▸ IsPrimitiveRoot.orderOf z
    have p2 := p.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hl).2 h2.symm)
    have e := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod p2 hl.pos (rfl : y ^ l = y ^ l))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod,
      one_pow, ← pow_mul] at e
    rw [Finset.sum_neg_distrib, ← Real.log_prod fun r _ => norm_ne_zero_iff.2 (neg_log_norm_one_sub_bounds (na r) hx).1, ← norm_prod, ← e]
    have b : x ^ l ≤ x ^ 2 := pow_le_pow_of_le_one x0 (by linarith) hl.two_le
    have := (neg_log_norm_one_sub_bounds (a := y ^ l) (x := x ^ l) (by rw [norm_pow, h]) (by nlinarith)).2.1
    linarith
theorem bad_le {ι : Type} {D l : ℕ} {y : ι → Fin D → ℂ} {z : ι → ℂ} (hl : l.Prime) (h2 : l ≠ 2) (hz : ∀ v, z v ^ l = 1)
    (hi : {v | z v ≠ 1}.Infinite) (B : Finset ℕ) (hB : ∀ r ∈ B, r < l ∧ {v | ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Finite) :
    B.card ≤ D := by
  obtain ⟨v, hv, hv'⟩ := (hi.diff (B.finite_toSet.biUnion fun r hr => (hB r hr).2)).nonempty
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_forall, not_not, Finset.mem_coe] at hv'
  choose f hf using hv'
  have : Fact l.Prime := ⟨hl⟩
  have p : IsPrimitiveRoot (z v) l := orderOf_eq_prime (hz v) hv ▸ IsPrimitiveRoot.orderOf (z v)
  have p2 := p.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hl).2 h2.symm)
  have := Fintype.card_le_of_injective (fun r : B => f r.1 r.2) fun a b e => Subtype.ext <|
    p2.pow_inj (hB _ a.2).1 (hB _ b.2).1 (by
      have h1 := hf a.1 a.2
      have h3 := hf b.1 b.2
      simp only at e
      rw [← e, ← h1] at h3
      rw [← pow_mul, ← pow_mul]
      exact (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) h3).symm)
  simpa using this
theorem avg : Avg := by
  intro ι D l q y z hl hD hq hy hz hi hs ⟨C₁, h1⟩ ⟨C₂, h2⟩
  classical
  have l2 : l ≠ 2 := by rintro rfl; nlinarith [Nat.zero_le D, Nat.zero_le (D * D)]
  have nz : ∀ v, ‖z v‖ = 1 := fun v => Complex.norm_eq_one_of_pow_eq_one (hz v) hl.ne_zero
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq v]
  have nx : ∀ (s : ℝ) v i, ‖y v i * (q v : ℂ) ^ (-(s : ℂ))‖ = q v ^ (-s) := fun s v i => by
    rw [norm_mul, hy, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (q0 v)]; simp
  have na : ∀ (s : ℝ) r v i, ‖z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))‖ = q v ^ (-s) := fun s r v i => by
    rw [mul_assoc, norm_mul, nx]; simp [nz]
  have x1 : ∀ s : ℝ, 1 < s → ∀ v, q v ^ (-s) ≤ (q v)⁻¹ := fun s h v => by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
  have hx : ∀ s : ℝ, 1 < s → ∀ v, q v ^ (-s) ≤ 1 / 2 := fun s h v =>
    (x1 s h v).trans (by rw [one_div]; exact inv_anti₀ two_pos (hq v))
  have xp : ∀ (s : ℝ) v, 0 < q v ^ (-s) := fun s v => Real.rpow_pos_of_pos (q0 v) _
  have x2 : ∀ s : ℝ, 1 < s → ∀ v, (q v ^ (-s)) ^ 2 ≤ q v ^ (-(2 : ℝ)) := fun s h v => by
    rw [Real.rpow_neg (q0 v).le 2, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (xp s v).le (x1 s h v) 2
  let F : ℕ → ℝ → ι → ℝ := fun r s v => ∑ i, -Real.log ‖1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))‖
  have Fu : ∀ r s, 1 < s → ∀ v, F r s v ≤ D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ))) := fun r s h v => by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this.trans (by gcongr; exact x2 s h v)
  have Fl : ∀ r s, 1 < s → ∀ v, -(D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ)))) ≤ F r s v := fun r s h v => by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine le_trans ?_ this
    nlinarith [xp 2 v, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have sM : ∀ s : ℝ, 1 < s → Summable fun v => D * (q v ^ (-s) + 2 * q v ^ (-(2 : ℝ))) := fun s h =>
    ((hs s h).add ((hs 2 one_lt_two).mul_left 2)).mul_left _
  have Fs : ∀ r s, 1 < s → Summable (F r s) := fun r s h =>
    (sM s h).of_norm_bounded fun v => abs_le.2 ⟨Fl r s h v, Fu r s h v⟩
  have nP : ∀ r (s : ℝ), 1 < s → ‖∏' v, (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹‖ =
      Real.exp (∑' v, F r s v) := fun r s h => by
    have m : Multipliable fun v => (∏ i, (1 - z v ^ (2 * r) * y v i * (q v : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      simp only [← Finset.prod_inv_distrib]
      refine multipliable_prod fun i _ => ?_
      have := multipliable_one_add_of_summable (((hs s h).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun v => (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).2.2.2)
      simpa using this
    refine m.hasProd.norm.unique ?_
    convert (Fs r s h).hasSum.rexp using 2 with v
    simp only [Function.comp, F, Real.exp_sum, norm_inv, norm_prod, Real.exp_neg, Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (norm_pos_iff.2 (neg_log_norm_one_sub_bounds (na s r v i) (hx s h v)).1)).symm
  set B := ∑' v, q v ^ (-(2 : ℝ))
  have low : ∀ s : ℝ, 1 < s → -(D * (l * ∑' v : {v // z v = 1}, q v ^ (-s) + B)) ≤
      ∑ r ∈ Finset.range l, ∑' v, F r s v := fun s h => by
    rw [← Summable.tsum_finsetSum fun r _ => Fs r s h]
    have a : HasSum (fun v => if z v = 1 then q v ^ (-s) else 0) (∑' v : {v // z v = 1}, q v ^ (-s)) :=
      (hasSum_subtype_iff_indicator (s := {v | z v = 1}) (f := fun v => q v ^ (-s))).1 ((hs s h).subtype _).hasSum
    refine hasSum_le (fun v => ?_) (((a.mul_left (l : ℝ)).add (hs 2 one_lt_two).hasSum).mul_left (D : ℝ)).neg
      (summable_sum fun r _ => Fs r s h).hasSum
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le_sum_neg_log_norm_one_sub_rootOfUnity hl l2 (hz v) (nx s v i) (hx s h v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at this
    refine le_trans ?_ this
    rw [mul_neg, neg_le_neg_iff, mul_ite, mul_zero]
    gcongr; exact x2 s h v
  by_contra hc
  push Not at hc
  let Bad := (Finset.range l).filter fun r => {v | ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Finite
  have cB : Bad.card ≤ D := bad_le (y := y) hl l2 hz hi Bad fun r hr => by simpa [Bad] using hr
  have s1 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have up : ∀ r, ∃ c, r < l → ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, F r s v ≤
      ((if r ∈ Bad then (D + 1 : ℝ) else 0) - 1) * Real.log (s - 1)⁻¹ + c := fun r => by
    split_ifs with b
    · refine ⟨D * (C₁ + 2 * B), fun _ => ?_⟩
      filter_upwards [s1, h1] with s h e
      have := hasSum_le (Fu r s h) (Fs r s h).hasSum
        (((hs s h).hasSum.add ((hs 2 one_lt_two).hasSum.mul_left 2)).mul_left (D : ℝ))
      refine this.trans ?_
      nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    · by_cases hr : r < l
      · obtain ⟨δ, d0, e⟩ := hc r (by simpa [Bad, hr] using b)
        refine ⟨-Real.log δ, fun _ => ?_⟩
        filter_upwards [s1, e] with s h e
        rw [nP r s h] at e
        have := Real.log_lt_log (by positivity) e
        rw [Real.log_mul d0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
        rw [Real.log_inv]; linarith
      · exact ⟨0, fun h => (hr h).elim⟩
  choose c hc using up
  have tl : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).sub_const 1,
        s1.mono fun s h => sub_pos.2 h⟩))
  obtain ⟨s, ⟨⟨⟨h, e2⟩, e3⟩, e4⟩, e5⟩ := ((((s1.and h2).and ((eventually_all_finset (Finset.range l)).2 fun r hr =>
    hc r (Finset.mem_range.1 hr))).and (tl.eventually_gt_atTop
      (∑ r ∈ Finset.range l, c r + D * (l * C₂ + B)))).and (tl.eventually_ge_atTop 0)).exists
  have a := (low s h).trans (Finset.sum_le_sum e3)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at a
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at a
  generalize Real.log (s - 1)⁻¹ = Λ at *
  have lp : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have e2' : l * ∑' v : {v // z v = 1}, q v ^ (-s) ≤ Λ + l * C₂ := by
    refine (mul_le_mul_of_nonneg_left e2 lp.le).trans (le_of_eq ?_); field_simp
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have k : (Bad.card : ℝ) * (D + 1) - l ≤ -D - 1 := by
    have : (Bad.card : ℝ) ≤ D := by exact_mod_cast cB
    have : ((D : ℝ) + 2) ^ 2 < l := by exact_mod_cast hD
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right k e5, mul_le_mul_of_nonneg_left e2' d0]
end RankinSelbergTheory
end
end
section
open Complex Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeckeCharacterWeights₂
section
variable {I : Type} [Fintype I]
theorem gc_zero : Gammaℂ 0 = 0 := by simp [Gammaℂ_def]
theorem gc_rec (x : ℂ) : (Gammaℂ x)⁻¹ = x / (2 * Real.pi) * (Gammaℂ (x + 1))⁻¹ := by
  by_cases h : x = 0
  · simp [h, gc_zero]
  · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Gammaℂ_add_one h, show Gammaℂ x * x / 2 / Real.pi = Gammaℂ x * (x / (2 * Real.pi)) by ring, mul_inv]
    field_simp
theorem gc_eq {s : ℂ} (h : Gammaℂ s = 0) : ∃ m : ℕ, s = -m := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [Gammaℂ_def] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (mul_ne_zero two_ne_zero (by simp [Complex.cpow_eq_zero_iff, hp]))
  · exact (Complex.Gamma_eq_zero_iff s).1 h
def IndexedFactorProduct (L : I → ℤ) (Z : I → ℂ) (s : ℂ) : ℂ := ∏ x, iC (L x) (s + Z x)
def Fv (L : I → ℤ) (Z : I → ℂ) (s : ℂ) : ℂ := ∏ x, iC (L x) (1 - s - Z x)
def GammaShift₂ (L : I → ℤ) (Z : I → ℂ) (x : I) : ℂ := Z x + ((L x).natAbs : ℂ) / 2
def Ba (L : I → ℤ) (Z : I → ℂ) (x : I) : ℂ := -Z x + ((L x).natAbs : ℂ) / 2
theorem Fs_rec (L : I → ℤ) (Z : I → ℂ) (s : ℂ) :
    IndexedFactorProduct L Z s = (∏ x, (s + GammaShift₂ L Z x) / (2 * Real.pi)) * IndexedFactorProduct L Z (s + 1) := by
  simp only [IndexedFactorProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  show (Gammaℂ (s + Z x + ((L x).natAbs : ℂ) / 2))⁻¹ = (s + (Z x + ((L x).natAbs : ℂ) / 2)) / (2 * Real.pi) *
    (Gammaℂ (s + 1 + Z x + ((L x).natAbs : ℂ) / 2))⁻¹
  rw [show s + (Z x + ((L x).natAbs : ℂ) / 2) = s + Z x + ((L x).natAbs : ℂ) / 2 by ring,
    show s + 1 + Z x + ((L x).natAbs : ℂ) / 2 = s + Z x + ((L x).natAbs : ℂ) / 2 + 1 by ring]
  exact gc_rec _
theorem Fv_add_one (L : I → ℤ) (Z : I → ℂ) (s : ℂ) :
    Fv L Z (s + 1) = (∏ x, (Ba L Z x - s) / (2 * Real.pi)) * Fv L Z s := by
  simp only [Fv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  show (Gammaℂ (1 - (s + 1) - Z x + ((L x).natAbs : ℂ) / 2))⁻¹ = (-Z x + ((L x).natAbs : ℂ) / 2 - s) / (2 * Real.pi) *
    (Gammaℂ (1 - s - Z x + ((L x).natAbs : ℂ) / 2))⁻¹
  rw [show 1 - (s + 1) - Z x + ((L x).natAbs : ℂ) / 2 = -Z x + ((L x).natAbs : ℂ) / 2 - s by ring,
    show 1 - s - Z x + ((L x).natAbs : ℂ) / 2 = -Z x + ((L x).natAbs : ℂ) / 2 - s + 1 by ring]
  exact gc_rec _
theorem countable_zeros_indexedFactorProduct (L : I → ℤ) (Z : I → ℂ) : {s | IndexedFactorProduct L Z (s + 1) = 0}.Countable := by
  have : {s | IndexedFactorProduct L Z (s + 1) = 0} ⊆ ⋃ x : I, Set.range fun m : ℕ => -(m : ℂ) - 1 - Z x - ((L x).natAbs : ℂ) / 2 := by
    intro s hs
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 hs
    have hx' : Gammaℂ (s + 1 + Z x + ((L x).natAbs : ℂ) / 2) = 0 := inv_eq_zero.1 hx
    obtain ⟨m, hm⟩ := gc_eq hx'
    exact Set.mem_iUnion.2 ⟨x, m, by linear_combination -hm⟩
  exact (Set.countable_iUnion fun x => Set.countable_range _).mono this
theorem countable_zeros_dualIndexedFactorProduct (L : I → ℤ) (Z : I → ℂ) : {s | Fv L Z s = 0}.Countable := by
  have : {s | Fv L Z s = 0} ⊆ ⋃ x : I, Set.range fun m : ℕ => (m : ℂ) + 1 - Z x + ((L x).natAbs : ℂ) / 2 := by
    intro s hs
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 hs
    have hx' : Gammaℂ (1 - s - Z x + ((L x).natAbs : ℂ) / 2) = 0 := inv_eq_zero.1 hx
    obtain ⟨m, hm⟩ := gc_eq hx'
    exact Set.mem_iUnion.2 ⟨x, m, by linear_combination hm⟩
  exact (Set.countable_iUnion fun x => Set.countable_range _).mono this
theorem two_prod (L : I → ℤ) (Z : I → ℂ) (s : ℂ) :
    (∏ x, (s + GammaShift₂ L Z x) / (2 * Real.pi)) * (∏ x, (Ba L Z x - s) / (2 * Real.pi)) =
      (∏ x, (s + GammaShift₂ L Z x) * (Ba L Z x - s)) * ∏ x : I, (1 / (2 * (Real.pi : ℂ))) ^ 2 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  ring
theorem lin_eq {L L' : I → ℤ} {Z Z' : I → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ s, IndexedFactorProduct L Z s * Fv L' Z' s = c * (Fv L Z s * IndexedFactorProduct L' Z' s)) (s : ℂ) :
    ∏ x, (s + GammaShift₂ L Z x) * (Ba L Z x - s) = ∏ x, (s + GammaShift₂ L' Z' x) * (Ba L' Z' x - s) := by
  have hb := (((countable_zeros_indexedFactorProduct L Z).union (countable_zeros_dualIndexedFactorProduct L' Z')).union ((countable_zeros_dualIndexedFactorProduct L Z).union (countable_zeros_indexedFactorProduct L' Z')))
  have hd := hb.dense_compl ℝ
  have c1 : Continuous fun s : ℂ => ∏ x, (s + GammaShift₂ L Z x) * (Ba L Z x - s) := by fun_prop
  have c2 : Continuous fun s : ℂ => ∏ x, (s + GammaShift₂ L' Z' x) * (Ba L' Z' x - s) := by fun_prop
  refine congrFun (Continuous.ext_on hd c1 c2 fun s hs => ?_) s
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hs
  obtain ⟨⟨a0, b0⟩, c0, d0⟩ := hs
  have h1 := h s
  have h2 := h (s + 1)
  rw [Fs_rec L Z s, Fs_rec L' Z' s] at h1
  rw [Fv_add_one L Z s, Fv_add_one L' Z' s] at h2
  have hD : ∏ x : I, (1 / (2 * (Real.pi : ℂ))) ^ 2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ =>
    pow_ne_zero _ (one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
  refine mul_right_cancel₀ hD ?_
  rw [← two_prod, ← two_prod]
  generalize (∏ x, (s + GammaShift₂ L Z x) / (2 * (Real.pi : ℂ))) = R at *
  generalize (∏ x, (s + GammaShift₂ L' Z' x) / (2 * (Real.pi : ℂ))) = R' at *
  generalize (∏ x, (Ba L Z x - s) / (2 * (Real.pi : ℂ))) = T at *
  generalize (∏ x, (Ba L' Z' x - s) / (2 * (Real.pi : ℂ))) = T' at *
  generalize IndexedFactorProduct L Z (s + 1) = a at *
  generalize Fv L' Z' s = b at *
  generalize Fv L Z s = e at *
  generalize IndexedFactorProduct L' Z' (s + 1) = d at *
  have : c * (a * b * (e * d)) ≠ 0 := mul_ne_zero hc (mul_ne_zero (mul_ne_zero a0 b0) (mul_ne_zero c0 d0))
  refine mul_left_cancel₀ this ?_
  linear_combination (c * T * e * d) * h1 - (c * R' * e * d) * h2
def rt (L : I → ℤ) (Z : I → ℂ) : Multiset ℂ :=
  Finset.univ.val.map (fun x => -GammaShift₂ L Z x) + Finset.univ.val.map (Ba L Z)
theorem eval_prod_X_sub_C_rt (L : I → ℤ) (Z : I → ℂ) (s : ℂ) : eval s (((rt L Z).map fun a => X - C a).prod) =
    (-1) ^ Fintype.card I * ∏ x, (s + GammaShift₂ L Z x) * (Ba L Z x - s) := by
  have a : ((Finset.univ.val.map (fun x => -GammaShift₂ L Z x)).map fun a => (X - C a : ℂ[X])).prod =
      ∏ x, (X - C (-GammaShift₂ L Z x)) := by rw [Multiset.map_map]; rfl
  have b : ((Finset.univ.val.map (Ba L Z)).map fun a => (X - C a : ℂ[X])).prod =
      ∏ x, (X - C (Ba L Z x)) := by rw [Multiset.map_map]; rfl
  rw [rt, Multiset.map_add, Multiset.prod_add, a, b, eval_mul, eval_prod, eval_prod,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  ring
theorem rt_eq_of_factorProduct_cross_eq {L L' : I → ℤ} {Z Z' : I → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ s, IndexedFactorProduct L Z s * Fv L' Z' s = c * (Fv L Z s * IndexedFactorProduct L' Z' s)) : rt L Z = rt L' Z' := by
  have e : ((rt L Z).map fun a => (X - C a : ℂ[X])).prod = ((rt L' Z').map fun a => X - C a).prod :=
    Polynomial.funext fun s => by rw [eval_prod_X_sub_C_rt, eval_prod_X_sub_C_rt, lin_eq hc h s]
  have := congrArg roots e
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
end
theorem sep {V : Type} [Fintype V] (S T : V → Multiset ℂ) (D : V → ℂ → Prop) (hS : ∀ w, ∀ x ∈ S w, D w x)
    (hT : ∀ w, ∀ x ∈ T w, D w x) (hD : ∀ w w' x, D w x → D w' x → w = w') (h : ∑ w, S w = ∑ w, T w) (w : V) :
    S w = T w := by
  have key : ∀ (U : V → Multiset ℂ), (∀ w, ∀ x ∈ U w, D w x) → ∀ y, D w y →
      Multiset.count y (∑ v, U v) = Multiset.count y (U w) := fun U hU y hy => by
    rw [Multiset.count_sum']
    refine Finset.sum_eq_single w (fun v _ hv => Multiset.count_eq_zero.2 fun m => hv (hD _ _ _ (hU v y m) hy))
      (by simp)
  refine Multiset.ext.2 fun y => ?_
  by_cases hy : D w y
  · rw [← key S hS y hy, ← key T hT y hy, h]
  · rw [Multiset.count_eq_zero.2 fun m => hy (hS w y m), Multiset.count_eq_zero.2 fun m => hy (hT w y m)]
section
variable {W : Type} [Fintype W] {n : ℕ}
def LL (l : W → Fin n → ℤ) (T : W → ℕ) : W × Fin n → ℤ := fun x => l x.1 x.2 + T x.1
def ZZ (z : W → Fin n → ℂ) (y : W → ℝ) : W × Fin n → ℂ := fun x => z x.1 x.2 + y x.1 * I
def SL (l : W → Fin n → ℤ) (z : W → Fin n → ℂ) (T : W → ℕ) (y : W → ℝ) : W ⊕ W → Multiset ℂ
  | .inl w => Finset.univ.val.map fun i : Fin n => -GammaShift₂ (LL l T) (ZZ z y) (w, i)
  | .inr w => Finset.univ.val.map fun i : Fin n => Ba (LL l T) (ZZ z y) (w, i)
theorem map_prod' (f : W × Fin n → ℂ) : (Finset.univ : Finset (W × Fin n)).val.map f =
    ∑ w, Finset.univ.val.map fun i => f (w, i) := by
  have : (Finset.univ : Finset (W × Fin n)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [this, Finset.product_val]
  show Multiset.map f (Multiset.bind Finset.univ.val fun a => Finset.univ.val.map (Prod.mk a)) = _
  rw [Multiset.map_bind]
  simp only [Multiset.map_map, Function.comp_def]
  rfl
theorem sum_SL (l : W → Fin n → ℤ) (z : W → Fin n → ℂ) (T : W → ℕ) (y : W → ℝ) :
    ∑ v, SL l z T y v = rt (LL l T) (ZZ z y) := by
  rw [Fintype.sum_sum_type, rt, map_prod', map_prod']
  rfl
def WeightRegion (T : W → ℕ) (M : ℕ) : W ⊕ W → ℂ → Prop
  | .inl w, x => |x.re + T w / 2| ≤ 2 * M
  | .inr w, x => |x.re - T w / 2| ≤ 2 * M
theorem eq_of_Dw_of_separated {T : W → ℕ} {M : ℕ} (h1 : ∀ w, (4 * M : ℝ) < T w)
    (h2 : ∀ w w', w ≠ w' → (8 * M : ℝ) < |(T w : ℝ) - T w'|) (v v' : W ⊕ W) (x : ℂ) (a : WeightRegion T M v x)
    (b : WeightRegion T M v' x) : v = v' := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases v with w | w <;> rcases v' with w' | w' <;> simp only [WeightRegion, abs_le] at a b
  · by_contra e
    have := h2 w w' fun h => e (by rw [h])
    rcases lt_abs.1 this with t | t <;> linarith [a.1, a.2, b.1, b.2]
  · linarith [a.1, a.2, b.1, b.2, h1 w, h1 w']
  · linarith [a.1, a.2, b.1, b.2, h1 w, h1 w']
  · by_contra e
    have := h2 w w' fun h => e (by rw [h])
    rcases lt_abs.1 this with t | t <;> linarith [a.1, a.2, b.1, b.2]
theorem natAbs_c {a : ℤ} (h : 0 ≤ a) : (a.natAbs : ℂ) = a := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
theorem LL_nonneg {l : W → Fin n → ℤ} {T : W → ℕ} {M : ℕ} (hl : ∀ w i, |(l w i : ℝ)| ≤ M) (h1 : ∀ w, (4 * M : ℝ) < T w)
    (w i) : 0 ≤ LL l T (w, i) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have : (0 : ℝ) ≤ (l w i : ℝ) + T w := by linarith [(abs_le.1 (hl w i)).1, h1 w]
  show 0 ≤ l w i + T w
  exact_mod_cast this
theorem neg_Aa_LL_ZZ_eq {l : W → Fin n → ℤ} {z : W → Fin n → ℂ} {T : W → ℕ} {y : W → ℝ} {M : ℕ}
    (hl : ∀ w i, |(l w i : ℝ)| ≤ M) (h1 : ∀ w, (4 * M : ℝ) < T w) (w i) :
    -GammaShift₂ (LL l T) (ZZ z y) (w, i) = -(z w i + (l w i : ℂ) / 2) - ((T w : ℂ) / 2 + y w * I) := by
  rw [GammaShift₂, natAbs_c (LL_nonneg hl h1 w i)]
  simp only [LL, ZZ]; push_cast; ring
theorem Ba_LL_ZZ_eq {l : W → Fin n → ℤ} {z : W → Fin n → ℂ} {T : W → ℕ} {y : W → ℝ} {M : ℕ}
    (hl : ∀ w i, |(l w i : ℝ)| ≤ M) (h1 : ∀ w, (4 * M : ℝ) < T w) (w i) :
    Ba (LL l T) (ZZ z y) (w, i) = -(z w i - (l w i : ℂ) / 2) + ((T w : ℂ) / 2 - y w * I) := by
  rw [Ba, natAbs_c (LL_nonneg hl h1 w i)]
  simp only [LL, ZZ]; push_cast; ring
theorem SL_mem {l : W → Fin n → ℤ} {z : W → Fin n → ℂ} {T : W → ℕ} {y : W → ℝ} {M : ℕ}
    (hl : ∀ w i, |(l w i : ℝ)| ≤ M) (hz : ∀ w i, |(z w i).re| ≤ M) (h1 : ∀ w, (4 * M : ℝ) < T w) (v) :
    ∀ x ∈ SL l z T y v, WeightRegion T M v x := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases v with w | w <;> intro x hx <;> simp only [SL] at hx <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  · rw [neg_Aa_LL_ZZ_eq hl h1]
    have a := abs_le.1 (hl w i)
    have b := abs_le.1 (hz w i)
    have e : (-(z w i + (l w i : ℂ) / 2) - ((T w : ℂ) / 2 + y w * I)).re =
        -(z w i).re - (l w i : ℝ) / 2 - (T w : ℝ) / 2 := by simp; ring
    simp only [WeightRegion, e, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · rw [Ba_LL_ZZ_eq hl h1]
    have a := abs_le.1 (hl w i)
    have b := abs_le.1 (hz w i)
    have e : (-(z w i - (l w i : ℂ) / 2) + ((T w : ℂ) / 2 - y w * I)).re =
        -(z w i).re + (l w i : ℝ) / 2 + (T w : ℝ) / 2 := by simp; ring
    simp only [WeightRegion, e, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem exponent_multisets_eq_at_place {l₁ l₂ : W → Fin n → ℤ} {z₁ z₂ : W → Fin n → ℂ} {T : W → ℕ} {y : W → ℝ} {M : ℕ} {c : ℂ}
    (a1 : ∀ w i, |(l₁ w i : ℝ)| ≤ M) (a2 : ∀ w i, |(l₂ w i : ℝ)| ≤ M) (b1 : ∀ w i, |(z₁ w i).re| ≤ M)
    (b2 : ∀ w i, |(z₂ w i).re| ≤ M) (h1 : ∀ w, (4 * M : ℝ) < T w)
    (h2 : ∀ w w', w ≠ w' → (8 * M : ℝ) < |(T w : ℝ) - T w'|) (hc : c ≠ 0)
    (E : ∀ s, IndexedFactorProduct (LL l₁ T) (ZZ z₁ y) s * Fv (LL l₂ T) (ZZ z₂ y) s =
      c * (Fv (LL l₁ T) (ZZ z₁ y) s * IndexedFactorProduct (LL l₂ T) (ZZ z₂ y) s)) (w : W) :
    (Finset.univ.val.map fun i => z₁ w i + (l₁ w i : ℂ) / 2) = Finset.univ.val.map (fun i => z₂ w i + (l₂ w i : ℂ) / 2) ∧
    (Finset.univ.val.map fun i => z₁ w i - (l₁ w i : ℂ) / 2) = Finset.univ.val.map (fun i => z₂ w i - (l₂ w i : ℂ) / 2) := by
  have k := sep (SL l₁ z₁ T y) (SL l₂ z₂ T y) (WeightRegion T M) (SL_mem a1 b1 h1) (SL_mem a2 b2 h1) (eq_of_Dw_of_separated h1 h2)
    (by rw [sum_SL, sum_SL, rt_eq_of_factorProduct_cross_eq hc E])
  constructor
  · have e := k (.inl w)
    simp only [SL, neg_Aa_LL_ZZ_eq a1 h1, neg_Aa_LL_ZZ_eq a2 h1] at e
    have i : Function.Injective fun p : ℂ => -p - ((T w : ℂ) / 2 + y w * I) := fun p q h => by
      simpa using h
    refine Multiset.map_injective i ?_
    simpa only [Multiset.map_map, Function.comp_def] using e
  · have e := k (.inr w)
    simp only [SL, Ba_LL_ZZ_eq a1 h1, Ba_LL_ZZ_eq a2 h1] at e
    have i : Function.Injective fun p : ℂ => -p + ((T w : ℂ) / 2 - y w * I) := fun p q h => by
      simpa using h
    refine Multiset.map_injective i ?_
    simpa only [Multiset.map_map, Function.comp_def] using e
end
end RankinSelbergTheory.HeckeCharacterWeights₂
end
end
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
variable {n m : ℕ}
def JT (μ : Fin m → ℤ) (t : Fin n → ℂ) : ℂ := (Matrix.of fun i j : Fin m => hc t (μ i - i + j)).det
theorem continuous_JT (μ : Fin m → ℤ) : Continuous (JT μ : (Fin n → ℂ) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [of_apply, hc]
  split_ifs
  · exact MvPolynomial.continuous_eval _
  · exact continuous_const
theorem one_sub_ne {z : ℂ} (h : ‖z‖ < 1) : 1 - z ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h
theorem cauchy_gen (t : Fin n → ℂ) {y : Fin m → ℂ} (h : ∀ a i, ‖t a * y i‖ < 1) (hi : Function.Injective y)
    (h0 : ∀ i, y i ≠ 0) : HasSum (fun μ : Dom m => JT μ.1 t * schur μ.1 y) (∏ a, ∏ i, (1 - t a * y i))⁻¹ := by
  have s1 : ∀ k (j : Fin m), Summable fun l : ℕ => ‖y k ^ l * hc t (l - (m - 1 - j : ℕ))‖ := fun k j => (hc_sum (h · k) _).1
  have nz : ∀ k, ∏ a, (1 - t a * y k) ≠ 0 := fun k => prod_ne_zero_iff.2 fun a _ => one_sub_ne (h a k)
  have s2 : ∀ k (j : Fin m), ∑' l : ℕ, y k ^ l * hc t (l - (m - 1 - j : ℕ)) =
      (∏ a, (1 - t a * y k))⁻¹ * y k ^ (m - 1 - j) := fun k j => by
    rw [← (hc_sum (h · k) (m - 1 - j)).2, mul_comm _ (∏ a, (1 - t a * y k)), inv_mul_cancel_left₀ (nz k)]
  let G : (Fin m → ℕ) → ℂ := fun l => (∏ k, y k ^ l k) *
    (Matrix.of fun k j : Fin m => hc t (l k - (m - 1 - j : ℕ))).det
  have s3 : HasSum G ((Matrix.of fun k j : Fin m => ∑' l : ℕ, y k ^ l * hc t (l - (m - 1 - j : ℕ))).det) := by
    rw [← det_transpose, det_apply']
    have := hasSum_sum (s := univ) fun (σ : Equiv.Perm (Fin m)) _ =>
      ((sum_pi m (fun k l => y k ^ l * hc t (l - (m - 1 - σ k : ℕ))) fun k => s1 k _).1.of_norm.hasSum.mul_left
        ((Equiv.Perm.sign σ : ℤ) : ℂ))
    refine hs_congr this (fun l => ?_) ?_
    · simp only [G]
      rw [← det_transpose, det_apply', mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [prod_mul_distrib, transpose_apply, of_apply]; ring
    · exact sum_congr rfl fun σ _ => by
        rw [(sum_pi m (fun k l => y k ^ l * hc t (l - (m - 1 - σ k : ℕ))) fun k => s1 k _).2]; rfl
  have s4 := (eD_injective.hasSum_iff fun l hl => by
    obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 (mt mem_range_eD_of_injective hl)
    exact mul_eq_zero_of_right _ (det_zero_of_row_eq ab (by funext j; simp [e]))).2 s3
  have s5 := s4.prod_fiberwise (g := fun μ => alt (fun i => μ.1 i + (m - 1 - i)) y * JT μ.1 t) fun μ => by
    refine hs_congr (hasSum_fintype _) (fun _ => rfl) ?_
    have e : JT μ.1 t = (Matrix.of fun i j : Fin m => hc t (lamN μ i - (m - 1 - j : ℕ))).det := by
      rw [JT]; congr 1; ext i j
      have := j.2
      simp only [of_apply, shiftedWeight_cast]
      congr 1; omega
    rw [alt, det_apply', sum_mul, e]
    refine sum_congr rfl fun σ _ => ?_
    have := det_permute σ (Matrix.of fun i j : Fin m => hc t (lamN μ i - (m - 1 - j : ℕ)))
    simp only [Function.comp, G, eD, of_apply, ← shiftedWeight_cast, zpow_natCast]
    rw [mul_right_comm, ← this, mul_comm]; rfl
  obtain ⟨a, b⟩ := schur_alt hi h0
  refine hs_congr (s5.mul_right (alt (fun i => (m : ℤ) - 1 - i) y)⁻¹) (fun μ => ?_) ?_
  · rw [← b _ μ.2.1]; field_simp
  · simp only [s2]
    have e : (Matrix.of fun k j : Fin m => y k ^ (m - 1 - j)).det = alt (fun i => (m : ℤ) - 1 - i) y := by
      rw [alt, ← det_transpose]; congr 1; ext i j
      have := i.2
      rw [transpose_apply, of_apply, of_apply, ← zpow_natCast]; congr 1; omega
    rw [show (Matrix.of fun k j : Fin m => (∏ a, (1 - t a * y k))⁻¹ * y k ^ (m - 1 - j)) =
      Matrix.of fun k j => (∏ a, (1 - t a * y k))⁻¹ *
        (Matrix.of fun k j : Fin m => y k ^ (m - 1 - j)) k j from rfl, det_mul_column, e,
      Finset.prod_comm (f := fun a i => 1 - t a * y i), prod_inv_distrib, mul_inv_cancel_right₀ a]
theorem schur_eq_jacobiTrudi {μ : Fin m → ℤ} (hμ : Antitone μ) (p : ∀ i, 0 ≤ μ i) {y : Fin m → ℂ} (h0 : ∀ i, y i ≠ 0) :
    schur μ y = JT μ y := by
  refine by_generic h0 (schur_cont μ h0) (continuous_JT μ).continuousAt fun y h h0 => ?_
  have k : ∀ ν : Fin m → ℤ, (∀ i, 0 ≤ ν i) → JT ν y = alt (fun i => ν i + (m - 1 - i)) y *
      (Matrix.of fun k j : Fin m => y k ^ (j : ℕ) / PP y k).det := fun ν p => by
    rw [alt, ← det_mul, JT]; congr 1; ext i j
    have := p i
    have := i.2
    rw [of_apply, completeHomogeneous_eq_of_injective h _ (ν i - i + j + m - 1).toNat (by omega), GG, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [of_apply]
    rw [← mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 k)]
    congr 2; omega
  have z := schur_zero y
  have z' := k (fun _ => 0) fun _ => le_rfl
  rw [schur, show lastZ (fun _ : Fin m => 0) = 0 by simp [lastZ, dotProduct]] at z
  simp only [zpow_zero, one_mul, sub_zero] at z
  simp only [JT, z, zero_add] at z'
  rw [k μ p, ← (schur_alt h h0).2 μ hμ, mul_assoc, ← z', mul_one]
theorem ext_dom (μ : Dom m) (n : ℕ) : Antitone (ext n μ.1) ∧ ∀ i, 0 ≤ ext n μ.1 i := by
  refine ⟨fun a b l => ?_, fun a => ?_⟩
  · have : a.val ≤ b.val := l
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]; split_ifs
    · exact μ.2.1 this
    · omega
    · exact μ.nonneg _
    · exact le_rfl
  · simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]; split_ifs
    exacts [μ.nonneg _, le_rfl]
theorem JT_ext_eq (h : m ≤ n) (μ : Fin m → ℤ) {k} (t : Fin k → ℂ) : JT (ext n μ) t = JT μ t := by
  induction n, h using Nat.le_induction with
  | base => congr 1; funext a; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  | succ n h ih =>
    rw [← ih, JT, det_succ_row _ (Fin.last n), sum_eq_single (Fin.last n) (fun j _ e => by
      have := Fin.val_lt_last e
      rw [of_apply, hc_eq, if_neg (by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, h.not_gt]; omega)]; simp) (by simp)]
    have : ext (n + 1) μ (Fin.last n) = 0 := by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, h.not_gt]
    simp only [of_apply, this, hc_eq, Fin.val_last, zero_sub, neg_add_cancel, le_refl, if_true, Int.toNat_zero,
      completeHomogeneous_zero₂, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, JT]
    congr 1; ext a b; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]; rfl
theorem schur_ext (h : m ≤ n) (μ : Dom m) {t : Fin n → ℂ} (h0 : ∀ i, t i ≠ 0) : schur (ext n μ.1) t = JT μ.1 t := by
  rw [schur_eq_jacobiTrudi (ext_dom μ n).1 (ext_dom μ n).2 h0, JT_ext_eq h]
theorem norm_JT_le_mul_prod_pow (m : ℕ) (k : ℕ) {r r' : ℝ} (r0 : 0 ≤ r) (h2 : r < r') : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Dom m) (y : Fin k → ℂ), ‖y‖ ≤ r →
    ‖JT μ.1 y‖ ≤ C * ∏ i, r' ^ (μ.1 i).toNat := by
  obtain ⟨D, D0, hD⟩ := hc_geo k r0 h2
  have p : 0 < r' := r0.trans_lt h2
  obtain ⟨E, hE⟩ := (Set.finite_range fun x : Fin m × Fin m => r' ^ (-x.1 + x.2 : ℤ)).bddAbove
  refine ⟨m.factorial * (D * |E|) ^ m, by positivity, fun μ y hy => (det_rows (B := fun i => D * |E| * r' ^ (μ.1 i).toNat)
    fun i j => (hD y (by simp) (fun i => (norm_le_pi_norm y i).trans hy) _).trans ?_).trans_eq ?_⟩
  · rw [mul_assoc, sub_eq_add_neg, add_assoc, zpow_add₀ p.ne', mul_comm (r' ^ _), ← zpow_natCast,
      Int.toNat_of_nonneg (μ.nonneg i)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hE ⟨(i, j), rfl⟩).trans (le_abs_self _))
      (zpow_pos p _).le) D0
  · simp [prod_mul_distrib, mul_assoc, mul_pow]
theorem cauchy_identity_jacobiTrudi (t : Fin n → ℂ) {y : Fin m → ℂ} (h : ∀ a i, ‖t a * y i‖ < 1) (h0 : ∀ i, y i ≠ 0) :
    HasSum (fun μ : Dom m => JT μ.1 t * JT μ.1 y) (∏ a, ∏ i, (1 - t a * y i))⁻¹ := by
  have h1 : ‖t‖ * ‖y‖ < 1 := by
    rcases (norm_nonneg t).eq_or_lt with e | e
    · simp [← e]
    rw [mul_comm, ← lt_div_iff₀ e]
    refine (pi_norm_lt_iff (by positivity)).2 fun i => ?_
    have := (pi_norm_lt_iff one_pos).2 (show ∀ a, ‖(y i • t) a‖ < 1 from fun a => by simpa [mul_comm] using h a i)
    rwa [norm_smul, ← lt_div_iff₀ e] at this
  obtain ⟨d, d0, hd⟩ : ∃ d > (0 : ℝ), (‖t‖ + d) * (‖y‖ + 2 * d) < 1 := by
    have c : Tendsto (fun d : ℝ => (‖t‖ + d) * (‖y‖ + 2 * d)) (𝓝[>] 0) (𝓝 (‖t‖ * ‖y‖)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨d, a, b⟩ := ((c.eventually_lt_const h1).and self_mem_nhdsWithin).exists
    exact ⟨d, b, a⟩
  obtain ⟨C, C0, hC⟩ := norm_JT_le_mul_prod_pow m n (norm_nonneg t) (lt_add_of_pos_right _ d0)
  obtain ⟨D, D0, hD⟩ := norm_JT_le_mul_prod_pow m m (r := ‖y‖ + d) (r' := ‖y‖ + 2 * d) (by positivity) (by linarith)
  set q := (‖t‖ + d) * (‖y‖ + 2 * d) with hq
  have q0 : 0 ≤ q := by positivity
  have su : Summable fun μ : Dom m => C * D * ∏ i, q ^ (μ.1 i).toNat := by
    have := (sum_pi m (fun _ l => ((q : ℝ) : ℂ) ^ l) fun _ => by
      simpa [abs_of_nonneg q0] using summable_geometric_of_lt_one q0 hd).1.comp_injective
      (i := fun (μ : Dom m) i => (μ.1 i).toNat) fun μ ν e => Subtype.ext (funext fun i => by
        have := congrFun e i; have := μ.nonneg i; have := ν.nonneg i; simp only at *; omega)
    refine (this.congr fun μ => ?_).mul_left _
    simp only [Function.comp, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0]
  have bd : ∀ (μ : Dom m) z, z ∈ {z : Fin m → ℂ | ‖z‖ ≤ ‖y‖ + d} → ‖JT μ.1 t * JT μ.1 z‖ ≤ C * D * ∏ i, q ^ (μ.1 i).toNat :=
    fun μ z hz => by
      rw [norm_mul]
      refine (mul_le_mul (hC μ t le_rfl) (hD μ z hz) (norm_nonneg _) (by positivity)).trans_eq ?_
      simp only [hq, mul_pow, prod_mul_distrib]; ring
  have nb : {z : Fin m → ℂ | ‖z‖ ≤ ‖y‖ + d} ∈ 𝓝 y :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_of_pos_right _ d0))
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ ‖y‖ + d})
    (fun μ : Dom m => (continuous_const.mul (continuous_JT μ.1)).continuousOn) su bd).continuousAt nb
  have sm : Summable fun μ : Dom m => JT μ.1 t * JT μ.1 y := .of_norm_bounded su (bd · y (mem_of_mem_nhds nb))
  have c2 : ContinuousAt (fun y : Fin m → ℂ => (∏ a, ∏ i, (1 - t a * y i))⁻¹) y :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop))
      (prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h a i))
  obtain ⟨u, tt, g⟩ := generic h0
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, g] with x u1 u2
  refine (hs_congr (cauchy_gen t (fun a i => ?_) u2.1 u2.2) (fun μ => by
    rw [schur_eq_jacobiTrudi μ.2.1 μ.nonneg u2.2]; rfl) rfl).tsum_eq
  rw [norm_mul]
  exact (mul_le_mul ((norm_le_pi_norm t a).trans (le_add_of_nonneg_right d0.le))
    (((norm_le_pi_norm _ i).trans u1).trans (by linarith)) (norm_nonneg _) (by positivity)).trans_lt hd
theorem cauchy (h : m ≤ n) {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ} (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (hX : X ≠ 0)
    (b : ∀ i j, ‖α i * β j * X‖ < 1) :
    HasSum (fun μ : Dom m => schur (ext n μ.1) α * schur μ.1 β * X ^ ∑ i, μ.1 i) (eul α β X)⁻¹ := by
  have h0 : ∀ i, X * β i ≠ 0 := fun i => mul_ne_zero hX (hβ i)
  refine hs_congr (cauchy_identity_jacobiTrudi α (y := fun i => X * β i) (fun a i => by convert b a i using 2; ring) h0) (fun μ => ?_) ?_
  · rw [schur_ext h μ hα, ← schur_eq_jacobiTrudi μ.2.1 μ.nonneg h0, (inSchurDual m μ.1 β μ.2.1 hβ).2 X hX]; ring
  · simp only [eul, mul_assoc, mul_comm X]
theorem JT_map_conj (μ : Fin m → ℤ) (t : Fin n → ℂ) : JT μ (fun i => (starRingEnd ℂ) (t i)) = (starRingEnd ℂ) (JT μ t) := by
  rw [JT, JT, RingHom.map_det]; congr 1; ext i j
  simp only [of_apply, hc_eq, RingHom.mapMatrix_apply, map_apply]
  split_ifs
  · simp [CompleteHomogeneousEval, map_multiset_prod]
  · simp
theorem hs_congr' {α : Type} {f g : α → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ x, g x = f x) : HasSum g a := by
  rw [funext e]; exact h
theorem sq_sum {α : Fin n → ℂ} {R r : ℝ} (hα : ∀ i, α i ≠ 0) (a : ∀ i, ‖α i‖ ≤ R) (r0 : 0 < r) (h : R ^ 2 * r < 1) :
    ∃ S ≤ (1 - R ^ 2 * r)⁻¹ ^ (n * n), HasSum (fun μ : Dom n => ‖schur μ.1 α‖ ^ 2 * r ^ ∑ i, μ.1 i) S := by
  have b : ∀ i j, ‖α i * (starRingEnd ℂ) (α j) * r‖ ≤ R ^ 2 * r := fun i j => by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg r0.le, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (a i) (a j) (norm_nonneg _) ((norm_nonneg _).trans (a i))) r0.le
  have c0 : ∀ i, (starRingEnd ℂ) (α i) ≠ 0 := fun i => by simpa using hα i
  have := Complex.reCLM.hasSum (cauchy le_rfl hα c0 (X := r) (by exact_mod_cast r0.ne') fun i j => (b i j).trans_lt h)
  refine ⟨((eul α (fun i => (starRingEnd ℂ) (α i)) r)⁻¹).re, ?_, ?_⟩
  · refine (Complex.re_le_norm _).trans ?_
    rw [eul, norm_inv, norm_prod, inv_pow, pow_mul]
    simp only [norm_prod]
    have p : 0 < 1 - R ^ 2 * r := sub_pos.2 h
    refine inv_anti₀ (by positivity) ?_
    calc _ = ∏ _i : Fin n, ∏ _j : Fin n, (1 - R ^ 2 * r) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => prod_le_prod₀ (fun _ _ => p.le) fun j _ =>
        (sub_le_sub_left (b i j) 1).trans (by simpa using norm_sub_norm_le 1 (α i * (starRingEnd ℂ) (α j) * r))
  · refine hs_congr' this fun μ => ?_
    rw [schur_ext le_rfl μ hα, schur_eq_jacobiTrudi μ.2.1 μ.nonneg c0, schur_eq_jacobiTrudi μ.2.1 μ.nonneg hα, JT_map_conj, Complex.mul_conj',
      ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
theorem sum_ext_eq_sum (h : m ≤ n) (μ : Fin m → ℤ) : ∑ a, ext n μ a = ∑ i, μ i :=
  (Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp) (fun a _ e => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, dif_neg fun l => e ⟨⟨a, l⟩, mem_coe.2 (mem_univ _), rfl⟩]) fun i _ => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]).symm
theorem lastZ_nonneg {μ : Fin n → ℤ} (h : ∀ i, 0 ≤ μ i) : 0 ≤ lastZ μ := by
  rw [lastZ, dotProduct]
  refine sum_nonneg fun i _ => ?_
  rw [eA]; split_ifs
  · simpa using h i
  · simp
theorem cauchy_abs (h : m ≤ n) {α : Fin n → ℂ} {β : Fin m → ℂ} {R r : ℝ} (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (a : ∀ i, ‖α i‖ ≤ R) (b : ∀ i, ‖β i‖ ≤ R) (r0 : 0 < r) (l : R ^ 2 * r < 1) :
    ∃ S ≤ (1 - R ^ 2 * r)⁻¹ ^ (n * n),
      HasSum (fun μ : Dom m => ‖schur (ext n μ.1) α‖ * ‖schur μ.1 β‖ * r ^ ∑ i, μ.1 i) S := by
  obtain ⟨S, s1, s2⟩ := sq_sum hα a r0 l
  obtain ⟨T, t1, t2⟩ := sq_sum hβ b r0 l
  obtain ⟨e, he⟩ : ∃ e : Dom m → Dom n, ∀ μ, (e μ).1 = ext n μ.1 :=
    ⟨fun μ => ⟨ext n μ.1, (ext_dom μ n).1, lastZ_nonneg (ext_dom μ n).2⟩, fun _ => rfl⟩
  have ei : Function.Injective e := fun μ ν z => Subtype.ext (funext fun i => by
    have := congrFun ((he μ).symm.trans ((congrArg Subtype.val z).trans (he ν))) (i.castLE h)
    simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using this)
  obtain ⟨f, hf⟩ : ∃ f : Dom n → ℝ, f = fun μ => ‖schur μ.1 α‖ ^ 2 * r ^ ∑ i, μ.1 i := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Dom m → ℝ, g = fun μ => ‖schur μ.1 β‖ ^ 2 * r ^ ∑ i, μ.1 i := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Dom m → ℝ, k = fun μ => ‖schur (ext n μ.1) α‖ * ‖schur μ.1 β‖ * r ^ ∑ i, μ.1 i := ⟨_, rfl⟩
  rw [← hf] at s2; rw [← hg] at t2; rw [← hk]
  have s3 : Summable fun μ => f (e μ) := s2.summable.comp_injective ei
  have s4 := s3.tsum_le_tsum_of_inj e ei (fun _ _ => hf ▸ mul_nonneg (sq_nonneg _) (zpow_pos r0 _).le)
    (fun _ => le_rfl) s2.summable
  have bd : ∀ μ, k μ ≤ (f (e μ) + g μ) / 2 := fun μ => by
    simp only [hf, hg, hk, he, sum_ext_eq_sum h]
    have := mul_nonneg (sq_nonneg (‖schur (ext n μ.1) α‖ - ‖schur μ.1 β‖)) (zpow_pos r0 (∑ i, μ.1 i)).le
    linarith
  have u := (s3.hasSum.add t2).div_const 2
  have w := u.summable.of_nonneg_of_le
    (fun _ => hk ▸ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (zpow_pos r0 _).le) bd
  refine ⟨_, (hasSum_le bd w.hasSum u).trans ?_, w.hasSum⟩
  have p : 1 ≤ (1 - R ^ 2 * r)⁻¹ := (one_le_inv₀ (sub_pos.2 l)).2 (sub_le_self _ (mul_nonneg (sq_nonneg R) r0.le))
  have := pow_le_pow_right₀ p (Nat.mul_le_mul h h)
  rw [s2.tsum_eq] at s4
  linarith
end RankinSelbergTheory
end
end
