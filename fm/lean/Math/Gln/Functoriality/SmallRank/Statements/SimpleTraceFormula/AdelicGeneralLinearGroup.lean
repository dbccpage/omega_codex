import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section defs
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
abbrev ArchimedeanGL₄ : Type := (RP K → GL (Fin n) ℝ) × (CP K → GL (Fin n) ℂ)
abbrev GF : Type := GL (Fin n) (FiniteAdeles₄ K)
variable {K n}
def cp (v : Pl K) : GF K n →* GLv (Fin n) v := GeneralLinearGroup.map (ev v)
variable (n) in
def FiniteAdelicGLAwayFrom₂ (S : Finset (Pl K)) : Subgroup (GF K n) := ⨅ v ∈ S, (cp v).ker
scoped instance (priority := high) mGA : MeasurableSpace (GA K (Fin n)) := borel _
scoped instance (priority := high) mGI : MeasurableSpace (ArchimedeanGL₄ K n) := borel _
scoped instance (priority := high) mGF : MeasurableSpace (GF K n) := borel _
scoped instance (priority := high) mGS (S : Finset (Pl K)) : MeasurableSpace (FiniteAdelicGLAwayFrom₂ n S) := borel _
scoped instance (priority := high) mGv (v : Pl K) : MeasurableSpace (GLv (Fin n) v) := borel _
variable (K n)
def Gam (c : ℝ) : Subgroup (GA K (Fin n)) := (rationalToAdelicGL₄ K _).range ⊔ Subgroup.zpowers (scA (aI c))
def AdelicUnipotentRadicals : Set (Subgroup (GA K (Fin n))) := {U | ∃ c : Fin n, (∃ b, c < b) ∧ U = AutomorphicRepresentationsGL.adelicUnipotentRadical K _ fun a => if a ≤ c then 1 else 0}
variable {K n}
def SmI (a : ArchimedeanGL₄ K n → ℂ) : Prop := HasCompactSupport a ∧
  ∃ Φ : (RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
    ∀ g, a g = Φ (fun w i j => (g.1 w).val i j, fun w i j => (g.2 w).val i j)
def IsSpl (S : Finset (Pl K)) (e : GF K n ≃ₜ* FiniteAdelicGLAwayFrom₂ n S × ∀ v : S, GLv (Fin n) v.1) : Prop :=
  ∀ g, (∀ v : S, (e g).2 v = cp v.1 g) ∧ ∀ w ∉ S, cp w (e g).1.1 = cp w g
def one (S : Finset (Pl K)) (g : FiniteAdelicGLAwayFrom₂ n S) : ℂ := if ∀ w, cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) then 1 else 0
def Triv (c : ℝ) (π : Cusp K (Fin n)) : Prop := ∃ s, AutomorphicRepresentationsGL.Cen π.1 s ∧ Complex.exp (s * c) = 1
def HasCharpolyAwayFrom (S : Finset (Pl K)) (g : GF K n) (P : K[X]) : Prop :=
  ∀ w ∉ S, (cp w g).val.charpoly = P.map (algebraMap K (Fv K w))
end defs
structure Soft (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop where
  lgA : LG (GA K (Fin n))
  lgI : LG (ArchimedeanGL₄ K n)
  lgF : LG (GF K n)
  lgS : ∀ S : Finset (Pl K), LG (FiniteAdelicGLAwayFrom₂ n S)
  hasCompactOpenSubgroupBasis_local : ∀ v : Pl K, LG (GLv (Fin n) v)
  uhA : ∀ μ : Measure (GA K (Fin n)), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  uhI : ∀ μ : Measure (ArchimedeanGL₄ K n), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  uhF : ∀ μ : Measure (GF K n), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  uhS : ∀ (S : Finset (Pl K)) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  localHaarTwoSided : ∀ (v : Pl K) (μ : Measure (GLv (Fin n) v)), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ
  tdF : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GF K n)
  tdS : ∀ S : Finset (Pl K), LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicGLAwayFrom₂ n S)
  spl : ∀ S : Finset (Pl K), ∃ e, IsSpl (n := n) S e
  continuousLocalComponent : ∀ v : Pl K, Continuous (cp (n := n) v)
  ext : ∀ g g' : GF K n, (∀ v, cp v g = cp v g') → g = g'
  ae : ∀ g : GF K n, ∀ᶠ v in cofinite, cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
  glue : ∀ y : ∀ v : Pl K, GLv (Fin n) v, (∀ᶠ v in cofinite, y v ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → ∃ g : GF K n, ∀ v, cp v g = y v
  cptS : ∀ (S : Finset (Pl K)) (Q : ∀ v : Pl K, Set (GLv (Fin n) v)), (∀ v, IsCompact (Q v)) →
    (∀ v ∉ S, Q v ⊆ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → IsCompact {g : GF K n | ∀ v, cp v g ∈ Q v}
  one_locConstCompact : ∀ S : Finset (Pl K), IsLocallyConstantCompactSupport₂ (one (n := n) S)
  nhd : ∀ U ∈ 𝓝 (1 : GF K n), ∃ (S : Finset (Pl K)) (V : ∀ v : Pl K, Set (GLv (Fin n) v)), (∀ v, V v ∈ 𝓝 1) ∧
    ∀ g, (∀ v ∈ S, cp v g ∈ V v) → (∀ v ∉ S, cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → g ∈ U
  cnt : ∀ c, Countable (Gam K n c)
  disc : 0 < n → ∀ c > 0, ∀ Q, IsCompact Q → (Q ∩ Gam K n c : Set (GA K (Fin n))).Finite
  mem : 0 < n → ∀ c > 0, ∀ g, g ∈ Gam K n c ↔ ∃! p : GL (Fin n) K × ℤ, g = rationalToAdelicGL₄ K _ p.1 * scA (aI c) ^ p.2
  fd : 0 < n → ∀ c > 0, ∀ μ : Measure (GA K (Fin n)), μ.IsHaarMeasure → (∃ D, IsFundamentalDomain (Gam K n c) D μ) ∧
    ∀ D, IsFundamentalDomain (Gam K n c) D μ → μ D < ⊤
  closed : ∀ U ∈ AdelicUnipotentRadicals K n, IsClosed (U : Set (GA K (Fin n)))
  bump : ∀ U ∈ 𝓝 (1 : ArchimedeanGL₄ K n), ∃ a : ArchimedeanGL₄ K n → ℂ, SmI a ∧ Function.support a ⊆ U ∧ (∀ x, 0 ≤ (a x).re ∧ (a x).im = 0) ∧ a 1 = 1
  smoothInverse : ∀ a : ArchimedeanGL₄ K n → ℂ, SmI a → Continuous a ∧ SmI (fun x => conj (a x⁻¹)) ∧ ∀ g, SmI fun x => a (g * x)
  cuspFn : ∀ (v : Pl K) (ψ : GA K (Fin n) → ℂ) (f : GLv (Fin n) v → ℂ), (∀ g x, ψ (g * finitePlaceEmbeddingGL v x) = ψ g) → CuspLoc f →
    Continuous (fun g => ψ g * f (cp v g.2)) → HasCompactSupport (fun g => ψ g * f (cp v g.2)) →
    CuspFn (AdelicUnipotentRadicals K n) fun g => ψ g * f (cp v g.2)
  aut : 0 < n → ∀ c > 0, ∀ μ : Measure (GA K (Fin n)), μ.IsHaarMeasure → ∀ σ : K ≃+* K,
    Aut (Gam K n c) (AdelicUnipotentRadicals K n) μ (AutomorphicRepresentationsGL.cjE σ)
  wa : ∀ (S : Finset (Pl K)), DenseRange fun γ : GL (Fin n) K => fun v : S => cp v.1 (rationalToAdelicGL₄ K _ γ).2
def AdelicGroupProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Soft K n
def ForallAdelicL2Setting (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    (μ : Measure (GA K (Fin n))) [IsTwoSidedHaarMeasure μ] (D : Set (GA K (Fin n))), IsFundamentalDomain (Gam K n c) D μ → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    (μ : Measure (GA K (Fin n))) [IsTwoSidedHaarMeasure μ] (D : Set (GA K (Fin n))) (hD : IsFundamentalDomain (Gam K n c) D μ),
    0 < n → 0 < c → P K n c μ D hD
def SmoothedCuspFormsBounded₂ : Prop := ForallAdelicL2Setting fun K _ _ n c _ _ μ _ D _ => ∀ (a : ArchimedeanGL₄ K n → ℂ) (f : GF K n → ℂ), SmI a → IsLocallyConstantCompactSupport₂ f →
  ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∃ C, ∀ g, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C
def CuspidalModelComparison : Prop := ForallAdelicL2Setting fun K _ _ n c _ _ μ _ D hD =>
  (∀ V, SymplecticTransfer.CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D V ↔ ∃ π : Cusp K (Fin n), π.1 = V ∧ Triv c π) ∧
  (∀ π : Cusp K (Fin n), Triv c π → π.Unitary) ∧
  (∀ Z, (LC (AdelicUnipotentRadicals K n) hD).IrrSub Z ↔ ∃ π : Cusp K (Fin n), Triv c π ∧ Z = LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1) ∧
  (∀ π π' : Cusp K (Fin n), Triv c π → Triv c π' → LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) π.1 =
    LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π'.1 → π = π') ∧
  (∀ Z, (LC (AdelicUnipotentRadicals K n) hD).IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, (LC (AdelicUnipotentRadicals K n) hD).IrrSub Z') ∧
  (∀ Z Z', (LC (AdelicUnipotentRadicals K n) hD).IrrSub Z → (LC (AdelicUnipotentRadicals K n) hD).IrrSub Z' → Z ≠ Z' → Z ⟂ Z') ∧
  (∀ π : Cusp K (Fin n), Triv c π → ∀ v, π.IsLoc v (π.loc v) ∧ ∃ φ : (π.loc v).Y →ₗ[ℂ] (LC (AdelicUnipotentRadicals K n) hD).E, φ ≠ 0 ∧
    (∀ y, φ y ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1) ∧ ∀ g y, φ ((π.loc v).π g y) = (LC (AdelicUnipotentRadicals K n) hD).ρ (finitePlaceEmbeddingGL v g) (φ y)) ∧
  (∀ π : Cusp K (Fin n), Triv c π → ∀ S : Finset (Pl K), (∀ v ∉ S, (π.loc v).Sph) ↔
    ∃ x ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) π.1, x ≠ 0 ∧
      ∀ k : FiniteAdelicGLAwayFrom₂ n S, one S k = 1 → (LC (AdelicUnipotentRadicals K n) hD).ρ (1, k.1) x = x) ∧
  ∀ (π : Cusp K (Fin n)) (σ : K ≃+* K) I, Triv c π → IsCompositionOperator (AdelicUnipotentRadicals K n) hD (AutomorphicRepresentationsGL.cjE σ) I → Triv c (π.cj σ) ∧
    LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) (π.cj σ).1 = (LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1).map I.toLinearEquiv.toLinearMap
def UnitaryComponentDeterminesModule : Prop := ForallAdelicL2Setting fun K _ _ n c _ _ _ _ _ hD => ∀ X : SymplecticTransfer.URep (GL (Fin n) ℂ),
  ∀ (π : Cusp K (Fin n)) (w : CP K) (κ : GL (Fin n) ℂ →* GL (Fin n) ℂ), Triv c π →
  (κ = MonoidHom.id _ ∨ κ = GeneralLinearGroup.map (starRingEnd ℂ)) →
  (∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC (AdelicUnipotentRadicals K n) hD) ((jC w).comp κ), T ≠ 0 ∧ ∀ u, T u ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1) →
  ∀ u₀ ≠ 0, AutomorphicRepresentationsGL.ShintaniLocalBaseChange.Comp ((jC w).comp κ) π.1
    (Submodule.span ℂ {f | ∃ u, X.IsKFiniteVector (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) u ∧ f = X.co u u₀})
def AdelicToriProperties : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
  (∀ (S : Finset (Pl K)) (P : K[X]) (g : FiniteAdelicGLAwayFrom₂ n S), P.Separable → P.eval 0 ≠ 0 → HasCharpolyAwayFrom S g.1 P → IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧
    (∀ t : FiniteAdelicGLAwayFrom₂ n S, t ∈ ElementCentralizer g ↔ ∀ w ∉ S, (cp w t.1).val ∈ Algebra.adjoin (Fv K w) {(cp w g.1).val}) ∧
    (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : FiniteAdelicGLAwayFrom₂ n S, HasCharpolyAwayFrom S g'.1 P → IsConj g g') ∧
  (∀ g : ArchimedeanGL₄ K n, (∀ w, (g.1 w).val.charpoly.Separable) → (∀ w, (g.2 w).val.charpoly.Separable) →
    IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧ (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : ArchimedeanGL₄ K n,
      (∀ w, (g'.1 w).val.charpoly = (g.1 w).val.charpoly) → (∀ w, (g'.2 w).val.charpoly = (g.2 w).val.charpoly) →
      IsConj g g') ∧
  (∀ c > 0, ∀ Q : Set (GA K (Fin n)), IsCompact Q → {p : K[X] × ℤ | ∃ γ : GL (Fin n) K, γ.val.charpoly = p.1 ∧
    ∃ x : GA K (Fin n), x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ p.2) * x ∈ Q}.Finite) ∧
  ∀ c > 0, ∀ γ : GL (Fin n) K, Irreducible γ.val.charpoly → IsTwistedConjProperMod (ElementCentralizer (rationalToAdelicGL₄ K _ γ)).subtype id (rationalToAdelicGL₄ K _ γ) ∧
    (∀ a ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), ∀ b ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), a * b = b * a) ∧
    (∀ γ' : GL (Fin n) K, γ'.val.charpoly = γ.val.charpoly → IsConj γ γ') ∧
    (∀ b : GL (Fin n) K, b * γ = γ * b ↔ b.val ∈ Algebra.adjoin K {γ.val}) ∧
    ∃ E : Set (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)), (∃ Q, IsCompact Q ∧ E ⊆ Q) ∧ ∀ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)),
      IsFundamentalDomain ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ))) E ν
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def AdelicProperAwayFromS : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
  ∀ (S : Finset (Pl K)) (P : K[X]) (g : FiniteAdelicGLAwayFrom₂ n S), P.Separable → P.eval 0 ≠ 0 → HasCharpolyAwayFrom S g.1 P → IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧
    (∀ t : FiniteAdelicGLAwayFrom₂ n S, t ∈ ElementCentralizer g ↔ ∀ w ∉ S, (cp w t.1).val ∈ Algebra.adjoin (Fv K w) {(cp w g.1).val}) ∧
    (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : FiniteAdelicGLAwayFrom₂ n S, HasCharpolyAwayFrom S g'.1 P → IsConj g g'
def AdelicProperArchimedean : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
  ∀ g : ArchimedeanGL₄ K n, (∀ w, (g.1 w).val.charpoly.Separable) → (∀ w, (g.2 w).val.charpoly.Separable) →
    IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧ (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : ArchimedeanGL₄ K n,
      (∀ w, (g'.1 w).val.charpoly = (g.1 w).val.charpoly) → (∀ w, (g'.2 w).val.charpoly = (g.2 w).val.charpoly) →
      IsConj g g'
def AdelicProperElliptic : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
  ∀ c > 0, ∀ γ : GL (Fin n) K, Irreducible γ.val.charpoly → IsTwistedConjProperMod (ElementCentralizer (rationalToAdelicGL₄ K _ γ)).subtype id (rationalToAdelicGL₄ K _ γ) ∧
    (∀ a ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), ∀ b ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), a * b = b * a) ∧
    (∀ γ' : GL (Fin n) K, γ'.val.charpoly = γ.val.charpoly → IsConj γ γ') ∧
    (∀ b : GL (Fin n) K, b * γ = γ * b ↔ b.val ∈ Algebra.adjoin K {γ.val}) ∧
    ∃ E : Set (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)), (∃ Q, IsCompact Q ∧ E ⊆ Q) ∧ ∀ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)),
      IsFundamentalDomain ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ))) E ν
theorem adelicProperElliptic_of_ap (h : AdelicToriProperties) : AdelicProperElliptic := fun K _ _ n hn => (h K n hn).2.2.2
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology
open Matrix Polynomial
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI reE coE)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
theorem cont_coeff {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} (i : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) R => M.charpoly.coeff i := by
  have e : ∀ M : Matrix (Fin n) (Fin n) R, M.charpoly.coeff i =
      MvPolynomial.eval (fun p : Fin n × Fin n => M p.1 p.2) ((Matrix.charpoly.univ R (Fin n)).coeff i) := by
    intro M
    exact (Matrix.charpoly.univ_coeff_eval₂Hom (n := Fin n) (f := RingHom.id R) (M := fun p : Fin n × Fin n => M p.1 p.2) (i := i)).symm
  simp_rw [e]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))
theorem cont_coeffG {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} (i : ℕ) :
    Continuous fun g : GL (Fin n) R => g.val.charpoly.coeff i := (cont_coeff i).comp Units.continuous_val
theorem charpoly_conj_gl_commRing {R : Type} [CommRing R] {n : ℕ} (x g : GL (Fin n) R) :
    (x⁻¹ * g * x).val.charpoly = g.val.charpoly := by
  simp
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI reE coE tG)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cF (i : ℕ) (y : GA K (Fin n)) : ((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K :=
  ((fun w => (y.1.1 w).val.charpoly.coeff i, fun w => (y.1.2 w).val.charpoly.coeff i), y.2.val.charpoly.coeff i)
theorem continuous_charpolyCoeff_finiteAdelic (i : ℕ) : Continuous (cF (K := K) (n := n) i) :=
  ((continuous_pi fun w => (cont_coeffG i).comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))).prodMk
    (continuous_pi fun w => (cont_coeffG i).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst)))).prodMk
    ((cont_coeffG i).comp continuous_snd)
theorem cF_conj_rational_eq_charpoly_coeff (i : ℕ) (γ : GL (Fin n) K) (x : GA K (Fin n)) :
    cF i (x⁻¹ * rationalToAdelicGL₄ K _ γ * x) = ((fun w => reE w (γ.val.charpoly.coeff i), fun w => coE w (γ.val.charpoly.coeff i)),
      algebraMap K (FiniteAdeles₄ K) (γ.val.charpoly.coeff i)) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · change ((x.1.1 w)⁻¹ * GeneralLinearGroup.map (reE w) γ * x.1.1 w).val.charpoly.coeff i = _
    rw [charpoly_conj_gl_commRing]; change (γ.val.map (reE w)).charpoly.coeff i = _
    rw [Matrix.charpoly_map, coeff_map]
  · change ((x.1.2 w)⁻¹ * GeneralLinearGroup.map (coE w) γ * x.1.2 w).val.charpoly.coeff i = _
    rw [charpoly_conj_gl_commRing]; change (γ.val.map (coE w)).charpoly.coeff i = _
    rw [Matrix.charpoly_map, coeff_map]
  · change (x.2⁻¹ * GeneralLinearGroup.map (algebraMap K (FiniteAdeles₄ K)) γ * x.2).val.charpoly.coeff i = _
    rw [charpoly_conj_gl_commRing]; change (γ.val.map (algebraMap K (FiniteAdeles₄ K))).charpoly.coeff i = _
    rw [Matrix.charpoly_map, coeff_map]
theorem finite_charpoly_conj_mem_isCompact {Q : Set (GA K (Fin n))} (hQ : IsCompact Q) :
    {p : K[X] | ∃ γ : GL (Fin n) K, γ.val.charpoly = p ∧ ∃ x : GA K (Fin n), x⁻¹ * rationalToAdelicGL₄ K _ γ * x ∈ Q}.Finite := by
  classical
  let C : ℕ → Set K := fun i => {q | ((fun w => reE w q, fun w => coE w q), algebraMap K (FiniteAdeles₄ K) q) ∈ cF i '' Q}
  have hC : ∀ i, (C i).Finite := fun i => AutomorphicRepresentationsGL.K_discrete (hQ.image (continuous_charpolyCoeff_finiteAdelic i))
  let φ : K[X] → Fin (n + 1) → K := fun p i => p.coeff i
  have inj : Set.InjOn φ {p | p.natDegree ≤ n} := fun p hp q hq e => Polynomial.ext fun j => by
    by_cases hj : j ≤ n
    · exact congrFun e ⟨j, Nat.lt_succ_of_le hj⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_le.1 hj)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (not_le.1 hj))]
  let s := {p : K[X] | p.natDegree ≤ n ∧ ∀ i : Fin (n + 1), p.coeff i ∈ C i}
  have hs : s.Finite := Set.Finite.of_finite_image ((Set.Finite.pi (t := fun i : Fin (n + 1) => C i)
    fun i => hC i).subset (by rintro _ ⟨p, hp, rfl⟩ i -; exact hp.2 i)) (inj.mono fun p hp => hp.1)
  refine hs.subset ?_
  rintro p ⟨γ, rfl, x, hx⟩
  refine ⟨?_, fun i => ⟨_, hx, cF_conj_rational_eq_charpoly_coeff _ γ x⟩⟩
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI reE coE tG)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tH : GA K (Fin n) →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (tG g)
  map_one' := by simpa using AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1 (1 : AutomorphicRepresentationsGL.G1 K (Fin n))
  map_mul' a b := by simp [AutomorphicRepresentationsGL.logNormDet_mul]
theorem logModulus_conj_lattice_element (hn : 0 < n) (c : ℝ) (γ : GL (Fin n) K) (k : ℤ) (x : GA K (Fin n)) :
    tG (x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k) * x) = k * c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : tH (rationalToAdelicGL₄ K _ γ) = 1 := by simpa [tH] using AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1 ⟨_, AutomorphicRepresentationsGL.rat_mem γ⟩
  have h2 : Multiplicative.toAdd (tH (scA (aI c) : GA K (Fin n))) = c := AutomorphicRepresentationsGL.tG_scA_aI c
  have : tH (x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k) * x) = tH (scA (aI c) : GA K (Fin n)) ^ k := by
    simp only [map_mul, map_inv, map_zpow, h1, one_mul]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have e := congrArg Multiplicative.toAdd this
  rw [toAdd_zpow, h2, zsmul_eq_mul] at e
  exact e
theorem ap3 (hn : 0 < n) (c : ℝ) (hc : 0 < c) (Q : Set (GA K (Fin n))) (hQ : IsCompact Q) :
    {p : K[X] × ℤ | ∃ γ : GL (Fin n) K, γ.val.charpoly = p.1 ∧
      ∃ x : GA K (Fin n), x⁻¹ * (rationalToAdelicGL₄ K _ γ * scA (aI c) ^ p.2) * x ∈ Q}.Finite := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn AutomorphicRepresentationsGL.continuous_logNormDet.continuousOn
  set a : GA K (Fin n) := scA (aI c)
  let Qk : ℤ → Set (GA K (Fin n)) := fun k => (fun y => y * a ^ (-k)) '' Q
  have hK : {k : ℤ | |(k : ℝ) * c| ≤ B}.Finite := by
    refine (Set.finite_Icc (-⌈B / c⌉) ⌈B / c⌉).subset fun k hk => ?_
    have hk' : |(k : ℝ)| ≤ B / c := by
      rw [le_div_iff₀ hc]; simpa [abs_mul, abs_of_pos hc] using hk
    have h3 := (abs_le.1 hk')
    have h4 := Int.le_ceil (B / c)
    constructor
    · have : (-(⌈B / c⌉ : ℝ)) ≤ k := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ ⌈B / c⌉ := by linarith
      exact_mod_cast this
  refine (hK.biUnion fun k _ => (finite_charpoly_conj_mem_isCompact (hQ.image (continuous_mul_const (a ^ (-k))))).image
    fun p => (p, k)).subset ?_
  rintro ⟨p, k⟩ ⟨γ, hp, x, hx⟩
  refine Set.mem_biUnion (x := k) ?_ ⟨p, ⟨γ, hp, x, _, hx, ?_⟩, rfl⟩
  · have := hB _ hx
    rwa [logModulus_conj_lattice_element hn c γ k x, Real.norm_eq_abs] at this
  · have hcm : Commute (a ^ k) x := Commute.zpow_left (AutomorphicRepresentationsGL.adelicScalar_comm (aI c) x) k
    simp only [mul_assoc]
    rw [← mul_assoc (a ^ k), hcm.eq, mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_one]
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Arc
open AutomorphicRepresentationsGL (GA)

theorem locallyConstant_compactSupport_indicator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (J : Subgroup G)
    (o : IsOpen (J : Set G)) (k : IsCompact (J : Set G)) :
    IsLocallyConstant (fun x : G => if x ∈ J then (1 : ℂ) else 0) ∧
      HasCompactSupport (fun x : G => if x ∈ J then (1 : ℂ) else 0) := by
  have cl := J.isClosed_of_isOpen o
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro k fun x hx => if_neg hx⟩
  by_cases h : x ∈ J
  · filter_upwards [o.mem_nhds h] with y hy; simp [h, show y ∈ J from hy]
  · filter_upwards [cl.isOpen_compl.mem_nhds h] with y hy; simp [h, show y ∉ J from hy]

theorem smoother (hS : AdelicGroupProperties) (hM : SmoothedCuspFormsBounded₂) {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
    [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))}
    (hD : IsFundamentalDomain (Gam K n c) D μ) (hn : 0 < n) (hc : 0 < c) :
    LocalHarmonicAnalysis.Smoother (Gam K n c) (AdelicUnipotentRadicals K n) μ D := by
  intro U hU
  rw [Prod.one_eq_mk] at hU
  obtain ⟨U1, h1, U2, h2, hU12⟩ := mem_nhds_prod_iff.1 hU
  have S := hS K n
  have := S.lgF
  have := S.lgI
  obtain ⟨a, sa, supa, pa, a1⟩ := S.bump U1 h1
  obtain ⟨J, Jo, Jc, JU⟩ := S.tdF U2 h2
  set f : GF K n → ℂ := fun x => if x ∈ J then (1 : ℂ) else 0 with hf
  have fl := locallyConstant_compactSupport_indicator J Jo Jc
  have ac := (S.smoothInverse a sa).1
  let β : GA K (Fin n) → ℝ := fun x => (a x.1).re * (f x.2).re
  have βc : Continuous β := (Complex.continuous_re.comp (ac.comp continuous_fst)).mul
    (Complex.continuous_re.comp (fl.1.continuous.comp continuous_snd))
  have βs : HasCompactSupport β := HasCompactSupport.intro (sa.1.prod fl.2) fun x hx => by
    simp only [Set.mem_prod, not_and_or] at hx
    rcases hx with hx | hx
    · simp [β, image_eq_zero_of_notMem_tsupport hx]
    · have := image_eq_zero_of_notMem_tsupport hx
      simp only [β, mul_eq_zero]; right; rw [hf]; simp only at this ⊢; rw [this]; simp
  have f0 : ∀ y, 0 ≤ (f y).re := fun y => by simp only [hf]; split_ifs <;> simp
  have β0 : ∀ x, 0 ≤ β x := fun x => mul_nonneg (pa x.1).1 (f0 x.2)
  have β1 : β 1 ≠ 0 := by simp [β, hf, a1]
  have Zp : 0 < ∫ x, β x ∂μ := βc.integral_pos_of_hasCompactSupport_nonneg_nonzero βs β0 β1
  set Z := ∫ x, β x ∂μ
  have ca : ∀ x, ((β x : ℝ) : ℂ) = a x.1 * f x.2 := fun x => by
    have e1 : (((a x.1).re : ℝ) : ℂ) = a x.1 := Complex.ext (by simp) (by simp [(pa x.1).2])
    have e2 : (((f x.2).re : ℝ) : ℂ) = f x.2 := by simp only [hf]; split_ifs <;> simp
    simp only [β, Complex.ofReal_mul, e1, e2]
  refine ⟨fun x => β x / Z, βc.div_const _, βs.mul_right (f' := fun _ => Z⁻¹) |>.mono (fun x hx => by simpa [div_eq_mul_inv] using hx), fun x hx => hU12 ?_, fun x => div_nonneg (β0 x) Zp.le,
    by rw [integral_div, div_self Zp.ne'], fun φ hφ => ?_⟩
  · have : β x ≠ 0 := fun e => hx (by simp [e])
    simp only [β, ne_eq, mul_eq_zero, not_or] at this
    refine ⟨supa fun e => this.1 (by simp [e]), JU ?_⟩
    by_contra m; exact this.2 (by rw [hf]; simp only; rw [if_neg (show x.2 ∉ J from m)]; simp)
  · obtain ⟨C, hC⟩ := hM K n c μ D hD hn hc a f sa fl φ hφ
    refine ⟨C / Z, fun g => ?_⟩
    have : ∫ x, (((β x / Z : ℝ)) : ℂ) * φ (g * x) ∂μ = (Z : ℂ)⁻¹ * ∫ x, a x.1 * f x.2 * φ (g * x) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Complex.ofReal_div, ca]; field_simp
    rw [this, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Zp.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC g) Zp.le
end SimpleTraceFormula.Arc
end
end
section
open scoped Topology Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.ProperConjugation
open Subgroup (mem_centralizer_singleton_iff)
section pi
variable {ι : Type} {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
theorem prp_centralizer_pi {g : ∀ i, H i} (h : ∀ i, IsTwistedConjProperMod (ElementCentralizer (g i)).subtype id (g i)) : IsTwistedConjProperMod (ElementCentralizer g).subtype id g := by
  intro Q hQ
  choose C hC hx using fun i => h i _ (hQ.image (continuous_apply i))
  refine ⟨Set.univ.pi C, isCompact_univ_pi hC, fun x hxQ => ?_⟩
  choose t q hq e using fun i => hx i (x i) ⟨_, hxQ, rfl⟩
  exact ⟨⟨fun i => t i, mem_centralizer_singleton_iff.2 (funext fun i => mem_centralizer_singleton_iff.1 (t i).2)⟩,
    fun i => q i, fun i _ => hq i, funext fun i => e i⟩
theorem comm_pi {g : ∀ i, H i} (h : ∀ i, ∀ a ∈ ElementCentralizer (g i), ∀ b ∈ ElementCentralizer (g i), a * b = b * a) :
    ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a := fun a ha b hb => funext fun i =>
  h i (a i) (mem_centralizer_singleton_iff.2 (congrFun (mem_centralizer_singleton_iff.1 ha) i))
    (b i) (mem_centralizer_singleton_iff.2 (congrFun (mem_centralizer_singleton_iff.1 hb) i))
theorem conj_pi {g g' : ∀ i, H i} (h : ∀ i, IsConj (g i) (g' i)) : IsConj g g' := by
  choose c hc using fun i => isConj_iff.1 (h i)
  exact isConj_iff.2 ⟨c, funext hc⟩
end pi
section prod
variable {H₁ H₂ : Type} [Group H₁] [Group H₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
theorem prp_centralizer_prod {g : H₁ × H₂} (h₁ : IsTwistedConjProperMod (ElementCentralizer g.1).subtype id g.1) (h₂ : IsTwistedConjProperMod (ElementCentralizer g.2).subtype id g.2) :
    IsTwistedConjProperMod (ElementCentralizer g).subtype id g := by
  intro Q hQ
  obtain ⟨C₁, hC₁, hx₁⟩ := h₁ _ (hQ.image continuous_fst)
  obtain ⟨C₂, hC₂, hx₂⟩ := h₂ _ (hQ.image continuous_snd)
  refine ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, fun x hxQ => ?_⟩
  obtain ⟨t₁, q₁, hq₁, e₁⟩ := hx₁ x.1 ⟨_, hxQ, rfl⟩
  obtain ⟨t₂, q₂, hq₂, e₂⟩ := hx₂ x.2 ⟨_, hxQ, rfl⟩
  exact ⟨⟨(t₁, t₂), mem_centralizer_singleton_iff.2 (Prod.ext (mem_centralizer_singleton_iff.1 t₁.2)
    (mem_centralizer_singleton_iff.1 t₂.2))⟩, (q₁, q₂), ⟨hq₁, hq₂⟩, Prod.ext e₁ e₂⟩
theorem comm_prod {g : H₁ × H₂} (h₁ : ∀ a ∈ ElementCentralizer g.1, ∀ b ∈ ElementCentralizer g.1, a * b = b * a)
    (h₂ : ∀ a ∈ ElementCentralizer g.2, ∀ b ∈ ElementCentralizer g.2, a * b = b * a) : ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a := fun a ha b hb =>
  have ha' := mem_centralizer_singleton_iff.1 ha
  have hb' := mem_centralizer_singleton_iff.1 hb
  Prod.ext (h₁ _ (mem_centralizer_singleton_iff.2 (congrArg Prod.fst ha')) _
      (mem_centralizer_singleton_iff.2 (congrArg Prod.fst hb')))
    (h₂ _ (mem_centralizer_singleton_iff.2 (congrArg Prod.snd ha')) _
      (mem_centralizer_singleton_iff.2 (congrArg Prod.snd hb')))
theorem conj_prod {g g' : H₁ × H₂} (h₁ : IsConj g.1 g'.1) (h₂ : IsConj g.2 g'.2) : IsConj g g' := by
  obtain ⟨c₁, e₁⟩ := isConj_iff.1 h₁
  obtain ⟨c₂, e₂⟩ := isConj_iff.1 h₂
  exact isConj_iff.2 ⟨(c₁, c₂), Prod.ext e₁ e₂⟩
end prod
end SimpleTraceFormula.ProperConjugation
namespace SimpleTraceFormula
open SimpleTraceFormula.ProperConjugation
theorem ap2 : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
    ∀ g : ArchimedeanGL₄ K n, (∀ w, (g.1 w).val.charpoly.Separable) → (∀ w, (g.2 w).val.charpoly.Separable) →
    IsTwistedConjProperMod (ElementCentralizer g).subtype id g ∧ (∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) ∧ ∀ g' : ArchimedeanGL₄ K n,
      (∀ w, (g'.1 w).val.charpoly = (g.1 w).val.charpoly) → (∀ w, (g'.2 w).val.charpoly = (g.2 w).val.charpoly) →
      IsConj g g' := by
  intro K _ _ n hn g h1 h2
  exact ⟨prp_centralizer_prod (prp_centralizer_pi fun w => isTwistedConjProperMod_of_separable hn (h1 w)) (prp_centralizer_pi fun w => isTwistedConjProperMod_of_separable hn (h2 w)),
    comm_prod (comm_pi fun w => elementCentralizer_comm_of_separable hn (h1 w)) (comm_pi fun w => elementCentralizer_comm_of_separable hn (h2 w)),
    fun g' e1 e2 => conj_prod (conj_pi fun w => isConj hn (h1 w) (e1 w)) (conj_pi fun w => isConj hn (h2 w) (e2 w))⟩
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology
open Matrix Polynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
abbrev Ov (v : Pl F) := v.adicCompletionIntegers F
def CompanionMatrixOfPolynomial (n : ℕ) (p : (Fv F v)[X]) : Matrix (Fin n) (Fin n) (Fv F v) := of fun j i => (X ^ ((i : ℕ) + 1) %ₘ p).coeff j
def Good (p : (Fv F v)[X]) : Prop := ∃ a b : (Fv F v)[X], (∀ i, ‖a.coeff i‖ ≤ 1) ∧ (∀ i, ‖b.coeff i‖ ≤ 1) ∧
  a * p + b * derivative p = 1
def krylovMatrix {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (e : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun a i => (A ^ (i : ℕ) *ᵥ e) a
theorem krylovMatrix_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (e : Fin n → R) :
    (krylovMatrix A e).map f = krylovMatrix (A.map f) (f ∘ e) := by
  ext a i
  simp only [krylovMatrix, map_apply, of_apply, RingHom.map_mulVec, Matrix.map_pow]
theorem lift_int (p : (Fv F v)[X]) (h : ∀ i, ‖p.coeff i‖ ≤ 1) :
    ∃ q : (Ov v)[X], q.map (algebraMap (Ov v) (Fv F v)) = p :=
  (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (SymplecticTransfer.mem_int_iff _).2 (h i)⟩, rfl⟩)
theorem norm_unit {u : Ov v} (hu : IsUnit u) : ‖(u : Fv F v)‖ = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : ‖((u : Ov v) : Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 (u : Ov v).2
  have h2 : ‖((↑u⁻¹ : Ov v) : Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 (↑u⁻¹ : Ov v).2
  have h3 : ‖((u : Ov v) : Fv F v)‖ * ‖((↑u⁻¹ : Ov v) : Fv F v)‖ = 1 := by
    rw [← norm_mul]
    have : ((u : Ov v) : Fv F v) * ((↑u⁻¹ : Ov v) : Fv F v) = ((u * u⁻¹ : (Ov v)ˣ) : Ov v) := by
      rw [Units.val_mul]; rfl
    rw [this, mul_inv_cancel, Units.val_one]; simp
  have := norm_nonneg ((u : Ov v) : Fv F v)
  nlinarith [norm_nonneg ((↑u⁻¹ : Ov v) : Fv F v)]
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem det_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm
theorem cyc_int (hn : 0 < n) (y : GL (Fin n) (Fv F v)) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hg : Good y.val.charpoly) :
    ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), y.val * k.val = k.val * CompanionMatrixOfPolynomial n y.val.charpoly := by
  obtain ⟨hyI, -⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hy
  let φ := algebraMap (Ov v) (Fv F v)
  have φi : Function.Injective φ := Subtype.val_injective
  let Y : Matrix (Fin n) (Fin n) (Ov v) := of fun i j => ⟨y.val i j, (SymplecticTransfer.mem_int_iff _).2 (hyI i j)⟩
  have hY : Y.map φ = y.val := by ext; rfl
  obtain ⟨a, b, ha, hb, hab⟩ := hg
  obtain ⟨A, hA⟩ := lift_int a ha
  obtain ⟨B, hB⟩ := lift_int b hb
  have hQ : A * Y.charpoly + B * derivative Y.charpoly = 1 := by
    apply Polynomial.map_injective φ φi
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, ← Matrix.charpoly_map, hY, hA, hB, hab, Polynomial.map_one]
  have sep0 : Y.charpoly.Separable := ⟨A, B, hQ⟩
  let res := IsLocalRing.residue (Ov v)
  have sep : (Y.map res).charpoly.Separable := by rw [Matrix.charpoly_map]; exact sep0.map
  obtain ⟨eb, he⟩ := SupercuspidalOrbitalVanishing.ex_cyc hn sep
  choose e he' using fun i => IsLocalRing.residue_surjective (eb i)
  have hE : (krylovMatrix Y e).map res = SupercuspidalOrbitalVanishing.cm (Y.map res) eb := by
    rw [krylovMatrix_map]
    have : (res ∘ e) = eb := funext he'
    rw [this]; rfl
  have hdet : IsUnit (krylovMatrix Y e).det := by
    by_contra h
    have h0 : res (krylovMatrix Y e).det = 0 := (IsLocalRing.residue_eq_zero_iff _).2 h
    rw [← det_map', hE] at h0
    exact he h0
  have hk : IsUnit ((krylovMatrix Y e).map φ).det := by rw [det_map']; exact hdet.map φ
  let kG : GL (Fin n) (Fv F v) := ((Matrix.isUnit_iff_isUnit_det _).2 hk).unit
  have kv : kG.val = (krylovMatrix Y e).map φ := rfl
  refine ⟨kG, SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩, ?_⟩
  · rw [kv]; exact (SymplecticTransfer.mem_int_iff _).1 ((krylovMatrix Y e) i j).2
  · rw [kv, det_map']; exact norm_unit hdet
  · rw [kv, krylovMatrix_map, hY]
    exact SupercuspidalOrbitalVanishing.mul_cm_comp hn
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
section
open scoped NumberField Topology
open Matrix Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.AdelicGroupAwayFromS
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem cyc_conj (hn : 0 < n) (y : GL (Fin n) (Fv F v)) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hg : Good y.val.charpoly) :
    ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (k⁻¹ * y * k).val = CompanionMatrixOfPolynomial n y.val.charpoly := by
  obtain ⟨k, hk, e⟩ := cyc_int hn y hy hg
  refine ⟨k, hk, ?_⟩
  rw [Units.val_mul, Units.val_mul, mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]
theorem int_conj (hn : 0 < n) {y y' : GL (Fin n) (Fv F v)} (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hy' : y' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (hc : y'.val.charpoly = y.val.charpoly) (hg : Good y.val.charpoly) : ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), k * y = y' * k := by
  obtain ⟨k1, h1, e1⟩ := cyc_conj hn y hy hg
  obtain ⟨k2, h2, e2⟩ := cyc_conj hn y' hy' (hc ▸ hg)
  rw [hc, ← e1] at e2
  have e := (Units.ext e2 : k2⁻¹ * y' * k2 = k1⁻¹ * y * k1)
  refine ⟨k2 * k1⁻¹, mul_mem h2 (inv_mem h1), ?_⟩
  rw [show y' = k2 * (k1⁻¹ * y * k1) * k2⁻¹ by rw [← e]; group]
  group
theorem exists_commute_mul_integralGL_of_conj_mem (hn : 0 < n) {g : GL (Fin n) (Fv F v)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hG : Good g.val.charpoly)
    {x : GL (Fin n) (Fv F v)} (hx : x⁻¹ * g * x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ∃ t k, t * g = g * t ∧ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ x = t * k := by
  obtain ⟨k0, hk0, e⟩ := int_conj hn hg hx (charpoly_conj_gl_commRing x g) hG
  refine ⟨x * k0, k0⁻¹, ?_, inv_mem hk0, by group⟩
  rw [mul_assoc, e]; group
theorem int_ae (q : F) : ∀ᶠ w in cofinite, ‖algebraMap F (Fv F w) q‖ ≤ 1 :=
  AutomorphicRepresentationsGL.ev_int (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) q)
theorem good_ae {P : F[X]} (hP : P.Separable) : ∀ᶠ w in cofinite, Good (P.map (algebraMap F (Fv F w))) := by
  obtain ⟨a, b, hab⟩ := hP
  have ha : ∀ᶠ w in cofinite, ∀ i ∈ a.support, ‖algebraMap F (Fv F w) (a.coeff i)‖ ≤ 1 :=
    (a.support.eventually_all).2 fun i _ => int_ae _
  have hb : ∀ᶠ w in cofinite, ∀ i ∈ b.support, ‖algebraMap F (Fv F w) (b.coeff i)‖ ≤ 1 :=
    (b.support.eventually_all).2 fun i _ => int_ae _
  filter_upwards [ha, hb] with w ha hb
  have ic : ∀ (c : F[X]), (∀ i ∈ c.support, ‖algebraMap F (Fv F w) (c.coeff i)‖ ≤ 1) →
      ∀ i, ‖(c.map (algebraMap F (Fv F w))).coeff i‖ ≤ 1 := fun c hc i => by
    rw [coeff_map]
    by_cases h : i ∈ c.support
    · exact hc i h
    · rw [Polynomial.notMem_support_iff.1 h]; simp
  refine ⟨a.map _, b.map _, ic a ha, ic b hb, ?_⟩
  rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
    Polynomial.map_one]
end SimpleTraceFormula.AdelicGroupAwayFromS
end
end
