import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphicModel
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Admissibility
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalHypotheses
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory
def IrrFn {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Submodule ℂ (H → X)) : Prop :=
  P ≠ ⊥ ∧ ∀ I ≤ P, SymplecticTransfer.IsRightInvariantSpace I → I = ⊥ ∨ I = P
def ZelevinskySegmentProducts : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)),
  (∀ a t, (∀ i, (π i).Good ∧ rec' x _ (π i) = {((a, 0), t)}) →
    ∃ ρ, Rp.Good ρ ∧ AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ) ∧
  ∀ a : Fin β.r → IrrF x × ℝ, (∀ i, (π i).Good ∧ rec' x _ (π i) = {a i}) →
    (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    (∃ ρ, Rp.Good ρ ∧ AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ) ∧
    (IrrFn (AutomorphicComparison.ParabolicInducedSpace β π 0) ↔ Unlinked (l := locOf x) (∑ i, {a i}))
def ZelevinskySquareIntegrable : Prop := ∀ (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)),
  Nonempty ι → ρ.Good → ((∃ δ : SymplecticTransfer.SqInt x.v ι, IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ)) ↔ ∃ a, rec' x ι ρ = {(a, 0)})
def ZelevinskyGenericUnlinked : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, ρ.Good → GoodPsi x ψ →
  (Generic ρ ψ ↔ Unlinked (rec' x _ ρ))
def SupercuspidalSupportUnique : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β β' : SymplecticTransfer.Blocks n)
  (σ : ∀ i, Rp (GLv (β.B i) x.v)) (σ' : ∀ i, Rp (GLv (β'.B i) x.v)), ρ.Good →
  (∀ i, (σ i).Good ∧ SCusp (σ i)) → (∀ i, (σ' i).Good ∧ SCusp (σ' i)) →
  AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β σ 0) ρ → AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β' σ' 0) ρ →
  ∃ e : Fin β.r ≃ Fin β'.r, ∀ i, ∃ f : β'.B (e i) ≃ β.B i, IsIsomorphicRep (reidx f (σ i)) (σ' (e i))
def CasselmanUnramifiedClassification : Prop := ∀ (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)),
  ρ.Good → (ρ.Sph ↔ Unr (rec' x ι ρ))
def GK : Prop := ∀ (x : Pt) (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)), ρ.Good →
  (∃ e : ρ'.Y ≃ₗ[ℂ] ρ.Y, ∀ g y, e (ρ'.π g y) = ρ.π (SymplecticTransfer.starGL g) (e y)) → IsDual ρ ρ'
def Adm : Prop := ∀ x : Pt, WhittakerFunctionals.InIrrAdm x.v
structure LocalGLRepresentationTheorems : Prop where
  ht : LocalLanglandsGL
  jacquetPiatetskiShapiroShalika : JPSSRankinSelbergLocalFactors
  z1 : ZelevinskySegmentProducts
  z93 : ZelevinskySquareIntegrable
  z97 : ZelevinskyGenericUnlinked
  bz : SupercuspidalSupportUnique
  cas : CasselmanUnramifiedClassification
  gk : GK
  adm : Adm
namespace T
def LocalLanglandsCorrespondence₆ : Prop := ∀ [Fact CharCusp] (X : GaloisHodgeTateData), ∃ R : AutomorphicComparison.LLC (world X),
  (∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)),
    R.rec' ρ = rec' (pt K v) ι ρ) ∧ AutomorphicComparison.SquareIntegrableParameterBounded R
def LocalLanglandsCompatibilities : Prop := ∀ (x : Pt),
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) (z : ℂ), ρ.Good → (ρ.tw z).Good ∧
    rec' x ι (ρ.tw z) = tenP (rec' x ι ρ) (parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W))) ∧
  (∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good →
    (IsSt ρ ↔ ∃ a t, IsUnramifiedIrreducible a ∧ rec' x _ ρ = {((a, n - 1), t)}) ∧ (IsSt ρ ∨ ρ.Sph → Fixes ρ (Iw x.v n))) ∧
  (∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) z ρ, (∀ i, (π i).Good) → Rp.Good ρ →
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β π z) ρ → sup (rec' x _ ρ) = sup (∑ i, rec' x _ ((π i).tw (z i)))) ∧
  ∀ (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)) (σ : ℂ ≃+* ℂ), ρ.Good → ρ.Sph →
    (∃ e : ρ.Y ≃+ ρ'.Y, (∀ (c : ℂ) y, e (c • y) = σ c • e y) ∧ ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) →
    ρ'.Good ∧ ρ'.Sph ∧ sat (rec' x _ (ρ'.tw ((1 - (n : ℂ)) / 2))) =
      (sat (rec' x _ (ρ.tw ((1 - (n : ℂ)) / 2)))).map σ
end T
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def UC.dual (π : UC K) : UC K := π.or π.1.2.dual
def UC.abs (π : UC K) (t : ℝ) : UC K := π.or (π.1.2.twAbs (t * Complex.I))
def Cusp.parameterAtEmbedding (π : Cusp K (Fin n)) (φ : K →+* ℂ) : Multiset (ℤ × ℂ) :=
  if h : (InfinitePlace.mk φ).IsReal then restrictRealParameterToComplex (π.parR ⟨_, h⟩) else
  if φ = (InfinitePlace.mk φ).embedding then π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).map fun a => (-a.1, a.2)
end
def StrongMultiplicityOne₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)),
  (∀ᶠ v in cofinite, IsIsomorphicRep (π.loc v) (π'.loc v)) → π = π'
def isobaricSumParameter {k : Fld} [NumberField k] (S : Multiset (UC k × ℝ)) (v : AdelicSymplecticBasics.Pl k) : Par (ptV k v) :=
  S.bind fun p => shift p.2 (p.1.1.2.par (ptV k v))
def JacquetShalikaStrongMultiplicityOne : Prop := ∀ (k : Fld) [NumberField k] (S S' : Multiset (UC k × ℝ)),
  (∀ᶠ v in cofinite, sat (isobaricSumParameter S v) = sat (isobaricSumParameter S' v)) → S = S'
def ShalikaCuspidalComponentsGeneric : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (n : ℕ) (π : Cusp K.K (Fin n)) ψ,
  GoodPsi (pt K v) ψ → Generic (π.loc v) ψ
def Exp : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : UC K.K) v,
  SymmetricPowerDeduction.Loc.Small (π.par v) ∧ (π.par v).map (fun a => (a.1, -a.2)) = π.par v
def JacquetShalikaRankinSelbergConvergence : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π π' : UC K.K) (S : Finset (SymmetricPowerDeduction.Pl K)),
  (∀ v, Sum.inl v ∉ S → Unr (π.par (.inl v)) ∧ Unr (π'.par (.inl v))) → ∀ s : ℂ, 1 < s.re →
  Summable (SymmetricPowerDeduction.AutomorphicData.term (fun v k => DirichletSeriesPositivity.trPow (sat (tenP (π.par (.inl v)) (π'.par (.inl v)))) k) S s)
def RS : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π π' : UC K.K) (P Pd : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ) (ε : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ → ℂ),
  (∀ v, HasPairLAndEpsilonFactors (π.1.2.loc v) (π'.1.2.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) →
  ∃ (f g Q : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (((∀ t : ℝ, π.dual ≠ π'.abs t) ∧ Q = 1 ∧
        ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C) ∨
      ∃ t : ℝ, π.dual = π'.abs t ∧ f (t * Complex.I) ≠ 0 ∧
        Q = fun s => (s - t * Complex.I) * (s - 1 - t * Complex.I)) ∧
    (∀ s : ℂ, x₀ < s.re → ∃ a b : ℂ,
      HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a ∧
      HasProd (fun v => ((Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) b ∧
      f s * ∏ w, ParameterLFactorInv (tenP (π.par (.inr w)) (π'.par (.inr w))) s = Q s * a ∧
      g s * ∏ w, ParameterLFactorInv (dualP (tenP (π.par (.inr w)) (π'.par (.inr w)))) s = Q (1 - s) * b) ∧
    (∀ s, f s = (∏ᶠ v, ε v s) * (∏ w, parameterEpsilon (tenP (π.par (.inr w)) (π'.par (.inr w))) s) * g (1 - s)) ∧
    ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0
def trSym {K : SymmetricPowerDeduction.TotallyRealSubfield} (π : UC K.K) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (k : ℕ) : ℂ :=
  (DirichletSeriesPositivity.trPow (sat (π.par (.inl v))) k ^ 2 + DirichletSeriesPositivity.trPow (sat (π.par (.inl v))) (2 * k)) / 2
def Sym2 : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : UC K.K), 2 ≤ π.1.1 → ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop,
  ∃ (L : ℂ → ℂ) (x₀ : ℝ), MeromorphicOn L Set.univ ∧ DifferentiableOn ℂ L {s | 1 < s.re} ∧
    (∀ s : ℂ, x₀ < s.re → SymmetricPowerDeduction.AutomorphicData.HasPartialEulerProduct (trSym π) S s (L s)) ∧
    ∀ s : ℂ, s.re = 1 → meromorphicOrderAt L s ≤ 0
structure CycExt (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (s : G) (σ : k' ≃+* k')
    (η : Hecke k) : Prop where
  le : k ≤ k'
  mem : s ∈ Gal k
  res : ∀ a : k', (σ a : Qb) = s a
  hom : ∃ ξ : Gal k →* Multiplicative (ZMod d), (∀ g, ξ g = 1 ↔ (g : G) ∈ Gal k') ∧
    ξ ⟨s, mem⟩ = Multiplicative.ofAdd 1
  eta : ∃ χ : Gal k →* ℂˣ, (∀ g, χ g = 1 ↔ (g : G) ∈ Gal k') ∧ IsArt χ η
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
abbrev ptk (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ptP k inferInstance P hP
def incl (h : k ≤ k') : k →+* k' := (IntermediateField.inclusion h).toRingHom
def IsStrongBaseChange (h : k ≤ k') (π : Cusp k (Fin n)) (π' : Cusp k' (Fin n)) : Prop :=
  (∀ P hP, π'.par (ptk k' P hP) = resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP))) ∧
  (∀ φ, π'.parameterAtEmbedding φ = π.parameterAtEmbedding (φ.comp (incl h))) ∧
  ∀ (w' : RP k') (w : RP k), w'.1.comap (incl h) = w.1 → π'.parR w' = π.parR w
def IsStrongAutomorphicInduction (h : k ≤ k') (d : ℕ) (s : G) (σ : k' ≃+* k') (π' : Cusp k' (Fin m)) (π : Cusp k (Fin n)) : Prop :=
  (∀ P hP (hQ : ∀ j : ℕ, ((s ^ j)⁻¹ • P).IsMaximal),
    resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP)) = ∑ j ∈ Finset.range d,
      resP (ptk k' _ (hQ j)) (ptk k' P hP) (s ^ j) (π'.par (ptk k' _ (hQ j)))) ∧
  (∀ φ : k' →+* ℂ, π.parameterAtEmbedding (φ.comp (incl h)) =
    ∑ j ∈ Finset.range d, π'.parameterAtEmbedding (φ.comp (σ ^ j : k' ≃+* k').toRingHom)) ∧
  ∀ (w : RP k) (w' : ℕ → RP k'), (∀ j, (w' j).1 = (w' 0).1.comap (σ ^ j : k' ≃+* k').toRingHom) →
    (w' 0).1.comap (incl h) = w.1 → π.parR w = ∑ j ∈ Finset.range d, π'.parR (w' j)
end
def ArthurClozelCyclicBaseChange : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η
  (C : CycExt k k' d s σ η), d.Prime →
  (∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.tw η ≠ π → ∃ π', IsStrongBaseChange C.le π π' ∧ π'.cj σ = π') ∧
  (∀ (n : ℕ) (π' : Cusp k' (Fin n)), 0 < n → π'.cj σ = π' → (∃ π, IsStrongBaseChange C.le π π') ∧
    ∀ π₁ π₂, IsStrongBaseChange C.le π₁ π' → IsStrongBaseChange C.le π₂ π' → ∃ i : ℕ, π₂ = (fun π => π.tw η)^[i] π₁) ∧
  ∀ (m : ℕ) (π' : Cusp k' (Fin m)), 0 < m → π'.cj σ ≠ π' →
    ∃ π : Cusp k (Fin (m * d)), IsStrongAutomorphicInduction C.le d s σ π' π ∧ π.tw η = π
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc
section real
variable {n : ℕ}
abbrev 𝔤 (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) ℝ
abbrev U𝔤 (n : ℕ) := UniversalEnvelopingAlgebra ℝ (𝔤 n)
def HarishChandraValue (lam : Fin n → ℕ) (z : U𝔤 n) (c : ℝ) : Prop :=
  z - algebraMap ℝ _ c ∈ Submodule.span (U𝔤 n) ({x | ∃ X : 𝔤 n, Rad (wtB n) (1 + X.val) ∧
      x = UniversalEnvelopingAlgebra.ι ℝ X} ∪ {x | ∃ (X : 𝔤 n) (h : Fin n → ℝ),
      X.val = diagonal (Sum.elim h fun i => -h i) ∧ x = UniversalEnvelopingAlgebra.ι ℝ X -
        algebraMap ℝ _ (∑ i, ((lam i : ℝ) - (n - (i : ℕ))) * h i)})
attribute [local instance 100] LieRing.ofAssociativeRing in
def InfChar (σ : URep (Sp n ℝ)) (lam : Fin n → ℕ) : Prop :=
  ∃ (Y : Submodule ℝ σ.E) (L : 𝔤 n →ₗ⁅ℝ⁆ Module.End ℝ Y), (∀ u, u ∈ Y ↔ σ.IsKFiniteVector (Kre n) u) ∧
    (∀ (X : 𝔤 n) (γ : ℝ → Sp n ℝ) (u : Y), (∀ t, (γ t).val = NormedSpace.exp (t • X.val)) →
      HasDerivAt (fun t => σ.ρ (γ t) u) (L X u : σ.E) 0) ∧
    ∀ z ∈ Subalgebra.center ℝ (U𝔤 n), ∀ c, HarishChandraValue lam z c →
      UniversalEnvelopingAlgebra.lift ℝ L z = algebraMap ℝ _ c
def IsDiscreteSeries (σ : URep (Sp n ℝ)) (lam : Fin n → ℕ) : Prop :=
  (∃ u, u ≠ 0 ∧ MemLp (σ.co u u) 2 (haarAny _)) ∧ InfChar σ lam
def Reg (lam : Fin n → ℕ) : Prop := StrictAnti lam ∧ ∀ i, 0 < lam i
def discreteSeriesSumParameter (lam : Fin n → ℕ) : Multiset (SymmetricPowerDeduction.RI × ℝ) := (.inl (decide (Odd n), 0), 0) ::ₘ
  Finset.univ.val.map fun i => (.inr (⟨2 * (lam i - 1) + 2, by omega⟩, 0), 0)
def HechtSchmidLeadingExponents : Prop := ∀ (n : ℕ) (σ : URep (Sp n ℝ)) (lam : Fin n → ℕ), Reg lam → IsDiscreteSeries σ lam →
  AutomorphicComparison.LeadExp σ lam
end real
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def SubFn {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Set (H → X))
    (𝒲 : Submodule ℂ (H → ℂ)) : Prop := ∃ (A : Submodule ℂ (H → X)) (T : (H → X) →ₗ[ℂ] (H → ℂ)),
  (A : Set _) ⊆ P ∧ IsRightInvariantSpace A ∧ A.map T = 𝒲 ∧ ∀ g, ∀ f ∈ A, T (rt g f) = rt g (T f)
def unramifiedPrincipalSeries (v : Pl F) (t : Fin n → ℂˣ) : Set (Sp n (Fv F v) → ℂ) := {f | FSmooth f ∧
  ∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ (μ : Fin n → ℤ) (k : Fin n → (Fv F v)ˣ) g, (∀ i, ‖(k i).val‖ = 1) →
    f (mS (tμ n v μ * dg k) * u * g) = (∏ i, (t i : ℂ) ^ μ i) * (δBh n v μ : ℂ) * f g}
def CasselmanShalikaSymplecticFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) ψ
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)), OddUnram v ψ → IsWhittakerModel₂ ψ 𝒲 → ∀ W ∈ 𝒲, IsNormalizedSphericalSp W →
  ∃ t, SubFn (unramifiedPrincipalSeries v t) 𝒲 ∧ IsCasselmanShalikaSp t W
abbrev Blk (lam : Fin n → ℤ) (c : ℤ) := {a : Fin n // lam a = c}
def HasBlk {lam : Fin n → ℤ} (τ : LeviSquareIntegrable v lam) (c : ℤ) (δ : Rp (GLv (Blk lam c) v)) : Prop := δ.Good ∧
  ∃ j : δ.Y →ₗ[ℂ] τ.V, j ≠ 0 ∧ ∀ (a : GLv (Blk lam c) v) (g : GL (Fin n) (Fv F v)) (l : leviSp v lam),
    l.1 = mS g → (∀ i i', g.val i i' = if h : lam i = c ∧ lam i' = c then a.val ⟨i, h.1⟩ ⟨i', h.2⟩
      else (1 : Matrix (Fin n) (Fin n) _) i i') → ∀ y, j (δ.π a y) = τ.π l (j y)
def SymplecticBlockSupercuspidal {lam : Fin n → ℤ} (τ : LeviSquareIntegrable v lam) : Prop := ∀ x y, ∃ C, IsCompact C ∧ ∀ g : leviSp v lam,
  (∀ a b, wtL lam a ≠ 0 → g.1.val a b = (1 : Matrix _ _ _) a b) → τ.ip x (τ.π g y) ≠ 0 → g ∈ C
end loc
def Dat (x : WeilDeligneTheory.Pt) {n : ℕ} (𝒲 : Submodule ℂ (Sp n x.K → ℂ)) (lam : Fin n → ℤ) (τ : LeviSquareIntegrable x.v lam)
    (r : ℤ → ℝ) (φ : WeilDeligneTheory.Par x) : Prop := Antitone lam ∧ (∀ a, 0 ≤ lam a) ∧ SubFn (NormalizedParabolicInduction x.v τ r) 𝒲 ∧
  ∃ δ : ∀ c, Rp (GLv (Blk lam c) x.v), (∀ c ∈ (Finset.univ.image lam).filter (0 < ·), HasBlk τ c (δ c) ∧
      ∃ d : SqInt x.v (Blk lam c), δ c = AutomorphicComparison.squareIntegrableRep d) ∧
    φ = ∑ c ∈ (Finset.univ.image lam).filter (0 < ·), shift (r c) (rec' x _ (δ c))
section glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def At (v : Pl F) (g : Sp n (Fv F v)) (h : SymplecticTransfer.GA F S0 n) : Prop := h.1.1 = 1 ∧
  (∀ w : S0, HEq (h.1.2 w) g ∧ w.1 = v ∨ h.1.2 w = 1 ∧ w.1 ≠ v) ∧
  ∀ w : Pf F S0, HEq (spMap (finiteAdeleEval w) h.2) g ∧ w.1 = v ∨ spMap (finiteAdeleEval w) h.2 = 1 ∧ w.1 ≠ v
def locPsi (ψ : GlobalAddCharacter F S0) (v : Pl F) : AddChar (Fv F v) Circle :=
  if h : v ∈ S0 then ψ.ψS ⟨v, h⟩ else ψ.loc ⟨v, h⟩
def IsWhittakerComponent (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ : Submodule ℂ (SymplecticTransfer.GA F S0 n → ℂ)) (v : Pl F)
    (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Prop := IsWhittakerModel₂ (locPsi ψ v) 𝒲 ∧
  ∀ φ ∈ σ, IsSmoothKFiniteSp φ → ∀ (j : Sp n (Fv F v) → SymplecticTransfer.GA F S0 n), (∀ g, At v g (j g)) → ∀ g₀,
    (fun g => Wφ ψ m φ (j g * g₀)) ∈ 𝒲
def FlathWhittakerSp (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) : Prop := ∀ σ, SymplecticTransfer.IsCusp m σ →
  (∀ w, ∃ E, Contains m σ E (realPlaceEmbeddingSp w)) ∧ ∀ v : S0, ∃ E, Contains m σ E (jS v) ∧ (SymplecticTransfer.Generic ψ m σ →
    ∃ (𝒲 : _) (T : E.E →ₗ[ℂ] (Sp n (Fv F v.1) → ℂ)), IsWhittakerComponent ψ m σ v.1 𝒲 ∧
      (∀ u, E.IsKFiniteVector (Kv n v.1) u → T u ∈ 𝒲 ∧ (T u = 0 → u = 0) ∧ ∀ g, T (E.ρ g u) = rt g (T u)) ∧
      ∀ W ∈ 𝒲, ∃ u, E.IsKFiniteVector (Kv n v.1) u ∧ T u = W)
end glob
open SymmetricPowerDeduction
def SymPole {K : TotallyRealSubfield} (π : UC K.K) : Prop := ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∃ (L : ℂ → ℂ) (x₀ : ℝ),
  MeromorphicOn L Set.univ ∧ (∀ s : ℂ, x₀ < s.re → AutomorphicData.HasPartialEulerProduct (trSym π) S s (L s)) ∧
    meromorphicOrderAt L 1 < 0
def parI {K : TotallyRealSubfield} (S : Multiset (UC K.K)) (v : SymmetricPowerDeduction.Pl K) : (WeilDeligneTheory.loc K v).Par := S.bind fun π => π.par v
def Form {K : TotallyRealSubfield} (n : ℕ) (S : Multiset (UC K.K)) : Prop := S.Nodup ∧ (S.map (·.1.1)).sum = 2 * n + 1 ∧
  (∀ π ∈ S, π.dual = π ∧ SymPole π) ∧ ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, (sat (parI S (.inl v))).prod = 1
abbrev LocalLanglandsFunction : Type := ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (n : ℕ), AddChar (Fv K.K v) Circle →
  Submodule ℂ (Sp n (Fv K.K v) → ℂ) → WeilDeligneTheory.Par (WeilDeligneTheory.pt K v)
def Lift (LL : LocalLanglandsFunction) {K : TotallyRealSubfield} {S0 : Finset (TotallyRealFieldFinitePlace K)} {n : ℕ} (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n)
    (σ : Submodule ℂ (SymplecticTransfer.GA K.K S0 n → ℂ)) (S : Multiset (UC K.K)) : Prop :=
  (∀ v 𝒲, IsWhittakerComponent ψ m σ v 𝒲 → parI S (.inl v) = LL K v n (locPsi ψ v) 𝒲) ∧
  ∀ w lam E, Reg lam → Contains m σ E (realPlaceEmbeddingSp w) → (IsDiscreteSeries E lam ↔ parI S (.inr w) = discreteSeriesSumParameter lam)
structure IsLocalLift (LL : LocalLanglandsFunction) : Prop where
  up : ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ, 0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ →
    ∃ S, Form n S ∧ Lift LL ψ m σ S
  down : ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) S, 0 < n → Form n S →
    ∃ σ, SymplecticTransfer.IsCusp m σ ∧ SymplecticTransfer.Generic ψ m σ ∧ Lift LL ψ m σ S
  unr : ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v 𝒲 t, 0 < n → SymplecticTransfer.IsCusp m σ →
    SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → OddUnram v (locPsi ψ v) → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) →
    SubFn (unramifiedPrincipalSeries v t) 𝒲 → Unr (LL K v n (locPsi ψ v) 𝒲) ∧
      sat (LL K v n (locPsi ψ v) 𝒲) = Finset.univ.val.map (soEig t)
  std : ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v 𝒲, 0 < n → SymplecticTransfer.IsCusp m σ →
    SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → ∃ lam τ r φ φ₀, Dat (WeilDeligneTheory.pt K v) 𝒲 lam τ r φ ∧ (∀ c, 0 ≤ r c) ∧
      IsTemperedParameter₂ φ₀ ∧ LL K v n (locPsi ψ v) 𝒲 = φ + φ₀ + dualP φ
  ds : ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v 𝒲, 0 < n → SymplecticTransfer.IsCusp m σ →
    SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → (∃ τ r, Dat (WeilDeligneTheory.pt K v) 𝒲 0 τ r 0) →
    ∃ lam τ r φ φ₀, Dat (WeilDeligneTheory.pt K v) 𝒲 lam τ r φ ∧ SymplecticBlockSupercuspidal τ ∧
      sup (LL K v n (locPsi ψ v) 𝒲) = sup (φ + φ₀ + dualP φ)
def CKPSSGenericSymplecticFunctoriality : Prop := ∃ LL, IsLocalLift LL
end AutomorphicRepresentationsGL.Sp
end
end
