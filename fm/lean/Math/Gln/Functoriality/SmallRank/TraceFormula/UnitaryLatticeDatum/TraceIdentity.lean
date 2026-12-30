import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SymmetricSpace
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace UnitaryTraceIdentity
open SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
def UnitaryTestFunctionsCuspidal (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E 𝔅)) : Prop := ∀ a : A.ArchimedeanUnitaryProduct → ℂ, Continuous a → HasCompactSupport a →
  ∀ (W : UnitaryTraceComparison.Half E) u c (L : FrameLevel₂ Z) (τ : LevelTestFunction L W), okT u c L τ → c.Nonempty → CuspFn g.𝒩 (g.tensorTestFunction₂ a fun x => τ.f x.1)
theorem haar_eq {X : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] (ν μ : Measure X) [IsTwoSidedHaarMeasure ν]
    [μ.IsHaarMeasure] : ∃ r : ℝ≥0, r ≠ 0 ∧ μ = (r : ℝ≥0∞) • ν := by
  refine ⟨Measure.haarScalarFactor μ ν, ?_, Measure.isMulLeftInvariant_eq_smul μ ν⟩
  intro h
  have e := Measure.isMulLeftInvariant_eq_smul μ ν
  rw [h] at e
  simp at e
  exact (Measure.IsHaarMeasure.toIsOpenPosMeasure (μ := μ)).open_pos Set.univ isOpen_univ Set.univ_nonempty (by simp [e])
theorem finiteTrace_smul {V : Type} [AddCommGroup V] [Module ℂ V] (B : Module.End ℂ V) (c : ℂ) (hc : c ≠ 0) :
    finiteRankTrace₃ (c • B) = c * finiteRankTrace₃ B := by
  unfold finiteRankTrace₃
  have h := LinearMap.range_smul B c hc
  rw [← LinearMap.trace_conj' _ (LinearEquiv.ofEq _ _ h), ← smul_eq_mul, ← map_smul]
  congr 1
theorem finsum_const_mul_complex {α : Type} (F : α → ℂ) (c : ℂ) : ∑ᶠ q, c * F q = c * ∑ᶠ q, F q :=
  (mul_finsum F c).symm
theorem unitaryOrbitalSum_smul (A : Arc (E := E) 𝔅 (2 * n + 1)) (μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (χ : Polynomial E → ℂ) (f : FiniteAdelicUnits₃ E 𝔅 → ℂ)
    (c : ℝ≥0) : A.UnitaryGeometricSum ((c : ℝ≥0∞) • μ) χ f = (c : ℂ) * A.UnitaryGeometricSum μ χ f := by
  simp only [Arc.UnitaryGeometricSum, quotientIntegral_smul_measure]
  rw [← finsum_const_mul_complex]
  congr 1; ext q; split_ifs <;> ring
theorem unitary_traceIdentity_of_kernel_trace (hGeo : Geo) (hlef : EulerPoincareLefschetz) (hSoft : Soft) (hEllipticOrbitsProper : EllipticOrbitsProper) (hREG : RegularVanishing) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching)
    (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) [LG A.ArchimedeanGLProduct] [LG A.ArchimedeanUnitaryProduct] (l : AlgebraicWeight A) (q : MatFr A Z) (c : Finset (AdelicSymplecticBasics.Pl E))
    (hc : c.Nonempty) (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E 𝔅)) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A']
    [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    (S : Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) (hset : UnitarySetting A g S w fun i x => (l.ξ i x).trace)
    (hcusp : UnitaryTestFunctionsCuspidal Z g) (M : AutomorphicComparison.Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (I : Module.End ℂ M.Y) (hM : IsSmoothAdmissibleUnitarisable M) (ε : ℂ) (hε : ε * ε = 1)
    (hI : I = ε • 1)
    (htr : ∀ V, IsOpen V → (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
      CuspFn g.𝒩 (g.tensorTestFunction₂ (fun x => w.φ Φ ((1 : A.ArchimedeanUnitaryProduct)⁻¹ * x)) f) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ ((1 : A.ArchimedeanUnitaryProduct)⁻¹ * x)) f) (g.θ x) x ∂g.μ = finiteRankTrace₃ (I * opR g.μf M f)) :
    TrG Z l c M ε := by
  have hN : 0 < 2 * n + 1 := by omega
  obtain ⟨-, -, lgH, lgG, -, tdG, -, -, -, -⟩ := hSoft E 𝔅 (2 * n + 1) A hN
  have := g.hf
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  refine ⟨hM, fun μ hμ => ?_⟩
  obtain ⟨r, hr, rfl⟩ := haar_eq g.μf μ
  refine ⟨inferInstance, fun W u L τ hok => ?_⟩
  have hlcc : IsLocallyConstantCompactSupport₂ (fun x : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f x.1) := (hAM hLM hSoft E n 𝔅 A Z hE hn L W τ).2.2.2.1
  obtain ⟨-, reg, -, van⟩ := hREG hSoft hAM hLM hEllipticOrbitsProper hSCO E n 𝔅 A Z hE hn W u c L τ hok (Or.inl ⟨⟨q⟩, hc⟩)
  obtain ⟨prp, fin⟩ := hEllipticOrbitsProper hSoft E n 𝔅 A Z hE hn (Or.inl ⟨q⟩)
  obtain ⟨V, hV, hKV, hgeo⟩ := (hGeo hlef hSoft E 𝔅 (2 * n + 1) A hN prp fin A' ι κ δ).2 g S w _ hset τ.f hlcc reg
    (fun b hb he hg => van g.μf inferInstance inferInstance b hb he hg)
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have pk := eulerPoincare_continuous_hasCompactSupport w hΦ (1 : A.ArchimedeanUnitaryProduct)⁻¹
  have key := (hid _ hlcc (hcusp _ pk.1 pk.2 W u c L τ hok hc)).symm.trans (hgeo Φ hΦ hsupp)
  rw [hI, smul_mul_assoc, one_mul, finiteTrace_smul _ _ hε0] at key
  unfold trR
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf tdG M hM.1 _ hlcc r hr, finiteTrace_smul _ _ (by exact_mod_cast hr), unitaryOrbitalSum_smul, AlgebraicWeight.χ, ← key]
  linear_combination (↑↑r * finiteRankTrace₃ (opR g.μf M fun x => τ.f x.1)) * (-hε)
end UnitaryTraceIdentity
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open UnitaryLift (V Ov Split ixE)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
section br
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def IsIrreducibleUnitaryRep {G : Type} [Group G] [TopologicalSpace G] (X : SymplecticTransfer.URep G) : Prop := (LocalHarmonicAnalysis.ur X).IrrSub ⊤
def OccursAlongFactor (X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct) (j : A.I) (Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (A.S j))) : Prop :=
  ∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners Y (LocalHarmonicAnalysis.ur X) (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j), T ≠ 0
abbrev fU (X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct) (j : A.I) : LocalHarmonicAnalysis.UnitaryContinuousRep (UnitaryWhittaker.UC (A.S j)) :=
  (LocalHarmonicAnalysis.ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (A.S i)) j) (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (A.S i)) j)
def IsIsotypicOnFactor (X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct) (j : A.I) (Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (A.S j))) : Prop :=
  (⨆ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners Y (fU X j) (MonoidHom.id _), LinearMap.range T.toLinearMap).topologicalClosure = ⊤
def EmbedsInCochains₂ (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E 𝔅)) (M : AutomorphicComparison.Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (N : Submodule ℂ M.Y)
    (Zs : Submodule ℂ g.π.E) : Prop :=
  ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y)
def IsHarmonicInvariantCochain {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {S : Sym G A' ι κ} (w : S.CoefficientSystem δ) (π : LocalHarmonicAnalysis.UnitaryContinuousRep G)
    (c : Finset ι × δ → π.E) : Prop :=
  c ∈ w.RelativeLieCochains π ∧ ∀ p, S.SmV π (c p) ∧
    ∑ j, S.DL π (S.Y j) (S.DL π (S.Y j) (c p)) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) (c p)) = (w.cas : ℂ) • c p
structure UnitaryGlobalLatticeDatum [LG A.ArchimedeanUnitaryProduct] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (l : AlgebraicWeight A) (S : Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E 𝔅)) :
    Prop where
  set : UnitarySetting A g S w fun i x => (l.ξ i x).trace
  smoothnessCondition : g.SmoothedCuspFormsBounded₃ S
  cusp : UnitaryTraceIdentity.UnitaryTestFunctionsCuspidal Z g
  θ : ∀ x, g.θ x = x
  finiteAdelicGroupCondition : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E 𝔅)
  comp : ∀ Zs, g.π.IrrSub Zs → ∃ X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct, IsIrreducibleUnitaryRep X ∧ IsArchComponent g X Zs ∧ ∀ j, ∃ Y, IsIrreducibleUnitaryRep Y ∧ IsIsotypicOnFactor X j Y
  dg : ∀ M i I, IsHarm g w 1 M i I → ∀ Zs X, g.π.IrrSub Zs → IsIrreducibleUnitaryRep X → IsArchComponent g X Zs → ∀ D : ℕ,
    (∀ c, IsHarmonicInvariantCochain w (LocalHarmonicAnalysis.ur X) c → ∀ p, p.1.card ≠ D → c p = 0) → ∀ y, (∀ p, i y p ∈ Zs) → ∀ p, p.1.card ≠ D → i y p = 0
  nv : ∀ M i I, IsHarm g w 1 M i I → ∀ Zs X, g.π.IrrSub Zs → IsIrreducibleUnitaryRep X → IsArchComponent g X Zs →
    (∃ c, IsHarmonicInvariantCochain w (LocalHarmonicAnalysis.ur X) c ∧ c ≠ 0) → part g i Zs ≠ ⊥
  int : ∀ M i I, IsHarm g w 1 M i I → ∀ (κ : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E) (σ0 : UnitaryLift.Sigma0 ψ n κ) σ 𝒲 z, UnitaryLift.InT m σ0 σ 𝒲 z →
    ∃ Zs, g.π.IrrSub Zs ∧
      (∀ X, IsIrreducibleUnitaryRep X → IsArchComponent g X Zs → ∀ j Y, IsIrreducibleUnitaryRep Y → IsIsotypicOnFactor X j Y → ∀ lam : Fin (2 * n + 1) → ℂ,
        UnitaryWhittaker.InfChar (σ0.re (UnitaryCoefficientWeight.pl (A.φ j))) (fun t => lam (ixE n t)) → UnitaryWhittaker.InfChar Y lam) ∧
      ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₂ g M i N Zs →
        (∀ v, Split v → ∀ (w : Ov v) hw, ∃ ρ, UnitaryLift.IsIsomorphicViaPlace w (𝒲 v) ρ ∧ IsSplitLocalComponent₂ M N w.1 (Z.pull hw ρ)) ∧
        ∀ v (hv : ¬ Split v) (h : SymplecticTransfer.IsRightInvariantSpace (𝒲 v)), IsInertLocalComponent Z M N hv (AutomorphicComparison.invariantSubrepresentation (𝒲 v) h)
end br
def UnitaryLatticeDatum₂ : Prop := Soft → SimpleTraceFormula.AdelicGroupProperties → SimpleTraceFormula.SupercuspidalCoefficients → SimpleTraceFormula.AdelicToriProperties → UnitaryWhittaker.UnitaryMeasureAll → UnitaryWhittaker.TDec → UnitaryWhittaker.EndGlob → UnitaryWhittaker.StAdm → FiniteLevelHarmonicStatement → UnitaryAdelicSplitting →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (m : UnitaryLift.BorelRadicalQuotientMeasure E n)
    (A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)) (Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)) (q : MatFr A Z) (l : AlgebraicWeight A), UnitaryLift.Unr E → 1 ≤ n →
    (∀ b, q.α b = Matrix.reindex (ixE n) (ixE n) b) → (∀ i, A.φ i = AutomorphicRepresentationsGL.coE (UnitaryCoefficientWeight.pl (A.φ i))) →
    (∀ i, A.S i = (q.gi i).val * Matrix.reindex (ixE n) (ixE n) (UnitaryLift.OddFormMatrix n ℂ) * ((q.gi i)⁻¹).val) →
    (∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v)) →
    LG A.ArchimedeanGLProduct ∧ LG A.ArchimedeanUnitaryProduct ∧ ∀ [LG A.ArchimedeanUnitaryProduct] (ι κ δ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ]
      [DecidableEq δ] (S : Sym A.ArchimedeanUnitaryProduct (A.I → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ι κ) (w : S.CoefficientSystem δ),
      UnitarySymmetricSpaceAlgebraic A.sg l.ξ S w → (∀ x i, S.r x i = (x i).1.val) → ∃ g, UnitaryGlobalLatticeDatum Z m l S w g
end UnitaryBaseChange
end
end
