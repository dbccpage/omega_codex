import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AutomorphicComparison (Rp)
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
structure Glob (G Gf : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group Gf] [TopologicalSpace Gf]
    [MeasurableSpace Gf] where
  H : Type
  [grp : Group H]
  [top : TopologicalSpace H]
  [ms : MeasurableSpace H]
  [lg : LG H]
  Γ : Subgroup H
  [cnt : Countable Γ]
  μ : Measure H
  [uh : IsTwoSidedHaarMeasure μ]
  D : Set H
  𝒩 : Set (Subgroup H)
  hD : IsFundamentalDomain Γ D μ
  vol : μ D < ⊤
  disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite
  closed : ∀ U ∈ 𝒩, IsClosed (U : Set H)
  e : H ≃ₜ* G × Gf
  μG : Measure G
  μf : Measure Gf
  hG : IsTwoSidedHaarMeasure μG
  hf : IsTwoSidedHaarMeasure μf
  prod : μ.map e = μG.prod μf
  θ : H ≃ₜ* H
  aut : Aut Γ 𝒩 μ θ
  θθ : ∀ x, θ (θ x) = x
  compactApproximateIdentity₂ : CompactApproximateIdentity (LC 𝒩 hD) μ
attribute [instance] Glob.grp Glob.top Glob.ms Glob.lg Glob.cnt Glob.uh
section abs
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) (S : Sym G A ι κ)
abbrev Glob.π : UnitaryContinuousRep g.H := LC g.𝒩 g.hD
def Glob.j1 : G →* g.H := g.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)
def Glob.j2 : Gf →* g.H := g.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)
abbrev Glob.π1 : UnitaryContinuousRep G := g.π.comp g.j1 (g.e.symm.continuous.comp (continuous_id.prodMk continuous_const))
def Glob.tensorTestFunction₂ (a : G → ℂ) (f : Gf → ℂ) (x : g.H) : ℂ := a (g.e x).1 * f (g.e x).2
def Glob.SmoothedCuspFormsBounded₃ : Prop := ∀ (a : G → ℂ) (f : Gf → ℂ), HasCompactSupport a →
  (∀ x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, a y = F (S.r y)) → IsLocallyConstantCompactSupport₂ f →
  ∀ φ ∈ SymplecticTransfer.C2 g.Γ g.𝒩 g.μ g.D, ∃ C, ∀ y, ‖∫ x, g.tensorTestFunction₂ a f x * φ (y * x) ∂g.μ‖ ≤ C
def Glob.Th (s₀ : G) (θf : Gf → Gf) : Prop := (∀ x, g.e (g.θ x) = (s₀ * S.θ (g.e x).1 * s₀⁻¹, θf (g.e x).2)) ∧
  s₀ ∈ S.K ∧ s₀ * s₀ = 1
variable {S} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
structure IsHarm (s₀ : G) (M : Rp Gf) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (I : Module.End ℂ M.Y) : Prop where
  inj : Function.Injective i
  range : ∀ c, c ∈ LinearMap.range i ↔ c ∈ w.RelativeLieCochains g.π1 ∧ ∀ p, c p ∈ OpenFixedVectors g.π g.j2 ∧ S.SmV g.π1 (c p) ∧
    ∑ j, S.DL g.π1 (S.Y j) (S.DL g.π1 (S.Y j) (c p)) - ∑ a, S.DL g.π1 (S.X a) (S.DL g.π1 (S.X a) (c p)) = (w.cas : ℂ) • c p
  eqv : ∀ x y p, i (M.π x y) p = g.π.ρ (g.j2 x) (i y p)
  act : ∃ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ ∧ ∀ y, i (I y) =
    w.sθ (I₀.toLinearEquiv.toLinearMap ∘ₗ (g.π.ρ (g.j1 s₀)).toLinearEquiv.toLinearMap) (i y)
  hm : IsSmoothAdmissibleUnitarisable M
  span : ⨆ Z ∈ {Z | g.π.IrrSub Z}, (Submodule.pi Set.univ fun _ => Z).comap i = ⊤
  closed : ∀ Z, g.π.IrrSub Z → (∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) → ∀ c ∈ w.RelativeLieCochains g.π1, (∀ p, c p ∈ Z ∧ c p ∈ OpenFixedVectors g.π g.j2) →
    c ∈ LinearMap.range i ∧ w.d g.π1 c = 0
def AutAt : Prop := LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Gf → g.SmoothedCuspFormsBounded₃ S → w.I * w.I = 1 → ∀ s₀ θf, g.Th S s₀ θf →
  ∃ M i I, IsHarm g w s₀ M i I ∧ I * I = 1 ∧ (∀ x, I * M.π x = M.π (θf x) * I) ∧
    ∀ V, IsOpen V → (S.K : Set G) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
      CuspFn g.𝒩 (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) (g.θ x) x ∂g.μ = finiteRankTrace₃ (I * opR g.μf M f)
end abs
def HarmonicModuleStatement : Prop := EulerPoincareExists → EulerPoincareCasimirEigenvalue → EulerPoincareHomotopicToIdentity → EulerPoincareDecomposition → ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [LG G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  (g : Glob G Gf) (S : Sym G A ι κ) (w : S.CoefficientSystem δ), AutAt g w
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
abbrev Arc.ArchimedeanGLProduct : Type := A.I → GL (Fin N) ℂ
abbrev Arc.ArchimedeanUnitaryProduct : Type := ∀ i, UnitaryWhittaker.UC (A.S i)
scoped instance (priority := high) instMeasurableSpaceHI : MeasurableSpace A.ArchimedeanGLProduct := borel _
scoped instance (priority := high) : MeasurableSpace A.ArchimedeanUnitaryProduct := borel _
def Arc.gl (i : A.I) : 𝔅ˣ →* GL (Fin N) ℂ := Units.map (A.ψ i).toMonoidHom
def Arc.chi (t : A.I → GL (Fin N) ℂ → ℂ) (p : E[X]) : ℂ :=
  if h : ∃ γ : 𝔅ˣ, minpoly E γ.val = p then ∏ i, t i (A.gl i h.choose) else 0
def IsRegularSemisimpleUnit (N : ℕ) (γ : 𝔅ˣ) : Prop := (minpoly E γ.val).Separable ∧ (minpoly E γ.val).natDegree = N
def Arc.EllI (γ : 𝔅ˣ) : Prop := ∀ i, ∀ z : ℂ, (A.ψ i γ.val).charpoly.IsRoot z → ‖z‖ = 1
section
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
structure TwistedSetting (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (s₀ : A.ArchimedeanGLProduct) (t : A.I → GL (Fin N) ℂ → ℂ) :
    Prop where
  mem : ∀ x, x ∈ g.Γ ↔ ∃ (b : 𝔅ˣ) (k : ℤ), g.e x =
    (fun i => A.gl i b * Matrix.GeneralLinearGroup.scalar _ (Units.mk0 2 two_ne_zero) ^ k, rat b)
  s : ∀ i, (s₀ i).val = A.S i
  th : g.Th S s₀ fun y => (star y)⁻¹
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).valᴴ * (k i).val = 1
  θ : ∀ x i, (S.θ x i).val = ((x i)⁻¹).valᴴ
  ell : ∀ k ∈ S.K, (∀ i, (k i * k i).val.charpoly.Separable) → S.Ell k
  cls : ∀ i x y, t i (x * y) = t i (y * x)
  tr : ∀ x, (w.I * w.W x).trace = ∏ i, t i (S.θ x i * x i)
structure UnitarySetting (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E 𝔅)) (S : Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) (t : A.I → GL (Fin N) ℂ → ℂ) : Prop where
  mem : ∀ x, x ∈ g.Γ ↔ ∃ b : UnitarySubgroupOfUnits 𝔅, (∀ i, ((g.e x).1 i).1 = A.gl i b.1) ∧ (g.e x).2 = rationalUnitaryInclusion b
  th : g.Th S 1 id
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).1.valᴴ * (k i).1.val = 1
  θ : ∀ x, S.θ x = x
  ell : ∀ k ∈ S.K, (∀ i, (k i).1.val.charpoly.Separable) → S.Ell k
  cls : ∀ i x y, t i (x * y) = t i (y * x)
  tr : ∀ x, (w.I * w.W x).trace = ∏ i, t i (x i).1
end
def EllipticOrbitsProperAt : Prop := (∀ b : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b) → A.EllI (twistedNorm₂ b) →
    IsTwistedConjProperMod ((twC b).map (rat (E := E))).subtype (fun x => (star x)⁻¹) (rat b)) ∧
  ∀ b : UnitarySubgroupOfUnits 𝔅, IsRegularSemisimpleUnit (E := E) N b.1 → A.EllI b.1 →
    IsTwistedConjProperMod ((Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E))).subtype id (rationalUnitaryInclusion b)
def FinAt : Prop := (∀ Q : Set (FiniteAdelicUnits₃ E 𝔅), IsCompact Q → {q : Quotient (twS 𝔅) | IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ q.out) ∧
    A.EllI (twistedNorm₂ q.out) ∧ ∃ x, star x * rat q.out * x ∈ Q}.Finite) ∧
  ∀ Q : Set (FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q → {q : ConjClasses (UnitarySubgroupOfUnits 𝔅) | IsRegularSemisimpleUnit (E := E) N q.out.1 ∧ A.EllI q.out.1 ∧
    ∃ x, x⁻¹ * rationalUnitaryInclusion q.out * x ∈ Q}.Finite
def EllipticOrbitsProper : Prop := Soft → AllF fun _ _ _ _ _ 𝔅 _ _ _ _ _ A Z =>
  (Nonempty (MatFr A Z) ∨ ((∀ x : 𝔅, x ≠ 0 → IsUnit x) ∧ ∀ i p, A.sg i p = 1)) → EllipticOrbitsProperAt A ∧ FinAt A
def GeoAt : Prop := EllipticOrbitsProperAt A → FinAt A → ∀ [LG A.ArchimedeanGLProduct] [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnits₃ E 𝔅)] [LG (FiniteAdelicUnitaryGroup₃ E 𝔅)] (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A']
  [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ],
  (∀ g (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) s₀ t, TwistedSetting A g S w s₀ t → ∀ φ : FiniteAdelicUnits₃ E 𝔅 → ℂ, IsLocallyConstantCompactSupport₂ φ →
    (∀ (b : 𝔅ˣ) x, φ (star x * rat b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b)) →
    (∀ b : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b) → A.EllI (twistedNorm₂ b) → ¬ A.Good (twistedNorm₂ b) →
      discreteQuotientIntegral ((twC b).map rat) g.μf (fun x => φ (star x * rat b * x)) = 0) →
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanGLProduct) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) φ) (g.θ x) x ∂g.μ = 2 * A.TwistedGeometricSum g.μf (A.chi t) φ) ∧
  ∀ g (S : Sym A.ArchimedeanUnitaryProduct A' ι κ) (w : S.CoefficientSystem δ) t, UnitarySetting A g S w t → ∀ f : FiniteAdelicUnits₃ E 𝔅 → ℂ, IsLocallyConstantCompactSupport₂ (fun x : FiniteAdelicUnitaryGroup₃ E 𝔅 => f x.1) →
    (∀ (b : UnitarySubgroupOfUnits 𝔅) (x : FiniteAdelicUnitaryGroup₃ E 𝔅), f (x⁻¹ * rationalUnitaryInclusion b * x).1 ≠ 0 → IsRegularSemisimpleUnit (E := E) N b.1) →
    (∀ b : UnitarySubgroupOfUnits 𝔅, IsRegularSemisimpleUnit (E := E) N b.1 → A.EllI b.1 → ¬ A.Good b.1 →
      discreteQuotientIntegral ((Subgroup.centralizer {b}).map rationalUnitaryInclusion) g.μf (fun x => f (x⁻¹ * rationalUnitaryInclusion b * x).1) = 0) →
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanUnitaryProduct) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (1⁻¹ * x)) fun x => f x.1) (g.θ x) x ∂g.μ = A.UnitaryGeometricSum g.μf (A.chi t) f
def Geo : Prop := EulerPoincareLefschetz → Soft → ForAllArchimedeanData fun _ _ _ _ _ _ _ _ _ _ _ A => GeoAt A
end UnitaryBaseChange
end
end
section
open scoped Topology Pointwise
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [StarMul H]

theorem nrm_conj (δ x : H) : (star (star x * δ * x))⁻¹ * (star x * δ * x) = x⁻¹ * ((star δ)⁻¹ * δ) * x := by
  simp only [star_mul, star_star]; group

theorem twisted_proper_of_conj_proper (hs : Continuous (star : H → H)) {T C TA : Subgroup H} {δ : H}
    (hA : IsTwistedConjProperMod C.subtype id ((star δ)⁻¹ * δ))
    (hB : ∀ Q, IsCompact Q → CptMod TA.subtype {k | k ∈ C ∧ star k * δ * k ∈ Q})
    (hC : ∃ Q, IsCompact Q ∧ ∀ s ∈ TA, ∃ t ∈ T, ∃ q ∈ Q, s = t * q) :
    IsTwistedConjProperMod T.subtype (fun x => (star x)⁻¹) δ := by
  intro Q hQ
  have cn : Continuous fun y : H => (star y)⁻¹ * y := (hs.inv).mul continuous_id
  obtain ⟨Q1, hQ1, h1⟩ := hA _ (hQ.image cn)
  have c2 : Continuous fun p : H × H => (star p.1)⁻¹ * p.2 * p.1⁻¹ :=
    ((hs.comp continuous_fst).inv.mul continuous_snd).mul continuous_fst.inv
  obtain ⟨Q2, hQ2, h2⟩ := hB _ ((hQ1.prod hQ).image c2)
  obtain ⟨Q3, hQ3, h3⟩ := hC
  refine ⟨Q3 * Q2 * Q1, (hQ3.mul hQ2).mul hQ1, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, inv_inv] at hx
  obtain ⟨k, q, hq, rfl⟩ := h1 x ⟨_, hx, nrm_conj δ x⟩
  have hk : star (k : H) * δ * k ∈ (fun p : H × H => (star p.1)⁻¹ * p.2 * p.1⁻¹) '' (Q1 ×ˢ Q) :=
    ⟨(q, star (C.subtype k * q) * δ * (C.subtype k * q)), ⟨hq, hx⟩, by simp only [star_mul, Subgroup.subtype_apply]; group⟩
  obtain ⟨s, q2, hq2, e2⟩ := h2 k ⟨k.2, by simpa using hk⟩
  obtain ⟨t, ht, q3, hq3, e3⟩ := h3 s s.2
  refine ⟨⟨t, ht⟩, q3 * q2 * q, Set.mul_mem_mul (Set.mul_mem_mul hq3 hq2) hq, ?_⟩
  simp only [Subgroup.subtype_apply] at e2 ⊢
  rw [e2, e3]; group

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {X G : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [StarMul X] [Group G] [StarMul G]
  {r : G →* X} {τ : X}

theorem star_zpow_of (hsτ : star τ = τ) (hτ : ∀ y, τ * y = y * τ) (k : ℤ) : star (τ ^ k) = τ ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, star_mul, ih, hsτ, hτ]
  | pred k ih =>
    rw [zpow_sub_one, star_mul, ih, star_inv, hsτ]
    have := (Commute.zpow_left (a := τ) (b := τ⁻¹) (by rw [Commute, SemiconjBy, hτ]) (-k))
    exact this.eq.symm

theorem comm_zpow (hτ : ∀ y, τ * y = y * τ) (k : ℤ) (y : X) : τ ^ k * y = y * τ ^ k :=
  (Commute.zpow_left (a := τ) (b := y) (hτ y) k).eq

def Fin0 (r : G →* X) (τ : X) (Q : Set X) : Set G := {b | ∃ k : ℤ, r b * τ ^ k ∈ Q}

theorem exists_compact_twisted_conj_mem_Fin0 (hs : Continuous (star : X → X)) (hr : ∀ b, r (star b) = star (r b)) (hsτ : star τ = τ)
    (hτ : ∀ y, τ * y = y * τ) {Q0 Q1 : Set X} (hQ0 : IsCompact Q0) (hQ1 : IsCompact Q1) :
    ∃ Q2, IsCompact Q2 ∧ ∀ δ b (k : ℤ) q, q ∈ Q0 →
      star (r b * τ ^ k * q) * r δ * (r b * τ ^ k * q) ∈ Q1 → star b * δ * b ∈ Fin0 r τ Q2 := by
  have c : Continuous fun p : X × X => (star p.1)⁻¹ * p.2 * p.1⁻¹ :=
    ((hs.comp continuous_fst).inv.mul continuous_snd).mul continuous_fst.inv
  refine ⟨_, (hQ0.prod hQ1).image c, fun δ b k q hq h => ⟨k + k, ⟨(q, _), ⟨hq, h⟩, ?_⟩⟩⟩
  simp only [star_mul, map_mul, hr, star_zpow_of hsτ hτ, zpow_add]
  have := comm_zpow hτ k
  rw [show (star q)⁻¹ * (star q * (τ ^ k * star (r b)) * r δ * (r b * τ ^ k * q)) * q⁻¹ =
    τ ^ k * (star (r b) * r δ * r b) * τ ^ k by group, this]
  group

theorem exists_compact_conj_mem_Fin0 (hτ : ∀ y, τ * y = y * τ) {Q0 Q1 : Set X} (hQ0 : IsCompact Q0) (hQ1 : IsCompact Q1) :
    ∃ Q2, IsCompact Q2 ∧ ∀ β b (k : ℤ) q, q ∈ Q0 →
      (r b * τ ^ k * q)⁻¹ * r β * (r b * τ ^ k * q) ∈ Q1 → b⁻¹ * β * b ∈ Fin0 r τ Q2 := by
  have c : Continuous fun p : X × X => p.1 * p.2 * p.1⁻¹ :=
    (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  refine ⟨_, (hQ0.prod hQ1).image c, fun β b k q hq h => ⟨0, ⟨(q, _), ⟨hq, h⟩, ?_⟩⟩⟩
  simp only [map_mul, map_inv, zpow_zero, mul_one]
  have := comm_zpow hτ k
  rw [show q * ((r b * τ ^ k * q)⁻¹ * r β * (r b * τ ^ k * q)) * q⁻¹ =
    (τ ^ k)⁻¹ * (((r b)⁻¹ * r β * r b) * τ ^ k) by group, ← this, ← mul_assoc, inv_mul_cancel, one_mul]

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped Topology Pointwise
open SimpleTraceFormula Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {X G H : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [StarMul X] [Group G] [StarMul G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [StarMul H]
  {r : G →* X} {τ : X} {ι : H →* X} {p : X →* H} {ρ : G →* H}

structure IsDiscreteCocompactExtension (r : G →* X) (τ : X) (ι : H →* X) (p : X →* H) (ρ : G →* H) : Prop where
  hs : Continuous (star : X → X)
  hr : ∀ b, r (star b) = star (r b)
  sτ : star τ = τ
  cτ : ∀ y, τ * y = y * τ
  cov : ∃ Q0, IsCompact Q0 ∧ ∀ y, ∃ b, ∃ k : ℤ, ∃ q ∈ Q0, y = r b * τ ^ k * q
  fin : ∀ Q, IsCompact Q → (Fin0 r τ Q).Finite
  ιc : Continuous ι
  pc : Continuous p
  pι : ∀ x, p (ι x) = x
  pτ : p τ = 1
  pr : ∀ b, p (r b) = ρ b

theorem IsDiscreteCocompactExtension.p_dec (d : IsDiscreteCocompactExtension r τ ι p ρ) (b : G) (k : ℤ) (q : X) : p (r b * τ ^ k * q) = ρ b * p q := by
  rw [map_mul, map_mul, map_zpow, d.pτ, one_zpow, mul_one, d.pr]

theorem IsDiscreteCocompactExtension.twF (d : IsDiscreteCocompactExtension r τ ι p ρ) {Q1 : Set X} (hQ1 : IsCompact Q1) : ∃ Q0, IsCompact Q0 ∧ ∃ F : Set G, F.Finite ∧
    ∀ δ y, star y * r δ * y ∈ Q1 → ∃ b, ∃ k : ℤ, ∃ q ∈ Q0, y = r b * τ ^ k * q ∧ star b * δ * b ∈ F := by
  obtain ⟨Q0, hQ0, hcov⟩ := d.cov
  obtain ⟨Q2, hQ2, h2⟩ := exists_compact_twisted_conj_mem_Fin0 d.hs d.hr d.sτ d.cτ hQ0 hQ1
  refine ⟨Q0, hQ0, _, d.fin _ hQ2, fun δ y hy => ?_⟩
  obtain ⟨b, k, q, hq, rfl⟩ := hcov y
  exact ⟨b, k, q, hq, rfl, h2 δ b k q hq hy⟩

theorem IsDiscreteCocompactExtension.twisted_proper_mod_twistedCentralizer (d : IsDiscreteCocompactExtension r τ ι p ρ) (δ : G) {c : X} (hc : ∀ x, star (ι x) * r δ * ι x = c * ι (star x * ρ δ * x))
    {T : Subgroup H} (hT : ∀ t, star t * δ * t = δ → ρ t ∈ T) : IsTwistedConjProperMod T.subtype (fun x => (star x)⁻¹) (ρ δ) := by
  intro Q hQ
  obtain ⟨Q0, hQ0, F, hF, h⟩ := d.twF (isCompact_singleton.mul (hQ.image d.ιc) : IsCompact ({c} * ι '' Q))
  let g : G → G := fun f => if e : ∃ c, star c * δ * c = f then e.choose else 1
  refine ⟨ρ '' (g '' F) * p '' Q0, ((hF.image g).image ρ).isCompact.mul (hQ0.image d.pc), fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, inv_inv] at hx
  obtain ⟨b, k, q, hq, e, hb⟩ := h δ (ι x) (by rw [hc]; exact Set.mul_mem_mul rfl ⟨_, hx, rfl⟩)
  have ex : ∃ c, star c * δ * c = star b * δ * b := ⟨b, rfl⟩
  have hg : star (g (star b * δ * b)) * δ * g (star b * δ * b) = star b * δ * b := by
    simp only [g, dif_pos ex]; exact ex.choose_spec
  set c0 := g (star b * δ * b)
  refine ⟨⟨ρ (b * c0⁻¹), hT _ ?_⟩, ρ c0 * p q, Set.mul_mem_mul ⟨c0, ⟨_, hb, rfl⟩, rfl⟩ ⟨q, hq, rfl⟩, ?_⟩
  · rw [star_mul, star_inv, show (star c0)⁻¹ * star b * δ * (b * c0⁻¹) = (star c0)⁻¹ * (star b * δ * b) * c0⁻¹ by group,
      ← hg]; group
  · simp only [Subgroup.subtype_apply]
    rw [← d.pι x, e, d.p_dec, map_mul, map_inv]; group

theorem IsDiscreteCocompactExtension.tw_fin (d : IsDiscreteCocompactExtension r τ ι p ρ) {K : Set X} (hK : IsCompact K) (D : Set G)
    (hn : ∀ δ ∈ D, ∀ x, ∃ y, p y = x ∧ star y * r δ * y ∈ K * {ι (star x * ρ δ * x)}) {Q : Set H} (hQ : IsCompact Q) :
    ∃ F : Set G, F.Finite ∧ ∀ δ ∈ D, (∃ x, star x * ρ δ * x ∈ Q) → ∃ b, star b * δ * b ∈ F := by
  obtain ⟨Q0, -, F, hF, h⟩ := d.twF (hK.mul (hQ.image d.ιc))
  refine ⟨F, hF, fun δ hδ ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, -, hy⟩ := hn δ hδ x
  obtain ⟨b, -, -, -, -, hb⟩ := h δ y (Set.mul_subset_mul_left (by rintro _ rfl; exact ⟨_, hx, rfl⟩) hy)
  exact ⟨b, hb⟩

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped Topology Pointwise
open SimpleTraceFormula Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {X G H : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [StarMul X] [Group G] [StarMul G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [StarMul H]
  {r : G →* X} {τ : X} {ι : H →* X} {p : X →* H} {ρ : G →* H}

theorem IsDiscreteCocompactExtension.unitary_decomposition_of_conj_mem (d : IsDiscreteCocompactExtension r τ ι p ρ) (hιs : ∀ x, star (ι x) = ι (star x)) {Q1 : Set X} (hQ1 : IsCompact Q1) :
    ∃ Q0, IsCompact Q0 ∧ ∃ F1 F2 : Set G, F1.Finite ∧ F2.Finite ∧ ∀ β (x : H), star x * x = 1 →
      (ι x)⁻¹ * r β * ι x ∈ Q1 → ∃ b, ∃ k : ℤ, ∃ q ∈ Q0, ι x = r b * τ ^ k * q ∧ star b * b ∈ F1 ∧ b⁻¹ * β * b ∈ F2 := by
  obtain ⟨Q0, hQ0, hcov⟩ := d.cov
  obtain ⟨Qa, hQa, ha⟩ := exists_compact_twisted_conj_mem_Fin0 d.hs d.hr d.sτ d.cτ hQ0 (isCompact_singleton (x := (1 : X)))
  obtain ⟨Qb, hQb, hb⟩ := exists_compact_conj_mem_Fin0 (r := r) d.cτ hQ0 hQ1
  refine ⟨Q0, hQ0, _, _, d.fin _ hQa, d.fin _ hQb, fun β x hx h => ?_⟩
  obtain ⟨b, k, q, hq, e⟩ := hcov (ι x)
  refine ⟨b, k, q, hq, e, ?_, hb β b k q hq (e ▸ h)⟩
  have := ha 1 b k q hq (by rw [← e, map_one, mul_one, hιs, ← map_mul, hx, map_one]; rfl)
  simpa using this

theorem unitary_conj_of_star_mul_self_eq {b b0 β β0 : G} (h1 : star b * b = star b0 * b0) (h2 : b⁻¹ * β * b = b0⁻¹ * β0 * b0) :
    star (b0 * b⁻¹) * (b0 * b⁻¹) = 1 ∧ (b0 * b⁻¹) * β * (b0 * b⁻¹)⁻¹ = β0 := by
  constructor
  · rw [star_mul, star_inv, show (star b)⁻¹ * star b0 * (b0 * b⁻¹) = (star b)⁻¹ * (star b0 * b0) * b⁻¹ by group, ← h1]
    group
  · calc _ = b0 * (b⁻¹ * β * b) * b0⁻¹ := by group
      _ = β0 := by rw [h2]; group

theorem IsDiscreteCocompactExtension.unitary_proper_mod_centralizer (d : IsDiscreteCocompactExtension r τ ι p ρ) (hιs : ∀ x, star (ι x) = ι (star x)) {U : Subgroup H}
    (hU : IsClosed (U : Set H)) (hUm : ∀ x, x ∈ U ↔ star x * x = 1) {K : Set X} (hK : IsCompact K) (β : G) (γ : U)
    (hγ : (γ : H) = ρ β) (hn : ∀ x, (ι x)⁻¹ * r β * ι x ∈ K * {ι (x⁻¹ * ρ β * x)}) {T : Subgroup U}
    (hT : ∀ u, star u * u = 1 → u * β * u⁻¹ = β → ∃ t ∈ T, (t : H) = ρ u) : IsTwistedConjProperMod T.subtype id γ := by
  intro Q hQ
  obtain ⟨Q0, hQ0, F1, F2, h1, h2, h⟩ := d.unitary_decomposition_of_conj_mem hιs (hK.mul ((hQ.image continuous_subtype_val).image d.ιc))
  let g : G × G → G := fun s => if e : ∃ b0, star b0 * b0 = s.1 ∧ b0⁻¹ * β * b0 = s.2 then e.choose else 1
  refine ⟨{z | (z : H) ∈ ρ '' (g '' (F1 ×ˢ F2)) * p '' Q0}, hU.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((((h1.prod h2).image g).image ρ).isCompact.mul (hQ0.image d.pc)), fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, id] at hx
  obtain ⟨b, k, q, hq, e, hb1, hb2⟩ := h β x ((hUm x).1 x.2) (Set.mul_subset_mul_left (by
    rintro _ rfl; exact ⟨_, ⟨_, hx, rfl⟩, by simp [hγ]⟩) (hn x))
  have ex : ∃ b0, star b0 * b0 = (star b * b, b⁻¹ * β * b).1 ∧ b0⁻¹ * β * b0 = (star b * b, b⁻¹ * β * b).2 :=
    ⟨b, rfl, rfl⟩
  have hg := ex.choose_spec
  have eg : g (star b * b, b⁻¹ * β * b) = ex.choose := by simp only [g, dif_pos ex]
  set b0 := ex.choose
  obtain ⟨u1, u2⟩ := unitary_conj_of_star_mul_self_eq hg.1.symm hg.2.symm
  obtain ⟨t, ht, et⟩ := hT _ u1 u2
  refine ⟨(⟨t, ht⟩ : T)⁻¹, t * x, ?_, by simp⟩
  refine Set.mem_ofPred.2 ⟨ρ b0, ⟨b0, ⟨_, ⟨hb1, hb2⟩, eg⟩, rfl⟩, p q, ⟨q, hq, rfl⟩, ?_⟩
  simp only [Subgroup.coe_mul, et]
  rw [← d.pι x, e, d.p_dec, map_mul, map_inv]; group

theorem IsDiscreteCocompactExtension.finite_unitary_conj_classes_meeting_compact (d : IsDiscreteCocompactExtension r τ ι p ρ) (hιs : ∀ x, star (ι x) = ι (star x)) {K : Set X} (hK : IsCompact K)
    (hn : ∀ β : G, star β * β = 1 → ∀ x, (ι x)⁻¹ * r β * ι x ∈ K * {ι (x⁻¹ * ρ β * x)}) {Q : Set H} (hQ : IsCompact Q) :
    ∃ F : Set G, F.Finite ∧ ∀ β, star β * β = 1 → (∃ x, star x * x = 1 ∧ x⁻¹ * ρ β * x ∈ Q) →
      ∃ u, star u * u = 1 ∧ u * β * u⁻¹ ∈ F := by
  obtain ⟨Q0, -, F1, F2, h1, h2, h⟩ := d.unitary_decomposition_of_conj_mem hιs (hK.mul (hQ.image d.ιc))
  let g : G × G → G := fun s => if e : ∃ b0 β0, star b0 * b0 = s.1 ∧ b0⁻¹ * β0 * b0 = s.2 then e.choose_spec.choose
    else 1
  refine ⟨g '' (F1 ×ˢ F2), (h1.prod h2).image g, fun β hβ ⟨x, hx, hxQ⟩ => ?_⟩
  obtain ⟨b, -, -, -, -, hb1, hb2⟩ := h β x hx (Set.mul_subset_mul_left (by
    rintro _ rfl; exact ⟨_, hxQ, rfl⟩) (hn β hβ x))
  have ex : ∃ b0 β0, star b0 * b0 = (star b * b, b⁻¹ * β * b).1 ∧ b0⁻¹ * β0 * b0 = (star b * b, b⁻¹ * β * b).2 :=
    ⟨b, β, rfl, rfl⟩
  have hg := ex.choose_spec.choose_spec
  have eg : g (star b * b, b⁻¹ * β * b) = ex.choose_spec.choose := by simp only [g, dif_pos ex]
  obtain ⟨u1, u2⟩ := unitary_conj_of_star_mul_self_eq hg.1.symm hg.2.symm
  exact ⟨_, u1, u2 ▸ ⟨_, ⟨hb1, hb2⟩, eg⟩⟩

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped Topology Matrix
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {N : ℕ}

theorem ent_le {M : Matrix (Fin N) (Fin N) ℂ} (h : Mᴴ * M = 1) (i j : Fin N) : ‖M i j‖ ≤ 1 := by
  have e := congrFun (congrFun h j) j
  simp only [mul_apply, conjTranspose_apply, one_apply_eq] at e
  have e2 : ∑ k, (‖M k j‖ ^ 2 : ℝ) = 1 := by
    have : ∀ k, star (M k j) * M k j = ((‖M k j‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    simp only [this] at e
    exact_mod_cast e
  have : ‖M i j‖ ^ 2 ≤ 1 := e2 ▸ Finset.single_le_sum (f := fun k => ‖M k j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  nlinarith [norm_nonneg (M i j)]

theorem gl_star_cont : Continuous (star : GL (Fin N) ℂ → GL (Fin N) ℂ) :=
  Units.continuous_iff.2 ⟨continuous_star.comp Units.continuous_val, continuous_star.comp Units.continuous_coe_inv⟩

theorem isCompact_unitaryGroup_GL : IsCompact {g : GL (Fin N) ℂ | star g * g = 1} := by
  let C : Set (Matrix (Fin N) (Fin N) ℂ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hK : IsCompact {c : GL (Fin N) ℂ | c.val ∈ C ∧ (c⁻¹).val ∈ C} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (hC.prod hC)
  refine hK.of_isClosed_subset (isClosed_eq (gl_star_cont.mul continuous_id) continuous_const) fun g hg => ?_
  have h1 : (g.val)ᴴ * g.val = 1 := by
    have := congrArg Units.val hg; simpa [star_eq_conjTranspose] using this
  have hinv : g⁻¹ = star g := (eq_inv_of_mul_eq_one_left hg).symm
  have h2 : ((g⁻¹).val)ᴴ * (g⁻¹).val = 1 := by
    rw [hinv]; show (star g.val)ᴴ * star g.val = 1
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    have := congrArg Units.val (mul_inv_cancel g); rw [hinv] at this; simpa [star_eq_conjTranspose] using this
  exact ⟨fun i _ j _ => by simpa using ent_le h1 i j, fun i _ j _ => by simpa using ent_le h2 i j⟩

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped Topology Pointwise
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [StarMul H]

theorem unitary_proper_of_conj_proper (hs : Continuous (star : H → H)) {U : Subgroup H} (hU : IsClosed (U : Set H))
    (hUm : ∀ x, x ∈ U ↔ star x * x = 1) {T : Subgroup U} {C TA : Subgroup H} (γ : U)
    (hA : IsTwistedConjProperMod C.subtype id (γ : H))
    (hB : ∀ Q, IsCompact Q → CptMod TA.subtype {k | k ∈ C ∧ star k * k ∈ Q})
    (hC : ∃ Q, IsCompact Q ∧ ∀ s ∈ TA, ∃ t ∈ T, ∃ q ∈ Q, s = (t : H) * q) :
    IsTwistedConjProperMod T.subtype id γ := by
  intro Q hQ
  have hQ' : IsCompact (((↑) : U → H) '' Q) := hQ.image continuous_subtype_val
  obtain ⟨Q1, hQ1, h1⟩ := hA _ hQ'
  have c2 : Continuous fun p : H => (star p)⁻¹ * p⁻¹ := hs.inv.mul continuous_inv
  obtain ⟨Q2, hQ2, h2⟩ := hB _ (hQ1.image c2)
  obtain ⟨Q3, hQ3, h3⟩ := hC
  refine ⟨{y | (y : H) ∈ Q3 * Q2 * Q1}, hU.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hQ3.mul hQ2).mul hQ1), fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, id] at hx
  obtain ⟨k, q, hq, e1⟩ := h1 x ⟨_, hx, by simp⟩
  have hx1 : star (x : H) * x = 1 := (hUm x).1 x.2
  have hk : star (k : H) * k = (star q)⁻¹ * q⁻¹ := by
    have : (k : H) = x * q⁻¹ := by rw [e1]; simp
    rw [this, star_mul, star_inv, mul_assoc, ← mul_assoc (star (x : H)), hx1, one_mul]
  obtain ⟨s, q2, hq2, e2⟩ := h2 k ⟨k.2, ⟨q, hq, hk.symm⟩⟩
  obtain ⟨t, ht, q3, hq3, e3⟩ := h3 s s.2
  refine ⟨⟨t, ht⟩, t⁻¹ * x, ?_, by simp⟩
  show ((t⁻¹ * x : U) : H) ∈ Q3 * Q2 * Q1
  have : ((t⁻¹ * x : U) : H) = q3 * q2 * q := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e1]; simp only [Subgroup.subtype_apply] at e2 ⊢; rw [e2, e3]; group
  rw [this]; exact Set.mul_mem_mul (Set.mul_mem_mul hq3 hq2) hq

end UnitaryBaseChange.ConjugationProperness
end
end
section
open scoped NumberField TensorProduct Topology Pointwise
open NumberField Polynomial SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)

theorem rat_star (b : 𝔅ˣ) : rat (E := E) (star b) = star (rat (E := E) b) := Units.ext (by simp [rat])

def ConjugationProperModCentralizer : Prop := ∀ γ : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N γ →
  IsTwistedConjProperMod (Subgroup.centralizer {rat (E := E) γ}).subtype id (rat γ)
def TorusOrbitProper : Prop := ∀ δ γ : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N γ → A.EllI γ → δ⁻¹ * star γ * δ = γ⁻¹ →
  (∀ Q : Set (FiniteAdelicUnits₃ E 𝔅), IsCompact Q → CptMod (twC (rat δ) ⊓ Subgroup.centralizer {rat (E := E) γ}).subtype
      {k | k ∈ Subgroup.centralizer {rat (E := E) γ} ∧ star k * rat δ * k ∈ Q}) ∧
  ∃ Q : Set (FiniteAdelicUnits₃ E 𝔅), IsCompact Q ∧ ∀ s ∈ twC (rat δ) ⊓ Subgroup.centralizer {rat (E := E) γ},
    ∃ t ∈ twC δ ⊓ Subgroup.centralizer {γ}, ∃ q ∈ Q, s = rat t * q

theorem ellipticOrbitsProperAt_of (hs : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅)) [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅)]
    (hA : ConjugationProperModCentralizer (E := E) (𝔅 := 𝔅) (N := N)) (hT : TorusOrbitProper A) : EllipticOrbitsProperAt A := by
  have hsH : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) :=
    Units.continuous_iff.2 ⟨hs.comp Units.continuous_val, hs.comp Units.continuous_coe_inv⟩
  refine ⟨fun b hr he => ?_, fun b hr he => ?_⟩
  · obtain ⟨hB, Q, hQ, hC⟩ := hT b (twistedNorm₂ b) hr he (by simp only [twistedNorm₂, star_mul, star_inv, star_star]; group)
    have e : (star (rat (E := E) b))⁻¹ * rat b = rat (twistedNorm₂ b) := by rw [twistedNorm₂, map_mul, map_inv, rat_star]
    refine twisted_proper_of_conj_proper hsH (C := Subgroup.centralizer {rat (E := E) (twistedNorm₂ b)}) (e ▸ hA _ hr) hB ⟨Q, hQ, fun s hs' => ?_⟩
    obtain ⟨t, ht, q, hq, rfl⟩ := hC s hs'
    exact ⟨rat t, ⟨t, ht.1, rfl⟩, q, hq, rfl⟩
  · have hb : star b.1 * b.1 = 1 := b.2
    obtain ⟨hB, Q, hQ, hC⟩ := hT 1 b.1 hr he (by rw [inv_one, mul_one, one_mul]; exact eq_inv_of_mul_eq_one_left hb)
    refine unitary_proper_of_conj_proper hsH (U := UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅)) (isClosed_eq (hsH.mul continuous_id) continuous_const) (fun _ => Iff.rfl)
      (C := Subgroup.centralizer {rat (E := E) b.1}) (TA := twC (rat 1) ⊓ Subgroup.centralizer {rat (E := E) b.1}) _ (hA _ hr) (fun Q hQ => ?_) ⟨Q, hQ, fun s hs' => ?_⟩
    · simpa only [map_one, mul_one] using hB Q hQ
    · obtain ⟨t, ht, q, hq, rfl⟩ := hC s hs'
      have ht1 : star t * t = 1 := by have h := ht.1; change star t * 1 * t = 1 at h; simpa using h
      refine ⟨rationalUnitaryInclusion ⟨t, ht1⟩, ⟨⟨t, ht1⟩, ?_, rfl⟩, q, hq, rfl⟩
      show ⟨t, ht1⟩ ∈ Subgroup.centralizer {b}
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 ht.2)

end UnitaryBaseChange.ConjugationProperness
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem e_j1 (x : G) : g.e (g.j1 x) = (x, 1) := g.e.apply_symm_apply _
theorem e_j2 (x : Gf) : g.e (g.j2 x) = (1, x) := g.e.apply_symm_apply _
theorem comm12 (a : G) (b : Gf) : g.j1 a * g.j2 b = g.j2 b * g.j1 a :=
  g.e.injective (by simp [map_mul, e_j1, e_j2])
theorem rcomm (a : G) (b : Gf) (v : g.π.E) : g.π.ρ (g.j1 a) (g.π.ρ (g.j2 b) v) = g.π.ρ (g.j2 b) (g.π.ρ (g.j1 a) v) := by
  rw [← g.π.mul, ← g.π.mul, comm12]
theorem cont_j1 : Continuous g.j1 := g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem cont_j2 : Continuous g.j2 := g.e.symm.continuous.comp (continuous_const.prodMk continuous_id)

section gen
variable {π : UnitaryContinuousRep G} (S)
def casimirApply (π : UnitaryContinuousRep G) (v : π.E) : π.E :=
  ∑ i, S.DL π (S.Y i) (S.DL π (S.Y i) v) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v)
variable {S}
theorem casE_eq_casimir {v} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) : casimirApply S π v = (SmoothVectorEstimates.CasimirOnSmoothVectors S π ⟨v, h⟩).1 := by
  rw [SmoothVectorEstimates.Cas_coe]; rfl
theorem map_mem_smooth_of_equivariant (T : π.E →L[ℂ] π.E) (hT : ∀ x v, T (π.ρ x v) = π.ρ x (T v)) {v} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) :
    T v ∈ SmoothVectorEstimates.SmoothVectors₄ S π := by
  have hv' : SmoothVectorEstimates.IsLocallySmooth S.toLG (fun y => π.ρ y v) := hv
  show SmoothVectorEstimates.IsLocallySmooth S.toLG (fun y => π.ρ y (T v))
  intro x
  obtain ⟨F, hF, e⟩ := hv' x
  refine ⟨fun a => T (F a), (T.restrictScalars ℝ).contDiff.comp hF, e.mono fun y hy => ?_⟩
  simp only at hy ⊢; rw [← hT, hy]
theorem DL_map_of_equivariant (T : π.E →L[ℂ] π.E) (hT : ∀ x v, T (π.ρ x v) = π.ρ x (T v)) {v} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) (Z) :
    S.DL π Z (T v) = T (S.DL π Z v) := by
  have := SmoothVectorEstimates.cL T (SmoothVectorEstimates.hD0 hv Z)
  simp only [hT] at this
  exact this.deriv
theorem casimirApply_map_of_equivariant (T : π.E →L[ℂ] π.E) (hT : ∀ x v, T (π.ρ x v) = π.ρ x (T v)) {v} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) :
    casimirApply S π (T v) = T (casimirApply S π v) := by
  simp only [casimirApply, DL_map_of_equivariant T hT hv, DL_map_of_equivariant T hT (SmoothVectorEstimates.DL_mem_smooth hv _), map_sub, map_sum]
theorem casE_map_zero : casimirApply S π 0 = 0 := by
  rw [casE_eq_casimir (zero_mem _)]; exact congrArg Subtype.val (map_zero (SmoothVectorEstimates.CasimirOnSmoothVectors S π))
theorem casE_map_add {u v} (hu : u ∈ SmoothVectorEstimates.SmoothVectors₄ S π) (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) :
    casimirApply S π (u + v) = casimirApply S π u + casimirApply S π v := by
  rw [casE_eq_casimir (add_mem hu hv), casE_eq_casimir hu, casE_eq_casimir hv, ← Submodule.coe_add, ← map_add]; rfl
theorem casE_map_smul (c : ℂ) {v} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S π) : casimirApply S π (c • v) = c • casimirApply S π v := by
  rw [casE_eq_casimir (Submodule.smul_mem _ c hv), casE_eq_casimir hv, ← Submodule.coe_smul, ← map_smul]; rfl
theorem matrixTensorOperator_compLeft_comm {J E : Type} [Fintype J] [AddCommGroup E] [Module ℂ E] (B : Matrix J J ℂ) {M T : E →ₗ[ℂ] E}
    (h : ∀ v, M (T v) = T (M v)) (c : J → E) : matrixTensorOperator B M (T.compLeft J c) = T.compLeft J (matrixTensorOperator B M c) := by
  ext p; show ∑ q, B p q • M (T (c q)) = T (∑ q, B p q • M (c q)); simp [map_sum, map_smul, h]
end gen
def HarmonicCochains : Submodule ℂ (Finset ι × δ → g.π.E) where
  carrier := {c | c ∈ w.RelativeLieCochains g.π1 ∧ ∀ p, c p ∈ OpenFixedVectors g.π g.j2 ∧ c p ∈ SmoothVectorEstimates.SmoothVectors₄ S g.π1 ∧
    casimirApply S g.π1 (c p) = (w.cas : ℂ) • c p}
  zero_mem' := ⟨zero_mem _, fun p => ⟨zero_mem _, zero_mem _, by simpa using casE_map_zero⟩⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun p => ⟨add_mem (ha.2 p).1 (hb.2 p).1,
    add_mem (ha.2 p).2.1 (hb.2 p).2.1, by
      simp only [Pi.add_apply, casE_map_add (ha.2 p).2.1 (hb.2 p).2.1, (ha.2 p).2.2, (hb.2 p).2.2, smul_add]⟩⟩
  smul_mem' z c hc := ⟨Submodule.smul_mem _ z hc.1, fun p => ⟨Submodule.smul_mem _ z (hc.2 p).1,
    Submodule.smul_mem _ z (hc.2 p).2.1, by
      simp only [Pi.smul_apply, casE_map_smul z (hc.2 p).2.1, (hc.2 p).2.2, smul_comm z]⟩⟩
theorem mem_Co_iff {c : Finset ι × δ → g.π.E} : c ∈ w.RelativeLieCochains g.π1 ↔ ∀ k ∈ S.K,
    matrixTensorOperator ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) (g.π1.ρ k).toLinearEquiv.toLinearMap c = c := by
  simp only [Sym.CoefficientSystem.RelativeLieCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
theorem compLeft_mem_harmonicCochains (T : g.π.E →L[ℂ] g.π.E) (hT : ∀ x v, T (g.π1.ρ x v) = g.π1.ρ x (T v))
    (hs : ∀ v ∈ OpenFixedVectors g.π g.j2, T v ∈ OpenFixedVectors g.π g.j2) {c} (hc : c ∈ HarmonicCochains g w) :
    (T : g.π.E →ₗ[ℂ] g.π.E).compLeft _ c ∈ HarmonicCochains g w := by
  refine ⟨(mem_Co_iff g w).2 fun k hk => ?_, fun p => ⟨hs _ (hc.2 p).1, map_mem_smooth_of_equivariant (π := g.π1) T hT (hc.2 p).2.1, ?_⟩⟩
  · rw [matrixTensorOperator_compLeft_comm _ (fun v => (hT k v).symm), (mem_Co_iff g w).1 hc.1 k hk]
  · show casimirApply S g.π1 (T (c p)) = _
    rw [casimirApply_map_of_equivariant (π := g.π1) T hT (hc.2 p).2.1, (hc.2 p).2.2, map_smul]; rfl

def rj (x : Gf) : Module.End ℂ (Finset ι × δ → g.π.E) :=
  ((g.π.ρ (g.j2 x)).toContinuousLinearEquiv.toContinuousLinearMap : g.π.E →ₗ[ℂ] g.π.E).compLeft _
theorem rj_apply₂ (x : Gf) (c : Finset ι × δ → g.π.E) (p) : rj g x c p = g.π.ρ (g.j2 x) (c p) := rfl
theorem rj_mem_harmonicCochains (x : Gf) {c} (hc : c ∈ HarmonicCochains g w) : rj g x c ∈ HarmonicCochains g w :=
  compLeft_mem_harmonicCochains g w (g.π.ρ (g.j2 x)).toContinuousLinearEquiv.toContinuousLinearMap (fun a v => (rcomm g a x v).symm)
    (fun v hv => (SmoothVectorRep g.π g.j2 x ⟨v, hv⟩).2) hc
def harmonicCochainRepresentation : Representation ℂ Gf (HarmonicCochains g w) where
  toFun x := (rj g x).restrict fun c hc => rj_mem_harmonicCochains g w x hc
  map_one' := LinearMap.ext fun c => Subtype.ext (funext fun p => by
    show g.π.ρ (g.j2 1) (c.1 p) = c.1 p; rw [map_one, g.π.one])
  map_mul' a b := LinearMap.ext fun c => Subtype.ext (funext fun p => by
    show g.π.ρ (g.j2 (a * b)) (c.1 p) = g.π.ρ (g.j2 a) (g.π.ρ (g.j2 b) (c.1 p)); rw [map_mul, g.π.mul])
theorem harmonicCochainRepresentation_apply (x : Gf) (c : HarmonicCochains g w) (p) : (harmonicCochainRepresentation g w x c).1 p = g.π.ρ (g.j2 x) (c.1 p) := rfl
def MM : AutomorphicComparison.Rp Gf := ⟨HarmonicCochains g w, harmonicCochainRepresentation g w⟩
theorem smooth : SymplecticTransfer.Smooth (harmonicCochainRepresentation g w) := fun ξ => by
  have ev : ∀ᶠ h in 𝓝 (1 : Gf), harmonicCochainRepresentation g w h ξ = ξ := by
    have : ∀ᶠ h in 𝓝 (1 : Gf), ∀ p, g.π.ρ (g.j2 h) (ξ.1 p) = ξ.1 p :=
      Filter.eventually_all.2 fun p => (ξ.2.2 p).1
    exact this.mono fun h e => Subtype.ext (funext fun p => e p)
  refine isOpen_iff_mem_nhds.2 fun x0 (hx : harmonicCochainRepresentation g w x0 ξ = ξ) => ?_
  have t : Filter.Tendsto (fun y => x0⁻¹ * y) (𝓝 x0) (𝓝 1) := by
    have := (continuous_mul_left x0⁻¹).tendsto x0; rwa [inv_mul_cancel] at this
  filter_upwards [t.eventually ev] with y hy
  show harmonicCochainRepresentation g w y ξ = ξ
  have : y = x0 * (x0⁻¹ * y) := by group
  rw [this, map_mul, Module.End.mul_apply, hy, hx]
def ipM : HarmonicCochains g w →ₗ⋆[ℂ] HarmonicCochains g w →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun c c' => ∑ p, ⟪c.1 p, c'.1 p⟫_ℂ)
    (fun a b c => by simp [inner_add_left, Finset.sum_add_distrib])
    (fun z a c => by simp [inner_smul_left, Finset.mul_sum, mul_comm])
    (fun a b c => by simp [inner_add_right, Finset.sum_add_distrib])
    (fun z a c => by simp [inner_smul_right, Finset.mul_sum])
theorem unitz : IsUnitarizableSmooth (harmonicCochainRepresentation g w) := by
  refine ⟨ipM g w, fun c hc => ?_, fun c c' => ?_, fun x c c' => ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, c.1 p ≠ 0 := by
      by_contra h; push Not at h; exact hc (Subtype.ext (funext h))
    show 0 < (∑ p, ⟪c.1 p, c.1 p⟫_ℂ).re
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun q _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
    · rw [show (⟪c.1 q, c.1 q⟫_ℂ).re = ‖c.1 q‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]; positivity
    · rw [show (⟪c.1 p, c.1 p⟫_ℂ).re = ‖c.1 p‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
      exact pow_pos (norm_pos_iff.2 hp) 2
  · show ∑ p, ⟪c'.1 p, c.1 p⟫_ℂ = starRingEnd ℂ (∑ p, ⟪c.1 p, c'.1 p⟫_ℂ)
    simp [map_sum, inner_conj_symm]
  · show ∑ p, ⟪(harmonicCochainRepresentation g w x c).1 p, (harmonicCochainRepresentation g w x c').1 p⟫_ℂ = ∑ p, ⟪c.1 p, c'.1 p⟫_ℂ
    simp only [harmonicCochainRepresentation_apply, LinearIsometryEquiv.inner_map_map]
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
open scoped Kronecker InnerProductSpace Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
section proj
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection]
theorem proj_comm (R : E ≃ₗᵢ[ℂ] E) (h : ∀ v ∈ K, R v ∈ K) (h' : ∀ v ∈ K, R.symm v ∈ K) (v : E) :
    K.starProjection (R v) = R (K.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (K.starProjection_apply_mem v)) fun w hw => ?_
  rw [← map_sub]
  conv_lhs => rw [← R.apply_symm_apply w]
  rw [R.inner_map_map]; exact K.starProjection_inner_eq_zero v _ (h' w hw)
end proj
theorem symm_eq {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (h : H) (v : π.E) :
    (π.ρ h).symm v = π.ρ h⁻¹ v :=
  (π.ρ h).symm_apply_eq.2 (by rw [← π.mul, mul_inv_cancel, π.one])
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf)
def LevelFixedVectors₄ (U : Subgroup Gf) : Submodule ℂ g.π.E where
  carrier := {v | ∀ u ∈ U, g.π.ρ (g.j2 u) v = v}
  zero_mem' u _ := map_zero _
  add_mem' ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  smul_mem' c v hv u hu := by rw [map_smul, hv u hu]
theorem isClosed_FU (U : Subgroup Gf) : IsClosed (LevelFixedVectors₄ g U : Set g.π.E) := by
  have : (LevelFixedVectors₄ g U : Set g.π.E) = ⋂ u ∈ U, {v | g.π.ρ (g.j2 u) v = v} := by ext; simp [LevelFixedVectors₄]
  rw [this]; exact isClosed_biInter fun u _ => isClosed_eq (g.π.ρ (g.j2 u)).continuous continuous_id
theorem CI_FU (U : Subgroup Gf) : g.π1.IsClosedInvariant (LevelFixedVectors₄ g U) := ⟨isClosed_FU g U, fun x v hv u hu => by
  show g.π.ρ (g.j2 u) (g.π.ρ (g.j1 x) v) = g.π.ρ (g.j1 x) v
  rw [← rcomm, hv u hu]⟩
instance (U : Subgroup Gf) : (LevelFixedVectors₄ g U).HasOrthogonalProjection :=
  haveI := (isClosed_FU g U).completeSpace_coe; inferInstance
abbrev πU (U : Subgroup Gf) : UnitaryContinuousRep G := g.π1.sub (CI_FU g U)
theorem P1 (U : Subgroup Gf) (x : G) (v : g.π.E) :
    (LevelFixedVectors₄ g U).starProjection (g.π.ρ (g.j1 x) v) = g.π.ρ (g.j1 x) ((LevelFixedVectors₄ g U).starProjection v) :=
  proj_comm _ (g.π.ρ (g.j1 x)) (fun v hv => (CI_FU g U).2 x v hv) (fun v hv => by
    rw [symm_eq, ← map_inv]; exact (CI_FU g U).2 x⁻¹ v hv) v
theorem P2 (U : Subgroup Gf) {u} (hu : u ∈ U) (v : g.π.E) :
    (LevelFixedVectors₄ g U).starProjection (g.π.ρ (g.j2 u) v) = (LevelFixedVectors₄ g U).starProjection v := by
  rw [proj_comm _ _ (fun v hv => by rw [hv u hu]; exact hv) (fun v hv => by
    rw [symm_eq, ← map_inv, hv _ (U.inv_mem hu)]; exact hv)]
  exact (LevelFixedVectors₄ g U).starProjection_apply_mem v u hu

section cpt
theorem opW {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W) {a : G → ℂ} (ha : Integrable a g.μG) (v : W) :
    ((g.π1.sub hW).op g.μG ha v : g.π.E) = g.π1.op g.μG ha v := by
  haveI := hW.1.completeSpace_coe
  have := g.hG
  exact (W.subtypeL.integral_comp_comm ((g.π1.sub hW).op_int ha v)).symm
theorem trans {a : G → ℂ} (ha : Integrable a g.μG) (hc : Continuous a) (hs : HasCompactSupport a) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 (1 : G), ∀ v, ‖g.π1.ρ x (g.π1.op g.μG ha v) - g.π1.op g.μG ha v‖ ≤ ε * ‖v‖ := by
  have := g.hG
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : G)
  have hC : IsCompact (W * tsupport a) := hWc.mul hs
  set C := W * tsupport a
  set δ := ε / (g.μG.real C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, ht, htδ⟩ : ∃ t ∈ 𝓝 (1 : G), ∀ y z : G, z * y⁻¹ ∈ t → dist (a y) (a z) < δ := by
    letI := IsTopologicalGroup.rightUniformSpace G
    have uc := hs.uniformContinuous_of_continuous hc
    have := uc (Metric.dist_mem_uniformity hδ)
    rw [uniformity_eq_comap_nhds_one' G, Filter.mem_map, Filter.mem_comap] at this
    obtain ⟨t, ht, hsub⟩ := this
    exact ⟨t, ht, fun y z h => hsub (show (y, z) ∈ (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' t from h)⟩
  have ev : ∀ᶠ x in 𝓝 (1 : G), x ∈ W ∧ x⁻¹ ∈ t :=
    (show ∀ᶠ x in 𝓝 (1 : G), x ∈ W from hW1).and ((continuous_inv.tendsto' (1 : G) 1 inv_one).eventually ht)
  filter_upwards [ev] with x ⟨hxW, hxt⟩ v
  have i1 := g.π1.op_int ha v
  have i2 := g.π1.op_int (ha.comp_mul_left x⁻¹) v
  have e1 : g.π1.ρ x (g.π1.op g.μG ha v) = ∫ z, a (x⁻¹ * z) • g.π1.ρ z v ∂g.μG := by
    show g.π1.L x (∫ y, a y • g.π1.ρ y v ∂g.μG) = _
    rw [← (g.π1.L x).integral_comp_comm i1, ← integral_mul_left_eq_self (fun z => a (x⁻¹ * z) • g.π1.ρ z v) x]
    congr 1; ext y
    simp only [inv_mul_cancel_left, map_smul, g.π1.mul]; rfl
  rw [e1]
  show ‖∫ z, a (x⁻¹ * z) • g.π1.ρ z v ∂g.μG - ∫ y, a y • g.π1.ρ y v ∂g.μG‖ ≤ _
  rw [← integral_sub i2 i1]
  refine (norm_integral_le_of_norm_le (g := C.indicator fun _ => δ * ‖v‖)
    ((integrableOn_const hC.measure_lt_top.ne).integrable_indicator hC.isClosed.measurableSet) (.of_forall fun y => ?_)).trans ?_
  · rw [← sub_smul, norm_smul, LinearIsometryEquiv.norm_map]
    by_cases hy : y ∈ C
    · rw [Set.indicator_of_mem hy]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := htδ y (x⁻¹ * y) (by rw [mul_inv_cancel_right]; exact hxt)
      rw [dist_comm, dist_eq_norm] at this; exact this.le
    · rw [Set.indicator_of_notMem hy]
      have a1 : a y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy (Set.mem_mul.2 ⟨1, mem_of_mem_nhds hW1, y, h, one_mul y⟩)
      have a2 : a (x⁻¹ * y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy (Set.mem_mul.2 ⟨x, hxW, x⁻¹ * y, h, mul_inv_cancel_left x y⟩)
      simp [a1, a2]
  · rw [integral_indicator_const _ hC.isClosed.measurableSet, smul_eq_mul]
    have h0 := measureReal_nonneg (μ := g.μG) (s := C)
    have : g.μG.real C * δ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc g.μG.real C * (δ * ‖v‖) = (g.μG.real C * δ) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
end cpt

section cpt2
theorem cptU (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf)) {a : G → ℂ} (ha : Integrable a g.μG) (hc : Continuous a)
    (hs : HasCompactSupport a) : IsCompactOperator ((LevelFixedVectors₄ g U).starProjection ∘L g.π1.op g.μG ha) := by
  have := g.hG
  have hcl := isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (M₁ := g.π.E) (M₂ := g.π.E) (σ₁₂ := RingHom.id ℂ)
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨V, hV, hVε⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ V, ∀ v,
      ‖g.π1.ρ x (g.π1.op g.μG ha v) - g.π1.op g.μG ha v‖ ≤ ε / 2 * ‖v‖ :=
    ⟨_, trans g ha hc hs (half_pos hε), fun x hx => hx⟩
  have hN : g.e ⁻¹' (V ×ˢ (U : Set Gf)) ∈ 𝓝 (1 : g.H) :=
    ((map_continuous g.e).tendsto' 1 1 (map_one g.e)) (prod_mem_nhds hV (hUo.mem_nhds U.one_mem))
  obtain ⟨α, αc, αs, αsu, αnn, αint, αcpt⟩ := g.compactApproximateIdentity₂ _ hN
  have hαi : Integrable (fun x => (α x : ℂ)) g.μ :=
    (Complex.continuous_ofReal.comp αc).integrable_of_hasCompactSupport (αs.comp_left Complex.ofReal_zero)
  refine ⟨g.π.op g.μ hαi ∘L ((LevelFixedVectors₄ g U).starProjection ∘L g.π1.op g.μG ha),
    αcpt.comp_clm ((LevelFixedVectors₄ g U).starProjection ∘L g.π1.op g.μG ha), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (half_lt_self hε)
  have hz : (LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v) ∈ LevelFixedVectors₄ g U := (LevelFixedVectors₄ g U).starProjection_apply_mem _
  have e1 : ∫ x, (α x : ℂ) • (LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v) ∂g.μ =
      (LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v) := by
    rw [integral_smul_const, integral_complex_ofReal, αint]; simp
  have iz := hαi.smul_const (𝕜 := ℂ) ((LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v))
  have e2 : ((LevelFixedVectors₄ g U).starProjection ∘L g.π1.op g.μG ha - g.π.op g.μ hαi ∘L ((LevelFixedVectors₄ g U).starProjection ∘L
      g.π1.op g.μG ha)) v = ∫ x, (α x : ℂ) • ((LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v) -
      g.π.ρ x ((LevelFixedVectors₄ g U).starProjection (g.π1.op g.μG ha v))) ∂g.μ := by
    simp only [smul_sub]
    rw [integral_sub iz (g.π.op_int hαi _), e1]; rfl
  rw [e2]
  refine (norm_integral_le_of_norm_le ((αc.integrable_of_hasCompactSupport αs).mul_const (ε / 2 * ‖v‖))
    (.of_forall fun x => ?_)).trans ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (αnn x)]
    by_cases hx : α x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ?_ (αnn x)
    obtain ⟨h1, h2⟩ := αsu hx
    have hdec : x = g.j1 (g.e x).1 * g.j2 (g.e x).2 := g.e.injective (by rw [map_mul, e_j1, e_j2]; simp)
    rw [hdec, g.π.mul, hz _ h2, ← P1, ← map_sub]
    refine ((LevelFixedVectors₄ g U).norm_starProjection_apply_le _).trans ?_
    rw [norm_sub_rev]; exact hVε _ h1 v
  · rw [integral_mul_const, αint, one_mul]
theorem isCompactOperator_sub_op (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf)) {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W)
    (hWU : W ≤ LevelFixedVectors₄ g U) {a : G → ℂ} (ha : Integrable a g.μG) (hc : Continuous a) (hs : HasCompactSupport a) :
    IsCompactOperator ((g.π1.sub hW).op g.μG ha) := by
  have := hW.1.completeSpace_coe
  have key := ((cptU g U hUo ha hc hs).clm_comp W.orthogonalProjectionOnto).comp_clm W.subtypeL
  refine (congrArg IsCompactOperator (funext fun v => Subtype.ext ?_)).mp key
  have hv : g.π1.op g.μG ha v.1 ∈ W := by rw [← opW g hW ha v]; exact (_ : W).2
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp', Submodule.subtypeL_apply]
  rw [opW g hW ha v]
  rw [ (LevelFixedVectors₄ g U).starProjection_eq_self_iff.2 (hWU hv),
    show g.π1.op g.μG ha v.1 = ((⟨_, hv⟩ : W) : g.π.E) from rfl, W.orthogonalProjectionOnto_mem_subspace_eq_self]
end cpt2
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
abbrev Y : Submodule ℂ g.π.E := SmoothVectorEstimates.WeakCasimirEigenspace S g.π1 w.cas
theorem Y_ci : g.π1.IsClosedInvariant (Y g w) := SmoothVectorEstimates.CI_Zc _
theorem Y_M (M : g.π.E →L[ℂ] g.π.E) (h : (∀ x v, M (g.π1.ρ x v) = g.π1.ρ (S.θ x) (M v)) ∨
    ∀ x v, M (g.π1.ρ x v) = g.π1.ρ x (M v)) {v} (hv : v ∈ Y g w) : M v ∈ Y g w := by
  have := g.hG
  exact SmoothVectorEstimates.mem_Zc_of_intertwining (S := S) (π := g.π1) g.μG w.cas M h v hv
theorem Y_j2 (x : Gf) {v} (hv : v ∈ Y g w) : g.π.ρ (g.j2 x) v ∈ Y g w :=
  Y_M g w (g.π.ρ (g.j2 x)).toContinuousLinearEquiv.toContinuousLinearMap
    (Or.inr fun a v => (rcomm g a x v).symm) hv
theorem mem_Y {v} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S g.π1) : v ∈ Y g w ↔ casimirApply S g.π1 v = (w.cas : ℂ) • v := by
  have := g.hG
  rw [casE_eq_casimir hv]
  constructor
  · intro h; exact SmoothVectorEstimates.casimir_eq_smul_of_mem_Zc g.μG (v := ⟨v, hv⟩) h
  · intro h; show SmoothVectorEstimates.CasimirAdjointGraph S g.π1 v _; rw [← h]; exact SmoothVectorEstimates.CasimirAdjointGraph.sm ⟨v, hv⟩
theorem mem_harmonicCochains {c} : c ∈ HarmonicCochains g w ↔ c ∈ w.RelativeLieCochains g.π1 ∧ ∀ p, c p ∈ OpenFixedVectors g.π g.j2 ∧ c p ∈ SmoothVectorEstimates.SmoothVectors₄ S g.π1 ∧ c p ∈ Y g w :=
  ⟨fun h => ⟨h.1, fun p => ⟨(h.2 p).1, (h.2 p).2.1, (mem_Y g w (h.2 p).2.1).2 (h.2 p).2.2⟩⟩,
   fun h => ⟨h.1, fun p => ⟨(h.2 p).1, (h.2 p).2.1, (mem_Y g w (h.2 p).2.1).1 (h.2 p).2.2⟩⟩⟩
section sub
variable {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W)
theorem smooth_coe_of_smooth_sub_archimedean {v : (g.π1.sub hW).E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub hW)) : (v : g.π.E) ∈ SmoothVectorEstimates.SmoothVectors₄ S g.π1 :=
  SmoothVectorEstimates.IsLocallySmooth.comp (L := S.toLG) h (W.subtypeL.restrictScalars ℝ).contDiff
theorem coe_DL_pi1_subrep (Z) {v : (g.π1.sub hW).E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub hW)) :
    (S.DL (g.π1.sub hW) Z v : g.π.E) = S.DL g.π1 Z v :=
  (SmoothVectorEstimates.cL W.subtypeL (SmoothVectorEstimates.hD0 h Z)).unique (SmoothVectorEstimates.hD0 (smooth_coe_of_smooth_sub_archimedean g hW h) Z)
theorem casSc (hWY : W ≤ Y g w) : S.CasimirActsByScalar (g.π1.sub hW) w.cas := fun v hv => Subtype.ext (by
  have := (mem_Y g w (smooth_coe_of_smooth_sub_archimedean g hW hv)).1 (hWY v.2)
  simp only [casimirApply] at this
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, coe_DL_pi1_subrep g hW _ (SmoothVectorEstimates.DL_mem_smooth hv _),
    coe_DL_pi1_subrep g hW _ hv, this])
theorem compact_approxIdentity_subrep (S : Sym G A ι κ) (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf)) (hWU : W ≤ LevelFixedVectors₄ g U) : CompactApproximateIdentity (g.π1.sub hW) g.μG :=
  fun V hV => by
  have := g.hG
  obtain ⟨a, a1, a2, a3, a4⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx S.toLG g.μG hV
  have ia := a1.cont.integrable_of_hasCompactSupport (μ := g.μG) a1.2
  refine ⟨fun x => a (S.r x), Complex.continuous_re.comp a1.cont, a1.2.comp_left (g := Complex.re) rfl, a4,
    fun _ => a2 _, a3, ?_⟩
  exact isCompactOperator_sub_op g U hUo hW hWU ia a1.cont a1.2
theorem lift_mem {c : Finset ι × δ → g.π.E} (hc : c ∈ w.RelativeLieCochains g.π1) (hv : ∀ p, c p ∈ W) :
    (fun p => (⟨c p, hv p⟩ : W)) ∈ w.RelativeLieCochains (g.π1.sub hW) := (SmoothVectorEstimates.mem_Co w).2 fun k hk => funext fun p => Subtype.ext (by
  have := congrFun ((SmoothVectorEstimates.mem_Co w).1 hc k hk) p
  refine Eq.trans ?_ this
  show ((∑ q, _ • _ : W) : g.π.E) = ∑ q, _ • _
  push_cast; rfl)
end sub

def FixedWeakEigenspace (U : Subgroup Gf) : Submodule ℂ g.π.E := Y g w ⊓ LevelFixedVectors₄ g U
theorem CI_WU (U : Subgroup Gf) : g.π1.IsClosedInvariant (FixedWeakEigenspace g w U) :=
  ⟨by rw [FixedWeakEigenspace, Submodule.coe_inf]; exact (Y_ci g w).1.inter (CI_FU g U).1,
   fun x v hv => ⟨(Y_ci g w).2 x v hv.1, (CI_FU g U).2 x v hv.2⟩⟩
theorem coe_d {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W) (c : Finset ι × δ → (g.π1.sub hW).E)
    (hs : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub hW)) (p) :
    ((w.d (g.π1.sub hW) c p : W) : g.π.E) = w.d g.π1 (fun q => (c q : g.π.E)) p := by
  simp only [Sym.CoefficientSystem.d, Finset.sum_apply, Pi.add_apply, Submodule.coe_sum, Submodule.coe_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Submodule.coe_sum, Submodule.coe_smul,
    coe_DL_pi1_subrep g hW _ (hs _)]
theorem spec (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf)) :
    FiniteDimensional ℂ (w.RelativeLieCochains (g.π1.sub (CI_WU g w U))) ∧
    (∀ x ∈ w.RelativeLieCochains (g.π1.sub (CI_WU g w U)), ∀ p, S.SmV (g.π1.sub (CI_WU g w U)) (x p)) ∧
    ∀ x ∈ w.RelativeLieCochains (g.π1.sub (CI_WU g w U)), w.d (g.π1.sub (CI_WU g w U)) x = 0 := by
  have := g.hG
  obtain ⟨V, hVo, hKV, hV⟩ := hSp hId G A ι κ S g.μG inferInstance inferInstance
  obtain ⟨Φ, hΦ, hsupp⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V hVo hKV
  have cs := casSc g w (CI_WU g w U) inf_le_left
  have fd := SmoothVectorEstimates.Co_fd w g.μG cs (compact_approxIdentity_subrep g (CI_WU g w U) S U hUo inf_le_right)
  obtain ⟨h1, h2, -, -⟩ := hV Φ hΦ hsupp δ w (g.π1.sub (CI_WU g w U)) w.cas cs fd
  exact ⟨fd, h1, h2 rfl⟩
theorem char (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf))
    {c : Finset ι × δ → g.π.E} (hc : c ∈ w.RelativeLieCochains g.π1) (hv : ∀ p, c p ∈ FixedWeakEigenspace g w U) :
    c ∈ HarmonicCochains g w ∧ w.d g.π1 c = 0 := by
  obtain ⟨fd, h1, h2⟩ := spec g w hEx hSp hId U hUo
  have hc' := lift_mem g w (CI_WU g w U) hc hv
  have sm : ∀ p, (⟨c p, hv p⟩ : FixedWeakEigenspace g w U) ∈ SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub (CI_WU g w U)) := fun p => h1 _ hc' p
  refine ⟨(mem_harmonicCochains g w).2 ⟨hc, fun p => ⟨Filter.mem_of_superset (hUo.mem_nhds U.one_mem) fun h hh => (hv p).2 h hh,
    smooth_coe_of_smooth_sub_archimedean g (CI_WU g w U) (sm p), (hv p).1⟩⟩, funext fun p => ?_⟩
  have := coe_d g w (CI_WU g w U) _ sm p
  rw [h2 _ hc'] at this
  exact this.symm
theorem admis (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) : SymplecticTransfer.Admis (harmonicCochainRepresentation g w) := by
  refine ⟨smooth g w, fun J hJ => ?_⟩
  obtain ⟨U, hUo, hUc, hUJ⟩ := lg J (hJ.mem_nhds J.one_mem)
  obtain ⟨fd, -, -⟩ := spec g w hEx hSp hId U hUo
  let L : (Finset ι × δ → (g.π1.sub (CI_WU g w U)).E) →ₗ[ℂ] (Finset ι × δ → g.π.E) :=
    (FixedWeakEigenspace g w U).subtype.compLeft _
  let F : Submodule ℂ (HarmonicCochains g w) := ((w.RelativeLieCochains (g.π1.sub (CI_WU g w U))).map L).comap (HarmonicCochains g w).subtype
  have : FiniteDimensional ℂ F := Module.Finite.of_injective (((HarmonicCochains g w).subtype).restrict (p := F)
    (q := (w.RelativeLieCochains (g.π1.sub (CI_WU g w U))).map L) fun x hx => hx)
    fun x y e => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val e))
  refine ⟨F, this, fun ξ hξ => ?_⟩
  have hv : ∀ p, ξ.1 p ∈ FixedWeakEigenspace g w U := fun p => ⟨(((mem_harmonicCochains g w).1 ξ.2).2 p).2.2, fun u hu => by
    have := congrFun (congrArg Subtype.val (hξ u (hUJ hu))) p
    exact this⟩
  exact ⟨_, lift_mem g w (CI_WU g w U) ((mem_harmonicCochains g w).1 ξ.2).1 hv, rfl⟩
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem dec (h : g.H) : h = g.j1 (g.e h).1 * g.j2 (g.e h).2 := g.e.injective (by rw [map_mul, e_j1, e_j2]; simp)
theorem irr_le {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) {v} (hv : v ∈ Z) (hvY : v ∈ Y g w) (v0 : v ≠ 0) :
    Z ≤ Y g w := by
  have ci : g.π.IsClosedInvariant (Z ⊓ Y g w) := ⟨by rw [Submodule.coe_inf]; exact hZ.1.1.inter (Y_ci g w).1, fun h u hu => by
    rw [dec g h, g.π.mul]
    exact ⟨hZ.1.2 _ _ (hZ.1.2 _ _ hu.1), (Y_ci g w).2 _ _ (Y_j2 g w _ hu.2)⟩⟩
  rcases hZ.2.2 _ inf_le_left ci with h | h
  · exact absurd (show v ∈ (⊥ : Submodule ℂ g.π.E) by rw [← h]; exact ⟨hv, hvY⟩) (by simpa using v0)
  · rw [← h]; exact inf_le_right
theorem exists_level_fixing_of_smooth (lg : HasCompactOpenSubgroupBasis Gf) (c : Finset ι × δ → g.π.E) (h : ∀ p, c p ∈ OpenFixedVectors g.π g.j2) :
    ∃ U : Subgroup Gf, IsOpen (U : Set Gf) ∧ IsCompact (U : Set Gf) ∧ ∀ p, c p ∈ LevelFixedVectors₄ g U := by
  have : ∀ᶠ x in 𝓝 (1 : Gf), ∀ p, g.π.ρ (g.j2 x) (c p) = c p := Filter.eventually_all.2 fun p => h p
  obtain ⟨U, hUo, hUc, hU⟩ := lg _ this
  exact ⟨U, hUo, hUc, fun p u hu => hU hu p⟩
theorem closedH (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) {Z : Submodule ℂ g.π.E}
    (hZ : g.π.IrrSub Z) (hy : ∃ y, y ≠ 0 ∧ ∀ p, (HarmonicCochains g w).subtype y p ∈ Z) :
    ∀ c ∈ w.RelativeLieCochains g.π1, (∀ p, c p ∈ Z ∧ c p ∈ OpenFixedVectors g.π g.j2) → c ∈ LinearMap.range (HarmonicCochains g w).subtype ∧ w.d g.π1 c = 0 := by
  obtain ⟨y, y0, hyZ⟩ := hy
  obtain ⟨p0, hp0⟩ : ∃ p, y.1 p ≠ 0 := by
    by_contra h; push Not at h; exact y0 (Subtype.ext (funext h))
  have le := irr_le g w hZ (hyZ p0) (((mem_harmonicCochains g w).1 y.2).2 p0).2.2 hp0
  intro c hc hcZ
  obtain ⟨U, hUo, -, hU⟩ := exists_level_fixing_of_smooth g lg c fun p => (hcZ p).2
  obtain ⟨h1, h2⟩ := char g w hEx hSp hId U hUo hc fun p => ⟨le (hcZ p).1, hU p⟩
  exact ⟨⟨⟨c, h1⟩, rfl⟩, h2⟩
theorem eq_zero_of_orthogonal_irreducibles {v : g.π.E} (h : ∀ Z, g.π.IrrSub Z → ∀ u ∈ Z, ⟪u, v⟫_ℂ = 0) : v = 0 := by
  by_contra v0
  have hd : g.π.Disc := g.compactApproximateIdentity₂.disc
  obtain ⟨Z0, hle, hirr⟩ := (LocalHarmonicAnalysis.stDisc g.π hd).1 (g.π.cyc v) (g.π.cyc_ci v)
    ((Submodule.ne_bot_iff _).2 ⟨v, g.π.mem_cyc v, v0⟩)
  have h1 : g.π.cyc v ≤ Z0ᗮ := UnitaryContinuousRep.cyc_le hirr.1.orth ((Submodule.mem_orthogonal _ _).2 fun u hu => h Z0 hirr u hu)
  exact hirr.2.1 ((Submodule.orthogonal_disjoint Z0).eq_bot_of_le (hle.trans h1))

section span
variable {Z : Submodule ℂ g.π.E}
def InvariantSubspaceProjection (hZ : g.π.IsClosedInvariant Z) : g.π.E →L[ℂ] g.π.E := by haveI := hZ.hop; exact Z.starProjection
theorem PZ_rho_comm (hZ : g.π.IsClosedInvariant Z) (h : g.H) (v) : InvariantSubspaceProjection g hZ (g.π.ρ h v) = g.π.ρ h (InvariantSubspaceProjection g hZ v) := by
  haveI := hZ.hop
  exact proj_comm Z (g.π.ρ h) (fun v hv => hZ.2 h v hv) (fun v hv => by rw [symm_eq]; exact hZ.2 _ v hv) v
theorem PZ_apply_mem₂ (hZ : g.π.IsClosedInvariant Z) (v) : InvariantSubspaceProjection g hZ v ∈ Z := by haveI := hZ.hop; exact Z.starProjection_apply_mem v
theorem inner_PZ_eq_inner_PZ_PZ (hZ : g.π.IsClosedInvariant Z) (v) : ⟪v, InvariantSubspaceProjection g hZ v⟫_ℂ = ⟪InvariantSubspaceProjection g hZ v, InvariantSubspaceProjection g hZ v⟫_ℂ := by
  haveI := hZ.hop
  have := Z.starProjection_inner_eq_zero v (InvariantSubspaceProjection g hZ v) (PZ_apply_mem₂ g hZ v)
  rw [inner_sub_left, sub_eq_zero] at this; exact this
theorem inner_eq_zero_of_PZ_eq_zero (hZ : g.π.IsClosedInvariant Z) {v} (h : InvariantSubspaceProjection g hZ v = 0) : ∀ u ∈ Z, ⟪u, v⟫_ℂ = 0 := by
  haveI := hZ.hop
  have := (Submodule.starProjection_apply_eq_zero_iff _).1 h
  exact (Submodule.mem_orthogonal _ _).1 this
theorem compLeft_PZ_mem_Hm (hZ : g.π.IsClosedInvariant Z) {c} (hc : c ∈ HarmonicCochains g w) :
    ((InvariantSubspaceProjection g hZ : g.π.E →ₗ[ℂ] g.π.E).compLeft (Finset ι × δ)) c ∈ HarmonicCochains g w :=
  compLeft_mem_harmonicCochains g w (InvariantSubspaceProjection g hZ) (fun x v => PZ_rho_comm g hZ (g.j1 x) v) (fun v hv => hv.mono fun h e => by
    show g.π.ρ (g.j2 h) (InvariantSubspaceProjection g hZ v) = InvariantSubspaceProjection g hZ v; rw [← PZ_rho_comm, e]) hc
def HarmonicCochainProjection (hZ : g.π.IsClosedInvariant Z) : Module.End ℂ (HarmonicCochains g w) :=
  ((InvariantSubspaceProjection g hZ : g.π.E →ₗ[ℂ] g.π.E).compLeft (Finset ι × δ)).restrict fun c hc => compLeft_PZ_mem_Hm g w hZ hc
theorem QZ_apply (hZ : g.π.IsClosedInvariant Z) (c : HarmonicCochains g w) (p) : (HarmonicCochainProjection g w hZ c).1 p = InvariantSubspaceProjection g hZ (c.1 p) := rfl
def levelFixedHarmonicCochains (U : Subgroup Gf) : Submodule ℂ (HarmonicCochains g w) where
  carrier := {c | ∀ p, c.1 p ∈ LevelFixedVectors₄ g U}
  zero_mem' p := zero_mem _
  add_mem' ha hb p := add_mem (ha p) (hb p)
  smul_mem' z c hc p := Submodule.smul_mem _ z (hc p)
theorem fd_fix (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf)) :
    FiniteDimensional ℂ (levelFixedHarmonicCochains g w U) := by
  obtain ⟨fd, -, -⟩ := spec g w hEx hSp hId U hUo
  let L : (Finset ι × δ → (g.π1.sub (CI_WU g w U)).E) →ₗ[ℂ] (Finset ι × δ → g.π.E) :=
    (FixedWeakEigenspace g w U).subtype.compLeft _
  let F : Submodule ℂ (HarmonicCochains g w) := ((w.RelativeLieCochains (g.π1.sub (CI_WU g w U))).map L).comap (HarmonicCochains g w).subtype
  have : FiniteDimensional ℂ F := Module.Finite.of_injective (((HarmonicCochains g w).subtype).restrict (p := F)
    (q := (w.RelativeLieCochains (g.π1.sub (CI_WU g w U))).map L) fun x hx => hx)
    fun x y e => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val e))
  refine Submodule.finiteDimensional_of_le (fun ξ hξ => ?_ : levelFixedHarmonicCochains g w U ≤ F)
  have hv : ∀ p, ξ.1 p ∈ FixedWeakEigenspace g w U := fun p => ⟨(((mem_harmonicCochains g w).1 ξ.2).2 p).2.2, hξ p⟩
  exact ⟨_, lift_mem g w (CI_WU g w U) ((mem_harmonicCochains g w).1 ξ.2).1 hv, rfl⟩
theorem QZ_mem_fixS (hZ : g.π.IsClosedInvariant Z) (U : Subgroup Gf) {c} (hc : c ∈ levelFixedHarmonicCochains g w U) : HarmonicCochainProjection g w hZ c ∈ levelFixedHarmonicCochains g w U :=
  fun p u hu => by
  show g.π.ρ (g.j2 u) (InvariantSubspaceProjection g hZ (c.1 p)) = InvariantSubspaceProjection g hZ (c.1 p); rw [← PZ_rho_comm, hc p u hu]

theorem iSup_irreducible_harmonicCochains_eq_top (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) :
    ⨆ Z ∈ {Z | g.π.IrrSub Z}, (Submodule.pi Set.univ fun _ => Z).comap (HarmonicCochains g w).subtype = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨U, hUo, -, hyU⟩ := exists_level_fixing_of_smooth g lg y.1 fun p => (y.2.2 p).1
  haveI := fd_fix g w hEx hSp hId U hUo
  let Sp : Submodule ℂ (HarmonicCochains g w) :=
    Submodule.span ℂ {x | ∃ Z, ∃ hZ : g.π.IrrSub Z, ∃ c ∈ levelFixedHarmonicCochains g w U, x = HarmonicCochainProjection g w hZ.1 c}
  have SpX : Sp ≤ levelFixedHarmonicCochains g w U := Submodule.span_le.2 (by rintro _ ⟨Z, hZ, c, hc, rfl⟩; exact QZ_mem_fixS g w hZ.1 U hc)
  have Sp_le : Sp ≤ ⨆ Z ∈ {Z | g.π.IrrSub Z}, (Submodule.pi Set.univ fun _ => Z).comap (HarmonicCochains g w).subtype :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, hZ, c, hc, rfl⟩
      exact (le_iSup₂ (f := fun Z (_ : Z ∈ {Z | g.π.IrrSub Z}) =>
        (Submodule.pi Set.univ fun _ => Z).comap (HarmonicCochains g w).subtype) Z hZ) (fun p _ => PZ_apply_mem₂ g hZ.1 _))
  refine Sp_le ?_
  haveI : FiniteDimensional ℂ Sp := Submodule.finiteDimensional_of_le SpX
  let e : (Finset ι × δ → g.π.E) →ₗ[ℂ] PiLp 2 (fun _ : Finset ι × δ => g.π.E) :=
    (WithLp.linearEquiv 2 ℂ (Finset ι × δ → g.π.E)).symm.toLinearMap
  let S2 := (Sp.map (HarmonicCochains g w).subtype).map e
  obtain ⟨_, ⟨s, hs, rfl⟩, hse⟩ := Submodule.mem_map.1 (S2.starProjection_apply_mem (e y.1))
  have hz : y - s ∈ levelFixedHarmonicCochains g w U := sub_mem hyU (SpX hs)
  have key : ∀ Z (hZ : g.π.IrrSub Z) p, InvariantSubspaceProjection g hZ.1 ((y - s).1 p) = 0 := by
    intro Z hZ
    have hq : HarmonicCochainProjection g w hZ.1 (y - s) ∈ Sp := Submodule.subset_span ⟨Z, hZ, _, hz, rfl⟩
    have h0 := S2.starProjection_inner_eq_zero (e y.1) (e (HarmonicCochainProjection g w hZ.1 (y - s)).1)
      (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hq))
    rw [← hse] at h0
    have e1 : e y.1 - e ((HarmonicCochains g w).subtype s) = e (y - s).1 := by simp [map_sub]
    rw [e1, PiLp.inner_apply] at h0
    have h1 : ∑ p, ⟪InvariantSubspaceProjection g hZ.1 ((y - s).1 p), InvariantSubspaceProjection g hZ.1 ((y - s).1 p)⟫_ℂ = 0 := by
      rw [← h0]; exact Finset.sum_congr rfl fun p _ => (inner_PZ_eq_inner_PZ_PZ g hZ.1 _).symm
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.zero_re] at h2
    have h3 : ∀ p, (⟪InvariantSubspaceProjection g hZ.1 ((y - s).1 p), InvariantSubspaceProjection g hZ.1 ((y - s).1 p)⟫_ℂ).re = ‖InvariantSubspaceProjection g hZ.1 ((y - s).1 p)‖ ^ 2 :=
      fun p => inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [h3] at h2
    intro p
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by positivity).1 h2 p (Finset.mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have z0 : y - s = 0 := Subtype.ext (funext fun p =>
    eq_zero_of_orthogonal_irreducibles g fun Z hZ u hu => inner_eq_zero_of_PZ_eq_zero g hZ.1 (key Z hZ p) u hu)
  rw [sub_eq_zero.1 z0]; exact hs
end span
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) (S : Sym G A ι κ)
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
abbrev π2 : UnitaryContinuousRep Gf := g.π.comp g.j2 (cont_j2 g)
def cvK (μ : Measure G) (Φ Φ' : G → Matrix (Finset ι) (Finset ι) ℝ) (x : G) : Matrix (Finset ι) (Finset ι) ℝ :=
  of fun P Q => ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ
def OperatorTensorFactorsAt : Prop := ∀ (a : G → ℂ) (f : Gf → ℂ), Integrable a g.μG → Integrable f g.μf →
  Integrable (g.tensorTestFunction₂ a f) g.μ ∧ SimpleTraceFormula.Op g.π g.μ (g.tensorTestFunction₂ a f) = SimpleTraceFormula.Op g.π1 g.μG a * SimpleTraceFormula.Op (π2 g) g.μf f
def HarmonicActionIsCoordinatewise : Prop := LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Gf → ∀ f : Gf → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f → ∀ (c : HarmonicCochains g w) p,
  (SimpleTraceFormula.opR g.μf (MM g w) f c).1 p = SimpleTraceFormula.Op (π2 g) g.μf f (c.1 p)
def AdmAt : Prop := g.SmoothedCuspFormsBounded₃ S → LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis Gf → ∀ Φ₁ Φ₂ Φ₃ Φ₄, EulerPoincareKernel S g.μG Φ₁ → EulerPoincareKernel S g.μG Φ₂ → EulerPoincareKernel S g.μG Φ₃ →
  EulerPoincareKernel S g.μG Φ₄ → ∀ (s₀ : G) (f : Gf → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f →
  SimpleTraceFormula.CuspFn g.𝒩 (g.tensorTestFunction₂ (fun x => w.φ (cvK g.μG (cvK g.μG Φ₁ Φ₂) (cvK g.μG Φ₃ Φ₄)) (s₀⁻¹ * x)) f) →
  SimpleTraceFormula.Adm g.𝒩 g.hD (g.tensorTestFunction₂ (fun x => w.φ (cvK g.μG (cvK g.μG Φ₁ Φ₂) (cvK g.μG Φ₃ Φ₄)) (s₀⁻¹ * x)) f)
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) (S : Sym G A ι κ)
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem esymm_prod (y : G) (z : Gf) : g.e.symm (y, z) = g.j1 y * g.j2 z := by
  apply g.e.injective
  simp [map_mul, e_j1, e_j2]
theorem operator_tensor_factors : OperatorTensorFactorsAt g := by
  intro a f ha hf
  haveI := g.hG; haveI := g.hf
  let em : g.H ≃ᵐ G × Gf := g.e.toHomeomorph.toMeasurableEquiv
  have hm : g.μ.map em = g.μG.prod g.μf := g.prod
  have hten : g.tensorTestFunction₂ a f = (fun p : G × Gf => a p.1 * f p.2) ∘ em := rfl
  have hI : Integrable (fun p : G × Gf => a p.1 * f p.2) (g.μG.prod g.μf) := ha.mul_prod hf
  have hI' : Integrable (g.tensorTestFunction₂ a f) g.μ := by
    rw [hten, ← integrable_map_equiv em, hm]; exact hI
  refine ⟨hI', ?_⟩
  ext v
  simp only [SimpleTraceFormula.Op, dif_pos hI', dif_pos ha, dif_pos hf, ContinuousLinearMap.mul_apply, UnitaryContinuousRep.op,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  set F : G × Gf → g.π.E := fun p => (a p.1 * f p.2) • g.π.ρ (g.e.symm p) v with hF
  have hcont : Continuous fun p : G × Gf => g.π.ρ (g.e.symm p) v := (g.π.cont v).comp g.e.symm.continuous
  have hFi : Integrable F (g.μG.prod g.μf) :=
    (hI.norm.mul_const ‖v‖).mono' (hI.1.smul hcont.aestronglyMeasurable)
      (.of_forall fun p => by simp only [hF, norm_smul, LinearIsometryEquiv.norm_map]; rfl)
  have e1 : ∫ x, g.tensorTestFunction₂ a f x • g.π.ρ x v ∂g.μ = ∫ p, F p ∂(g.μG.prod g.μf) := by
    rw [← hm, integral_map_equiv em F]
    congr 1; funext x
    have : g.e.symm (em x) = x := g.e.symm_apply_apply x
    simp only [hF, this]; rfl
  rw [e1, integral_prod F hFi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hz := (g.π.comp g.j2 (cont_j2 g)).op_int hf v
  have : ∀ z, F (y, z) =
      a y • ((g.π.ρ (g.j1 y)).toContinuousLinearEquiv : g.π.E →L[ℂ] g.π.E) (f z • g.π.ρ (g.j2 z) v) := by
    intro z; simp only [hF, esymm_prod]; rw [g.π.mul]; simp [mul_smul]
  refine (integral_congr_ae (.of_forall fun z => this z)).trans ?_
  rw [integral_smul]
  exact congrArg (a y • ·) (ContinuousLinearMap.integral_comp_comm _ hz)
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
section th
variable {g} {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf)
include hT
theorem θf_one : θf 1 = 1 := by
  have := hT.1 1
  simp only [map_one] at this
  exact (congrArg Prod.snd this).symm
theorem θ_j1 (x : G) : g.θ (g.j1 x) = g.j1 (s₀ * S.θ x * s₀⁻¹) :=
  g.e.injective (by rw [hT.1, e_j1, e_j1]; simp [θf_one hT])
theorem θ_j2 (y : Gf) : g.θ (g.j2 y) = g.j2 (θf y) :=
  g.e.injective (by rw [hT.1, e_j2, e_j2]; simp)
theorem θf_cont : Continuous θf := by
  have : θf = fun y => (g.e (g.θ (g.j2 y))).2 := funext fun y => by rw [θ_j2 hT, e_j2]
  rw [this]; exact continuous_snd.comp ((map_continuous g.e).comp ((map_continuous g.θ).comp (cont_j2 g)))
theorem θf_inv (y : Gf) : θf (θf y) = y := by
  have := g.θθ (g.j2 y)
  rw [θ_j2 hT, θ_j2 hT] at this
  have := congrArg (fun h => (g.e h).2) this
  simpa [e_j2] using this
end th
section I0
variable {g} {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E} (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀)
include hI
theorem I0_left (h : g.H) (v) : I₀ (g.π.ρ h v) = g.π.ρ (g.θ h) (I₀ v) := by
  have := hI.int (g.θ h) v; rwa [g.θθ] at this
theorem I0_sq (v) : I₀ (I₀ v) = v := by
  have key : (fun v => I₀ (I₀ v)) ∘ (jH (cuspidalL2Space_closed_invariant (𝒩 := g.𝒩) g.hD)) = id ∘ jH (cuspidalL2Space_closed_invariant (𝒩 := g.𝒩) g.hD) :=
    funext fun f => by
    have m1 := SimpleTraceFormula.SimpleTraceFormulaKernel.memθ g.hD g.aut f.2
    have m2 := SimpleTraceFormula.SimpleTraceFormulaKernel.memθ g.hD g.aut m1
    have e1 := hI.fn f ⟨_, m1⟩ rfl
    have e2 := hI.fn ⟨_, m1⟩ ⟨_, m2⟩ rfl
    simp only [Function.comp_apply, id]
    rw [e1, e2]
    congr 1; ext x; simp [g.θθ]
  exact congrFun ((denseRange_jH _).equalizer (by fun_prop) continuous_id key) v
end I0

theorem sC_sq : SmoothVectorEstimates.sC S * SmoothVectorEstimates.sC S = 1 := by
  have hs : (S.s : ℂ) * (S.s : ℂ) = 1 := by exact_mod_cast SmoothVectorEstimates.ss (S := S)
  rw [SmoothVectorEstimates.sC_eq, mul_assoc, ← mul_assoc (Lam _), ← sgn_Lam, ← mul_assoc, ← mul_assoc, sgn_sq, one_mul, ← Lam_mul,
    smul_mul_smul, mul_one, hs, one_smul, Lam_one]
section M0
variable {g} {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf) {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E}
  (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀)
variable (s₀ I₀) in
def M0 : g.π.E →L[ℂ] g.π.E := (I₀.toContinuousLinearEquiv : g.π.E →L[ℂ] g.π.E) ∘L g.π.L (g.j1 s₀)
theorem M0_ap (v) : M0 s₀ I₀ v = I₀ (g.π.ρ (g.j1 s₀) v) := rfl
include hT hI
theorem M0_tw (x : G) (v) : M0 s₀ I₀ (g.π1.ρ x v) = g.π1.ρ (S.θ x) (M0 s₀ I₀ v) := by
  have hs : s₀⁻¹ = s₀ := (eq_inv_of_mul_eq_one_left hT.2.2).symm
  have hθs : S.θ s₀ = s₀ := S.θK s₀ hT.2.1
  show I₀ (g.π.ρ (g.j1 s₀) (g.π.ρ (g.j1 x) v)) = g.π.ρ (g.j1 (S.θ x)) (I₀ (g.π.ρ (g.j1 s₀) v))
  rw [← g.π.mul, ← map_mul, I0_left hI, I0_left hI, ← g.π.mul, θ_j1 hT, θ_j1 hT, ← map_mul, map_mul S.θ, hθs, hs]
  congr 3
  rw [← mul_assoc s₀ s₀, hT.2.2, one_mul, one_mul]
theorem M0_j2 (y : Gf) (v) : g.π.ρ (g.j2 y) (M0 s₀ I₀ v) = M0 s₀ I₀ (g.π.ρ (g.j2 (θf y)) v) := by
  show g.π.ρ (g.j2 y) (I₀ (g.π.ρ (g.j1 s₀) v)) = I₀ (g.π.ρ (g.j1 s₀) (g.π.ρ (g.j2 (θf y)) v))
  have := I0_left hI (g.θ (g.j2 y)) (g.π.ρ (g.j1 s₀) v)
  rw [g.θθ, θ_j2 hT] at this
  rw [← this, rcomm]
theorem M0_sq (v) : M0 s₀ I₀ (M0 s₀ I₀ v) = v := by
  have hs : s₀⁻¹ = s₀ := (eq_inv_of_mul_eq_one_left hT.2.2).symm
  have hθs : S.θ s₀ = s₀ := S.θK s₀ hT.2.1
  have h1 : ∀ u, g.π.ρ (g.j1 s₀) (I₀ u) = I₀ (g.π.ρ (g.j1 s₀) u) := fun u => by
    have := I0_left hI (g.θ (g.j1 s₀)) u
    rw [g.θθ, θ_j1 hT, hθs, hs, hT.2.2, one_mul] at this
    exact this.symm
  show I₀ (g.π.ρ (g.j1 s₀) (I₀ (g.π.ρ (g.j1 s₀) v))) = v
  rw [h1, I0_sq hI, ← g.π.mul, ← map_mul, hT.2.2, map_one, g.π.one]
theorem M0_Y {v} (hv : v ∈ Y g w) : M0 s₀ I₀ v ∈ Y g w := Y_M g w _ (Or.inl (M0_tw hT hI)) hv
theorem M0_mem_smooth {v} (hv : v ∈ OpenFixedVectors g.π g.j2) : M0 s₀ I₀ v ∈ OpenFixedVectors g.π g.j2 :=
  (((θf_cont hT).tendsto' 1 1 (θf_one hT)).eventually hv).mono fun y e => by
    show g.π.ρ (g.j2 y) (M0 s₀ I₀ v) = M0 s₀ I₀ v; rw [M0_j2 hT hI, e]
theorem IM_mem (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) {c} (hc : c ∈ HarmonicCochains g w) :
    w.sθ (M0 s₀ I₀).toLinearMap c ∈ HarmonicCochains g w := by
  have hc' := (mem_harmonicCochains g w).1 hc
  have co := SmoothVectorEstimates.sθ_mem w (M0_tw hT hI) c hc'.1
  have ent : ∀ p, w.sθ (M0 s₀ I₀).toLinearMap c p ∈ Y g w ⊓ OpenFixedVectors g.π g.j2 := fun p => by
    show ∑ q, _ • (M0 s₀ I₀) (c q) ∈ _
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
      ⟨M0_Y w hT hI (hc'.2 q).2.2, M0_mem_smooth hT hI (hc'.2 q).1⟩
  obtain ⟨U, hUo, -, hU⟩ := exists_level_fixing_of_smooth g lg _ fun p => (ent p).2
  exact (char g w hEx hSp hId U hUo co fun p => ⟨(ent p).1, hU p⟩).1
variable (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf)
def InvolutionOnHarmonicCochains : Module.End ℂ (HarmonicCochains g w) :=
  (w.sθ (M0 s₀ I₀).toLinearMap).restrict fun c hc => IM_mem w hT hI hEx hSp hId lg hc
theorem IM_ap (c : HarmonicCochains g w) : (InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg c).1 = w.sθ (M0 s₀ I₀).toLinearMap c.1 := rfl
theorem IM_sq (hII : w.I * w.I = 1) : InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg * InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg = 1 :=
  LinearMap.ext fun c => Subtype.ext (by
    have hM : (M0 s₀ I₀).toLinearMap * (M0 s₀ I₀).toLinearMap = 1 := LinearMap.ext fun v => M0_sq hT hI v
    show matrixTensorOperator (SmoothVectorEstimates.sC S ⊗ₖ w.I) (M0 s₀ I₀).toLinearMap (matrixTensorOperator (SmoothVectorEstimates.sC S ⊗ₖ w.I) (M0 s₀ I₀).toLinearMap c.1) = c.1
    rw [SmoothVectorEstimates.matrixTensorOperator_mul_apply, ← mul_kronecker_mul, sC_sq, hII, one_kronecker_one, hM, SmoothVectorEstimates.matrixTensorOperator_one₂]; rfl)
theorem IM_tw (x : Gf) : InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg * harmonicCochainRepresentation g w x = harmonicCochainRepresentation g w (θf x) * InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg :=
  LinearMap.ext fun c => Subtype.ext (funext fun p => by
    show ∑ q, _ • M0 s₀ I₀ (g.π.ρ (g.j2 x) (c.1 q)) = g.π.ρ (g.j2 (θf x)) (∑ q, _ • M0 s₀ I₀ (c.1 q))
    simp only [map_sum, map_smul, M0_j2 hT hI, θf_inv hT])
end M0
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
section lim
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (Z : ℕ → Submodule ℂ E)
  [∀ m, (Z m).HasOrthogonalProjection]
def PartialProjectionSum (n : ℕ) : E →L[ℂ] E := ∑ m ∈ Finset.range n, (Z m).starProjection
variable {Z} (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m')
include ho
theorem PP (m m' : ℕ) (v : E) : (Z m).starProjection ((Z m').starProjection v) =
    if m = m' then (Z m').starProjection v else 0 := by
  split_ifs with h
  · subst h; exact (Z m).starProjection_eq_self_iff.2 ((Z m).starProjection_apply_mem v)
  · exact (Submodule.starProjection_apply_eq_zero_iff _).2
      ((ho m' m (Ne.symm h)) ((Z m').starProjection_apply_mem v))
theorem starProjection_partialProjectionSum {m n : ℕ} (hm : m < n) (v : E) : (Z m).starProjection (PartialProjectionSum Z n v) = (Z m).starProjection v := by
  simp only [PartialProjectionSum, FunLike.coe_sum, Finset.sum_apply, map_sum, PP ho]
  rw [Finset.sum_ite_eq (Finset.range n) m]; simp [hm]
theorem norm_Qn_le (n : ℕ) (v : E) : ‖PartialProjectionSum Z n v‖ ≤ ‖v‖ := by
  have hq : PartialProjectionSum Z n v = ∑ m ∈ Finset.range n, (Z m).starProjection v := by simp [PartialProjectionSum]
  have e1 : ⟪PartialProjectionSum Z n v, PartialProjectionSum Z n v⟫_ℂ = ⟪v, PartialProjectionSum Z n v⟫_ℂ :=
    calc ⟪PartialProjectionSum Z n v, PartialProjectionSum Z n v⟫_ℂ = ∑ m ∈ Finset.range n, ⟪(Z m).starProjection v, PartialProjectionSum Z n v⟫_ℂ := by
          conv_lhs => rw [hq]
          rw [sum_inner, ← hq]
      _ = ∑ m ∈ Finset.range n, ⟪v, (Z m).starProjection v⟫_ℂ := Finset.sum_congr rfl fun m hm => by
          rw [Submodule.inner_starProjection_left_eq_right, starProjection_partialProjectionSum ho (Finset.mem_range.1 hm)]
      _ = ⟪v, PartialProjectionSum Z n v⟫_ℂ := by rw [hq, inner_sum]
  have h1 : ‖PartialProjectionSum Z n v‖ ^ 2 ≤ ‖v‖ * ‖PartialProjectionSum Z n v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show (⟪PartialProjectionSum Z n v, PartialProjectionSum Z n v⟫_ℂ : ℂ) = ⟪v, PartialProjectionSum Z n v⟫_ℂ from e1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (PartialProjectionSum Z n v)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith
theorem Qn_eq_self_of_mem_iSup {n : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i < n) {a : E} (ha : a ∈ ⨆ i ∈ s, Z i) : PartialProjectionSum Z n a = a := by
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 ha
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [PartialProjectionSum, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (hs i hi)) fun j _ hj => ?_]
  · exact (Z i).starProjection_eq_self_iff.2 (μ i).2
  · exact (Submodule.starProjection_apply_eq_zero_iff _).2 (ho i j (Ne.symm hj) (μ i).2)
theorem tendsto_Qn_of_dense (hd : (⨆ m, Z m).topologicalClosure = ⊤) (v : E) :
    Tendsto (fun n => PartialProjectionSum Z n v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hv : v ∈ (⨆ m, Z m).topologicalClosure := hd ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hv
  obtain ⟨a, ha, hva⟩ := hv (ε / 2) (half_pos hε)
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 ha
  refine ⟨s.sup id + 1, fun n hn => ?_⟩
  have hfix := Qn_eq_self_of_mem_iSup ho (n := n) (fun i hi => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hn) hs
  rw [dist_eq_norm] at hva ⊢
  calc ‖PartialProjectionSum Z n v - v‖ = ‖PartialProjectionSum Z n (v - a) + (a - v)‖ := by rw [map_sub, hfix]; abel_nf
    _ ≤ ‖v - a‖ + ‖v - a‖ := (norm_add_le _ _).trans (by rw [norm_sub_rev a v]; gcongr; exact norm_Qn_le ho n _)
    _ < ε := by linarith
theorem lim_tr (N : TraceCalculus) (hd : (⨆ m, Z m).topologicalClosure = ⊤) (T : E →L[ℂ] E) {c : ℂ} (hT : HasTr T c)
    (t : ℕ → ℂ) (ht : ∀ m, HasTr ((Z m).starProjection * T) (t m)) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, t m) atTop (𝓝 c) := by
  obtain ⟨-, hlin, -, -, -, hlim, -, -⟩ := N E
  have h0 : HasTr (0 : E →L[ℂ] E) 0 := by
    have := hlin T T c c (-1) hT hT; simpa using this
  have hs : ∀ n, HasTr (PartialProjectionSum Z n * T) (∑ m ∈ Finset.range n, t m) := fun n => by
    induction n with
    | zero => simpa [PartialProjectionSum] using h0
    | succ n ih =>
      have := hlin _ _ _ _ 1 (ht n) ih
      simpa [PartialProjectionSum, Finset.sum_range_succ, add_mul, add_comm] using this
  exact hlim T c (PartialProjectionSum Z) 1 _ c 1 hT (fun n => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using norm_Qn_le ho n v) (fun v => by simpa using tendsto_Qn_of_dense ho hd v) hs (by simpa using hT)
end lim
end UnitaryBaseChange.HarmonicModuleAction
end
end
