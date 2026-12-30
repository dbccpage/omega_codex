import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.R
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
section defs
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def IsDiscreteSeriesBlockData (k : RP K → Fin m → ℕ) : Prop := ∀ w i, 0 < k w i → ∃ j : Fin m, j.val = i.val + 1 ∧ k w j = 0
def st (k : Fin m → ℕ) (i : Fin m) : Fin m := if h : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < k j then h.choose else i
def off (k : Fin m → ℕ) (i : Fin m) : ℂ := if st k i = i then (k i : ℂ) / 2 else -(k (st k i) : ℂ) / 2
def cn (k : RP K → Fin m → ℕ) (c : Par K m) : Par K m := (fun w i => c.1 w (st (k w) i), c.2)
def bp (k : RP K → Fin m → ℕ) (c : Par K m) : Par K m := (fun w i => c.1 w (st (k w) i) + off (k w) i, c.2)
def BlockParameterCone₂ (k : RP K → Fin m → ℕ) : Set (Par K m) := {c | ∀ i j : Fin m, i < j →
  (∀ w, st (k w) i ≠ st (k w) j → ((cn k c).1 w j).re < ((cn k c).1 w i).re) ∧ ∀ w, (c.2 w j).re < (c.2 w i).re}
def Blk (k : RP K → Fin m → ℕ) (f : ArchimedeanGL₃ K m → ℂ) : Prop := ∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 →
  ∀ r : ℝ → GL (Fin m) ℝ, (∀ θ, IsRot i j θ (r θ)) → ∀ (p : ℤ) g, |p| ≤ k w i →
    ∫ θ in (0 : ℝ)..2 * Real.pi, f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) = 0
def phI (c : Par K m) (g : ArchimedeanGL₃ K m) : ℝ := (∏ w, LocalHarmonicAnalysis.Lr.ph (fun i => (c.1 w i.rev).re) (g.1 w)) *
  ∏ w, LocalHarmonicAnalysis.Lr.ph (fun i => (c.2 w i.rev).re) (g.2 w)
def simpleRootProduct (g : ArchimedeanGL₃ K m) : ℝ := ∏ i : Fin m, ∏ j : Fin m, if j.val = i.val + 1 then
  (∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j)) * ∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j) else 1
def HasSharpGauge₃ (c : Par K m) (W : ArchimedeanGL₃ K m → ℂ) : Prop := ∀ (N : ℕ) x, ∃ C : ℝ, ∀ g, ‖W (g * x)‖ * simpleRootProduct g ^ N ≤ C * phI c g
def Gen (C S : Set (Par K m)) : Prop := ∀ V ⊆ C, IsOpen V → V.Nonempty → ∃ V' ⊆ V, IsOpen V' ∧ V'.Nonempty ∧ V' ⊆ S
def cZ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) (z : IdeleGroup₃ K) : ℂ := cBI e l μ (scA (ι := Fin m) z).1
structure EntireWhittakerFamily₂ (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ)
    (k : RP K → Fin m → ℕ) (w : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop where
  hol : ∀ g, Differentiable ℂ fun μ => w μ g
  cont : Continuous (Function.uncurry w)
  ne : ∀ μ, IsArchimedeanUnipotentEquivariant false (w μ)
  cen : ∀ μ z g, w μ ((scA (ι := Fin m) z).1 * g) = cZ e l μ z * w μ g
  bd : ∀ R : ℝ, ∃ r : ℕ, ∀ N : ℕ, ∃ (C : ℝ) (B : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g x, ‖w μ (g * x)‖ * simpleRootProduct g ^ N ≤ C * ht g ^ r * ht x ^ B
  jac : Gen (BlockParameterCone₂ 0) {μ | ∃ a f, (glL (RP K) (CP K) m).Test a ∧ Sect e l μ f ∧
    w μ = Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) ∧ HasSharpGauge₃ μ (w μ)}
  sg : Gen (BlockParameterCone₂ k) {c | HasSharpGauge₃ (cn k c) (w (bp k c))}
variable (K m) in
def eI : ArchimedeanGL₃ K m := (rationalToAdelicGL₄ K _ (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val))).1
def PsI (ν : Measure (ArchimedeanGL₃ K n)) (W : ArchimedeanGL₃ K (n + 1) → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (s : ℂ) : ℂ :=
  ∫ h, W (archimedeanEmbedding n.le_succ h) * w h * (adI h : ℂ) ^ (s - 1 / 2) ∂ν
def DualZetaIntegral₃ (ν : Measure (ArchimedeanGL₃ K n)) (W : ArchimedeanGL₃ K (n + 1) → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (s : ℂ) : ℂ :=
  PsI ν (TotallyRealFunctoriality.dualWhittakerArchimedean W) (fun h => TotallyRealFunctoriality.dualWhittakerArchimedean w (TotallyRealFunctoriality.sgI K n * h)) s
def Str (a b : EReal) (s : ℂ) (c : Par K m) (c' : Par K n) : Prop := ∀ i j,
  (∀ w, a < (s + c.1 w i + c'.1 w j).re ∧ ((s + c.1 w i + c'.1 w j).re : EReal) < b) ∧
  ∀ w, a < (s + c.2 w i + c'.2 w j).re ∧ ((s + c.2 w i + c'.2 w j).re : EReal) < b
end defs
def FEs : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (lN : Measure (ArchUnipotent K (n + 1))) (lN' : Measure (ArchUnipotent K n))
  (ν : Measure (ArchimedeanGL₃ K (n + 1))) (ν' νs : Measure (ArchimedeanGL₃ K n)) e l μ e' l' μ' a f a' f' s, 0 < n → lN.IsHaarMeasure → lN'.IsHaarMeasure →
  ν.IsHaarMeasure → ν'.IsHaarMeasure → IsSec νs → μ ∈ BlockParameterCone₂ 0 → μ' ∈ BlockParameterCone₂ 0 → (glL (RP K) (CP K) (n + 1)).Test a →
  (glL (RP K) (CP K) n).Test a' → Sect e l μ f → Sect e' l' μ' f' → Str 0 1 s μ μ' →
  let W := fun g => Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) (eI K (n + 1) * g)
  let w := Jac lN' (RightConvolution₃ ν' (fun x => a' (rI x)) f')
  DualZetaIntegral₃ νs W w (1 - s) = TateGammaProduct e l μ e' l' μ' s * PsI νs W w s
def JacquetGindikinKarpelevichOpenCone : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)), lN.IsHaarMeasure →
  ∀ μ₀ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), ∃ C : ℝ, ∀ᶠ μ in 𝓝 μ₀, ∀ e l f (M : ℝ), Sect e l μ f → (∀ κ, ‖f (kI κ)‖ ≤ M) → ∀ g,
    Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * M * phI μ g
def IteratedJacquetIntegralBlockCone : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)) e l k
  (F : Par K m → ArchimedeanGL₃ K m → ℂ), lN.IsHaarMeasure → IsDiscreteSeriesBlockData k → (∀ c, Sect e l (bp k c) (F c) ∧ Blk k (F c)) →
  (∀ g, Differentiable ℂ fun c => F c g) → Continuous (Function.uncurry F) → ∃ J : Par K m → ArchimedeanGL₃ K m → ℂ,
    (∀ g, DifferentiableOn ℂ (fun c => J c g) (BlockParameterCone₂ k)) ∧ (∀ c ∈ BlockParameterCone₂ k, bp k c ∈ BlockParameterCone₂ 0 → J c = Jac lN (F c)) ∧
    ∀ c ∈ BlockParameterCone₂ k, ∃ C : ℝ, ∀ g, ‖J c g‖ ≤ C * phI (cn k c) g
def NzB : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)) e l k, lN.IsHaarMeasure → IsDiscreteSeriesBlockData k →
  (∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  ∃ c f, bp k c ∈ BlockParameterCone₂ 0 ∧ Sect e l (bp k c) f ∧ Blk k f ∧ Jac lN f ≠ 0
def SectionKernelFamily₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (lN : Measure (ArchUnipotent K (n + 1))) (ν : Measure (ArchimedeanGL₃ K (n + 1))) e l k,
  lN.IsHaarMeasure → ν.IsHaarMeasure → IsDiscreteSeriesBlockData k →
  (∀ w (i j : Fin (n + 1)), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  ∃ w c, EntireWhittakerFamily₂ lN ν e l k w ∧ w (bp k c) ≠ 0
def TemperedCuspFormFamily : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ρ : Cusp K (Fin m)) (lN : Measure (ArchUnipotent K m)) (ν : Measure (ArchimedeanGL₃ K m)),
  0 < m → ρ.Unitary → TotallyRealFunctoriality.TpA ρ → lN.IsHaarMeasure → ν.IsHaarMeasure → ∃ e l k w c, IsDiscreteSeriesBlockData k ∧ EntireWhittakerFamily₂ lN ν e l k w ∧
    (∀ i, (∀ v, ((cn k c).1 v i).re = 0) ∧ ∀ v, (c.2 v i).re = 0) ∧
    (∀ v (i j : Fin m), 0 < k v i → j.val = i.val + 1 → (e v i + e v j + k v i + 1) % 2 = 0) ∧
    Ind ρ e (bp k c).1 l c.2 ∧ w (bp k c) ≠ 0 ∧ Fac false ρ (w (bp k c))
def Conv : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (νs : Measure (ArchimedeanGL₃ K n)), IsSec νs →
  (∀ c c' (σ : ℝ), Str 0 ⊤ σ c c' → ∃ N : ℕ, Integrable
    (fun h => phI c (archimedeanEmbedding n.le_succ h) / simpleRootProduct (archimedeanEmbedding n.le_succ h) ^ N * phI c' h * adI h ^ (σ - 1 / 2)) νs) ∧
  (∀ r : ℕ, ∃ x : ℝ, ∀ σ, x < σ → ∃ N : ℕ, ∀ H : ArchimedeanGL₃ K n → ℝ, Measurable H → (∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g) →
    (∀ g, 0 ≤ H g ∧ H g * simpleRootProduct (archimedeanEmbedding n.le_succ g) ^ N ≤ ht g ^ r) → Integrable (fun h => H h * adI h ^ σ) νs) ∧
  ∀ (m : ℕ) (c : Par K m) g, phI c (ArchimedeanAntidiagonal K m * tI g) = phI (fun w i => -c.1 w i.rev, fun w i => -c.2 w i.rev) g ∧
    simpleRootProduct (ArchimedeanAntidiagonal K m * tI g) = simpleRootProduct g
def Link : Prop := ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] (U V : Set X) (x : ℝ)
  (A B : ℂ → X → ℂ), IsOpen U → Convex ℝ U → IsOpen V → V.Nonempty → V ⊆ U →
  (∀ p ∈ U, DifferentiableOn ℂ (A · p) {s | x < s.re} ∧ DifferentiableOn ℂ (B · p) {s | s.re < -x}) →
  (∀ s : ℂ, (x < s.re → DifferentiableOn ℂ (A s) U) ∧ (s.re < -x → DifferentiableOn ℂ (B s) U)) →
  (∀ a b : ℝ, x < a → ∀ p₀ ∈ U, ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖A s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B (-s) p‖ ≤ C * Real.exp (C * |s.im|)) →
  (∀ p ∈ V, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s : ℂ, (x < s.re → G s = A s p) ∧ (s.re < -x → G s = B s p)) ∧
    ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2)) →
  ∀ p ∈ U, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ s : ℂ, (x < s.re → G s = A s p) ∧ (s.re < -x → G s = B s p)) ∧
    ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ b → ‖G s‖ ≤ C * Real.exp (C * s.im ^ 2)
def BlockParameterLFactors : Prop := ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) e l k e' l' k', IsDiscreteSeriesBlockData k → IsDiscreteSeriesBlockData k' →
  (∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  (∀ w (i j : Fin n), 0 < k' w i → j.val = i.val + 1 → (e' w i + e' w j + k' w i + 1) % 2 = 0) →
  ∃ iL iL' : ℂ → Par K m × Par K n → ℂ, (∀ s, Differentiable ℂ (iL s) ∧ Differentiable ℂ (iL' s)) ∧
    (∀ R : ℝ, ∃ C : ℝ, ∀ s p, |s.re| ≤ R → ‖p‖ ≤ R → ‖iL s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s p‖ ≤ C * Real.exp (C * |s.im|)) ∧
    ∀ p : Par K m × Par K n, Differentiable ℂ (iL · p) ∧ Differentiable ℂ (iL' · p) ∧
      (∀ s, Str 0 ⊤ s (cn k p.1) (cn k' p.2) → iL s p ≠ 0) ∧ (∀ s, Str ⊥ 1 s (cn k p.1) (cn k' p.2) → iL' s p ≠ 0) ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => iL s p / iL' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) ∧
      (∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖(iL s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖(iL' s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|)) ∧
      ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖iL s p / iL' s p‖ ≤ C * |s.im| ^ N ∧ ‖iL' s p / iL s p‖ ≤ C * |s.im| ^ N
def BlockParameterFunctionalEquation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) e l (k : RP K → Fin (n + 1) → ℕ) (c : Par K (n + 1)) (α : ℝ)
  (ω : Hecke K), 0 < n → UHe ω → IsDiscreteSeriesBlockData k → (∀ w (i j : Fin (n + 1)), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  (∀ i, (∀ w, |((cn k c).1 w i).re| ≤ α) ∧ ∀ w, |(c.2 w i).re| ≤ α) → α < 1 / 2 →
  (∀ z : IdeleGroup₃ K, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp k c) z) → ∃ 𝒲, TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp K (Fin n)), ρ.Unitary → TotallyRealFunctoriality.TpA ρ → ∃ e' u' l' z' g, Ind ρ e' u' l' z' ∧
    BaseChangeAndInduction.MeromorphicEq g (TateGammaProduct e l (bp k c) e' l' (u', z')) ∧ TotallyRealFunctoriality.ArchFE 𝒲 ρ α g
def ComplexArchimedeanFactorCodiscrete : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (l : CP k → Fin (n + 1) → ℤ)
  (z : CP k → Fin (n + 1) → ℂ) (α : ℝ) (ω : Hecke k), 0 < n → UHe ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.co w x : ℂ) = chC (∑ i, l w i) (∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TotallyRealFunctoriality.TpA ρ → Ind ρ e' u' l' z' → ∃ g, TotallyRealFunctoriality.ArchFE 𝒲 ρ α g ∧
    BaseChangeAndInduction.MeromorphicEq g fun s => c * ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (z w i + z' w j) s
def RealArchimedeanFactorCodiscrete : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyReal k] (m n : ℕ) (l : RP k → Fin m → ℤ) (z : RP k → Fin m → ℂ)
  (α : ℝ) (ω : Hecke k), 0 < n → n + 1 = 2 * m → UHe ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.re w x : ℂ) = chR (∑ i, ((l w i).natAbs + 1)) (2 * ∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TotallyRealFunctoriality.TpA ρ → Ind ρ e' u' l' z' → ∃ g, TotallyRealFunctoriality.ArchFE 𝒲 ρ α g ∧
    BaseChangeAndInduction.MeromorphicEq g fun s => c * ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i) (z w i + u' w j) s
def SectionKernelFamilyOfJacquet : Prop := KirillovOperatorKernel → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → JacquetGindikinKarpelevichOpenCone → IteratedJacquetIntegralBlockCone → NzB → SectionKernelFamily₂
def TemperedCuspFormFamilyOfJacquet : Prop := KirillovOperatorKernel → CuspFunctionWhittakerInjectivity → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → JacquetGindikinKarpelevichOpenCone → IteratedJacquetIntegralBlockCone → TemperedCuspFormFamily
def BlockFunctionalEquationOfFamilies : Prop := FEs → SectionKernelFamily₂ → TemperedCuspFormFamily → Conv → Link → BlockParameterLFactors → BlockParameterFunctionalEquation
def ArchimedeanFactorsOfBlockEquation : Prop := BlockParameterFunctionalEquation → RankinSelbergTheory.GodementJacquetGammaFactor → RealArchimedeanFactorCodiscrete ∧ ComplexArchimedeanFactorCodiscrete
end ArchimedeanWhittakerTheory.R
