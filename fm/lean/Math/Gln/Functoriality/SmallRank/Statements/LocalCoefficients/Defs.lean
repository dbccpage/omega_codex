import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.TwistedGeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.EventuallyConstantIntegrals
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open MeasureTheory Topology Set
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficientsStatement
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset LocalFactorsTheory
structure Par (G H : Type) [Group G] [Group H] where
  ι : H →* G
  N : Subgroup G
  OppositeUnipotent : Subgroup G
  K : Subgroup G
section defs
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]
def Par.P (D : Par G H) : Subgroup G := D.ι.range ⊔ D.N
def Par.opp (D : Par G H) : Par G H := ⟨D.ι, D.OppositeUnipotent, D.N, D.K⟩
structure Par.Ok (D : Par G H) : Prop where
  emb : IsClosedEmbedding D.ι
  cN : IsClosed (D.N : Set G)
  cNb : IsClosed (D.OppositeUnipotent : Set G)
  nN : ∀ h, ∀ u ∈ D.N, D.ι h * u * (D.ι h)⁻¹ ∈ D.N
  nNb : ∀ h, ∀ u ∈ D.OppositeUnipotent, D.ι h * u * (D.ι h)⁻¹ ∈ D.OppositeUnipotent
  bN : Big D.N
  bNb : Big D.OppositeUnipotent
  cP : IsClosed (D.P : Set G)
  cPb : IsClosed (D.opp.P : Set G)
  op : IsOpenEmbedding fun p : H × D.N × D.OppositeUnipotent => D.ι p.1 * p.2.1.1 * p.2.2.1
  oK : IsOpen (D.K : Set G)
  cK : IsCompact (D.K : Set G)
  iw : ∀ g, ∃ p ∈ D.P, ∃ k ∈ D.K, g = p * k
  padic_group_auxiliary_property : ∀ g, ∃ p ∈ D.opp.P, ∃ k ∈ D.K, g = p * k
  lev : ∀ h, ∀ u ∈ D.N, D.ι h * u ∈ D.K → D.ι h ∈ D.K
  level_mem_of_mul_opposite : ∀ h, ∀ u ∈ D.OppositeUnipotent, D.ι h * u ∈ D.K → D.ι h ∈ D.K
  sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s
def Chr (U : Subgroup G) (κ : G → ℂ) : Prop := (∀ a ∈ U, ∀ b ∈ U, κ (a * b) = κ a * κ b) ∧
  ∃ J : Subgroup G, IsOpen (J : Set G) ∧ ∀ a ∈ U, a ∈ J → κ a = 1
structure OpenCellData (D : Par G H) (U : Subgroup G) (κ : G → ℂ) (UH : Subgroup H) (κH : H → ℂ) (x : G) : Prop where
  cU : IsClosed (U : Set G)
  bU : Big U
  chr : Chr U κ
  dec : ∀ u, u ∈ U ↔ ∃ h ∈ UH, ∃ n ∈ D.OppositeUnipotent, x * u * x⁻¹ = D.ι h * n
  cmp : ∀ h ∈ UH, κ (x⁻¹ * D.ι h * x) = κH h
  cell₃ : ∃ (N : ℕ) (w : Fin N → G) (j0 : Fin N), WhittakerFunctionals.Cells D.P U w ∧ w j0 = x ∧
    ∀ j ≠ j0, ∃ r ∈ U, w j * r * (w j)⁻¹ ∈ D.N ∧ κ r ≠ 1
def IsUnramifiedCharTrivialOn (D : Par G H) (UH : Subgroup H) (χ : H → ℂ) : Prop := (∀ a b, χ (a * b) = χ a * χ b) ∧
  (∀ a, D.ι a ∈ D.K → χ a = 1) ∧ ∀ a ∈ UH, χ a = 1
def Chi (D : Par G H) (UH : Subgroup H) (q : ℝ) (χ : ℂ → H → ℂ) : Prop :=
  (∀ s, IsUnramifiedCharTrivialOn D UH (χ s)) ∧ ∀ h, IsLaurentPolynomialInPower q fun s => χ s h
def YEq (UH : Subgroup H) (κH : H → ℂ) (Y : Submodule ℂ (H → ℂ)) : Prop := IsRightInvariantSpace Y ∧ (∀ W ∈ Y, FSmooth W) ∧
  ∀ W ∈ Y, ∀ u ∈ UH, ∀ h, κH u * W (u * h) = W h
def Adm (Y : Submodule ℂ (H → ℂ)) : Prop := ∀ J : Subgroup H, IsOpen (J : Set H) →
  ∃ V : Submodule ℂ (H → ℂ), FiniteDimensional ℂ V ∧ ∀ W ∈ Y, (∀ j ∈ J, rt j W = W) → W ∈ V
def Eqv (U : Subgroup G) (κ : G → ℂ) (I : Submodule ℂ (G → ℂ)) (Λ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ I, ∀ u ∈ U, κ u * Λ (rt u f) = Λ f
def One (U : Subgroup G) (κ : G → ℂ) (I : Submodule ℂ (G → ℂ)) (Λ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ Λ', Eqv U κ I Λ' → ∃ c : ℂ, ∀ f ∈ I, Λ' f = c * Λ f
def YOk (UH : Subgroup H) (κH : H → ℂ) (Y : Submodule ℂ (H → ℂ)) : Prop :=
  YEq UH κH Y ∧ Y ≠ ⊥ ∧ Adm Y ∧ One UH κH Y (LinearMap.proj 1)
def Ind (D : Par G H) (Y : Submodule ℂ (H → ℂ)) (χ : H → ℂ) : Submodule ℂ (G → ℂ) where
  carrier := {f | FSmooth f ∧ (∀ u ∈ D.N, ∀ g, f (u * g) = f g) ∧ ∀ g, ∃ W ∈ Y, ∀ h, f (D.ι h * g) = χ h * W h}
  zero_mem' := ⟨FSmooth.zero, by simp, fun _ => ⟨0, Y.zero_mem, by simp⟩⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun u hu g => by simp [a.2.1 u hu, b.2.1 u hu], fun g =>
    let ⟨W, h, e⟩ := a.2.2 g; let ⟨W', h', e'⟩ := b.2.2 g
    ⟨W + W', Y.add_mem h h', fun x => by simp [e, e', mul_add]⟩⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, fun u hu g => by simp [a.2.1 u hu], fun g =>
    let ⟨W, h, e⟩ := a.2.2 g
    ⟨c • W, Y.smul_mem c h, fun x => by simp [e, mul_left_comm]⟩⟩
def OpenCellSections (D : Par G H) (I : Submodule ℂ (G → ℂ)) (x : G) : Set (G → ℂ) := {f | f ∈ I ∧ ∃ C, IsCompact C ∧
  C ⊆ (D.OppositeUnipotent : Set G) ∧ ∀ g, f g ≠ 0 → ∃ p ∈ D.P, ∃ c ∈ C, g = p * c * x}
def cvS (S : Subgroup G) (I : Submodule ℂ (G → ℂ)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {x | ∃ u ∈ S, ∃ f ∈ I, x = rt u f - f}
def ClosedCell₂ (D : Par G H) : Set G := {g | ∀ n ∈ D.OppositeUnipotent, g * n * g⁻¹ ∈ D.N}
def Geo (D : Par G H) (I : Submodule ℂ (G → ℂ)) : Prop := ∀ f ∈ I, (∀ g ∈ ClosedCell₂ D, f g = 0) →
  f ∈ Submodule.span ℂ (OpenCellSections D I 1) ⊔ cvS D.OppositeUnipotent I
def Fam (q : ℝ) (I : ℂ → Submodule ℂ (G → ℂ)) (f : ℂ → G → ℂ) : Prop := (∀ s, f s ∈ I s) ∧
  IsOpen {h | ∀ s, rt h (f s) = f s} ∧ ∀ g, IsLaurentPolynomialInPower q fun s => f s g
def Reg (U : Subgroup G) (κ : G → ℂ) (q : ℝ) (I : ℂ → Submodule ℂ (G → ℂ)) (Λ : ℂ → (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ s, Eqv U κ (I s) (Λ s)) ∧ (∀ s, ∃ f ∈ I s, Λ s f ≠ 0) ∧ ∀ f, Fam q I f → IsLaurentPolynomialInPower q fun s => Λ s (f s)
def Uni (U : Subgroup G) (κ : G → ℂ) (q : ℝ) (I : ℂ → Submodule ℂ (G → ℂ)) : Prop := ∀ Λ Λ', Reg U κ q I Λ →
  Reg U κ q I Λ' → ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ ∀ s, ∀ f ∈ I s, Λ' s f = c * (q : ℂ) ^ (k * s) * Λ s f
def Kap (U : Subgroup G) (κ : G → ℂ) (q : ℝ) (I I' : ℂ → Submodule ℂ (G → ℂ)) (A : (G → ℂ) → G → ℂ)
    (k : ℂ → ℂ) : Prop := ∃ Λ Λ', Reg U κ q I Λ ∧ Reg U κ q I' Λ' ∧ ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
  ∀ f ∈ I s, A f ∈ I' s ∧ Λ' s (A f) = k s * Λ s f
def Rat (q : ℝ) (I I' : ℂ → Submodule ℂ (G → ℂ)) (A : (G → ℂ) → G → ℂ) (p : ℂ → ℂ) : Prop := ∃ x₀ : ℝ,
  ∀ f, Fam q I f → ∃ f', Fam q I' f' ∧ ∀ s : ℂ, x₀ < s.re → f' s = p s • A (f s)
def IsIntertwiner₂ (I I' : Submodule ℂ (G → ℂ)) (A : (G → ℂ) →ₗ[ℂ] (G → ℂ)) : Prop :=
  ∀ f ∈ I, A f ∈ I' ∧ ∀ g, A (rt g f) = rt g (A f)
def Fac (S S₁ S₂ : Subgroup G) : Prop := IsClosedEmbedding (fun p : S₁ × S₂ => p.1.1 * p.2.1) ∧
  range (fun p : S₁ × S₂ => p.1.1 * p.2.1) = S
def tensorFunctionSpace {H₁ H₂ : Type} (Y₁ : Submodule ℂ (H₁ → ℂ)) (Y₂ : Submodule ℂ (H₂ → ℂ)) : Submodule ℂ (H₁ × H₂ → ℂ) :=
  Submodule.span ℂ {W | ∃ W₁ ∈ Y₁, ∃ W₂ ∈ Y₂, W = fun p => W₁ p.1 * W₂ p.2}
def InductionInStages₃ {G₁ H₁ H₂ : Type} [Group G₁] [Group H₁] [Group H₂] (D : Par G (H₁ × H₂)) (DQ : Par G (G₁ × H₂))
    (D₁ : Par G₁ H₁) : Prop := (∀ h₁ h₂, D.ι (h₁, h₂) = DQ.ι (D₁.ι h₁, h₂)) ∧
  ∀ u, u ∈ D.N ↔ ∃ n ∈ D₁.N, ∃ n' ∈ DQ.N, u = DQ.ι (n, 1) * n'
def InWhittakerModel (U : Subgroup G) (κ : G → ℂ) (I 𝒲 : Submodule ℂ (G → ℂ)) : Prop :=
  ∃ Λ, Eqv U κ I Λ ∧ ∀ W ∈ 𝒲, ∃ φ ∈ I, W = fun g => Λ (rt g φ)
def Op {S : Type} [MeasurableSpace S] (j : S → G) (μ : Measure S) (f : G → ℂ) (g : G) : ℂ := ∫ n, f (j n * g) ∂μ
def Cv {S : Type} [MeasurableSpace S] (j : S → G) (μ : Measure S) (I I' : ℂ → Submodule ℂ (G → ℂ)) : Prop :=
  ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ f ∈ I s, (∀ g, Integrable (fun n => f (j n * g)) μ) ∧ Op j μ f ∈ I' s
variable [MeasurableSpace G]
def Mod (S : Subgroup G) (μ : Measure S) (t : G) (c : ℂ) : Prop :=
  ∀ φ : G → ℂ, ∫ n : S, φ (t⁻¹ * n.1 * t) ∂μ = c * ∫ n : S, φ n.1 ∂μ
def JacquetWhittakerFunctional (D : Par G H) (U : Subgroup G) (κ : G → ℂ) (x : G) (μ : Measure D.OppositeUnipotent) (I : Submodule ℂ (G → ℂ))
    (Λ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  Eqv U κ I Λ ∧ ∀ f ∈ OpenCellSections D I x, Λ f = ∫ n : D.OppositeUnipotent, f (n.1 * x) * κ (x⁻¹ * n.1 * x) ∂μ
def IsIntertwiningContinuation (D : Par G H) (μ : Measure D.OppositeUnipotent) (q : ℝ) (I I' : ℂ → Submodule ℂ (G → ℂ))
    (At : ℂ → (G → ℂ) →ₗ[ℂ] (G → ℂ)) (p : ℂ → ℂ) : Prop := (∀ s, IsIntertwiner₂ (I s) (I' s) (At s)) ∧
  (∀ f, Fam q I f → Fam q I' fun s => At s (f s)) ∧
  (∀ s, ∀ f ∈ OpenCellSections D (I s) 1, At s f 1 = p s * ∫ n : D.OppositeUnipotent, f n.1 ∂μ) ∧
  ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ f ∈ I s, At s f = p s • Op Subtype.val μ f
end defs
end LocalCoefficientsStatement
end
end
section
open MeasureTheory Topology Set
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficientsStatement
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset LocalFactorsTheory
def OkA : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H), D.Ok → D.opp.Ok ∧ ∀ U κ UH κH x, OpenCellData D U κ UH κH x →
  (∀ z u, (∀ h, z * h = h * z) → u ∈ U → OpenCellData D U κ UH κH (D.ι z * x * u)) ∧
  ∀ (D' : Par G H) g, (∀ h, D'.ι h = g * D.ι h * g⁻¹) → (∀ u, u ∈ D.N ↔ g * u * g⁻¹ ∈ D'.N) →
    (∀ u, u ∈ D.OppositeUnipotent ↔ g * u * g⁻¹ ∈ D'.OppositeUnipotent) → OpenCellData D' U κ UH κH (g * x)
def WfA : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) U κ UH κH x (μ : Measure D.OppositeUnipotent), D.Ok → OpenCellData D U κ UH κH x → μ.IsHaarMeasure →
  ∃ Λ : (G → ℂ) →ₗ[ℂ] ℂ, (∀ Y χ, YEq UH κH Y → IsUnramifiedCharTrivialOn D UH χ → JacquetWhittakerFunctional D U κ x μ (Ind D Y χ) Λ ∧
    (∀ Λ', JacquetWhittakerFunctional D U κ x μ (Ind D Y χ) Λ' → ∀ f ∈ Ind D Y χ, Λ' f = Λ f) ∧
    (Y ≠ ⊥ → ∃ f ∈ Ind D Y χ, Λ f ≠ 0) ∧ (One UH κH Y (LinearMap.proj 1) → One U κ (Ind D Y χ) Λ)) ∧
  ∀ (q : ℝ) (Y : ℂ → Submodule ℂ (H → ℂ)) (χ : ℂ → H → ℂ) f, 1 < q → (∀ s, YEq UH κH (Y s) ∧ IsUnramifiedCharTrivialOn D UH (χ s)) →
    Fam q (fun s => Ind D (Y s) (χ s)) f → IsLaurentPolynomialInPower q fun s => Λ (f s)
def SectionFamilyExistence : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) UH (Y : Submodule ℂ (H → ℂ)) (q : ℝ) χ, D.Ok → 1 < q → IsRightInvariantSpace Y → (∀ W ∈ Y, FSmooth W) →
  Chi D UH q χ → (∀ s₀, ∀ f₀ ∈ Ind D Y (χ s₀), ∃ f, Fam q (fun s => Ind D Y (χ s)) f ∧ f s₀ = f₀) ∧
  (∀ s₀ x, ∀ f₀ ∈ OpenCellSections D (Ind D Y (χ s₀)) x, ∃ f, Fam q (fun s => Ind D Y (χ s)) f ∧ f s₀ = f₀ ∧
    ∀ s, f s ∈ OpenCellSections D (Ind D Y (χ s)) x ∧ ∀ n ∈ D.OppositeUnipotent, f s (n * x) = f₀ (n * x)) ∧
  (Y ≠ ⊥ → ∃ f ∈ OpenCellSections D (Ind D Y (χ 0)) 1, f 1 = 1 ∧ ∀ n ∈ D.OppositeUnipotent, f n = 0 ∨ f n = 1) ∧
  (Adm Y → (∀ s, Adm (Ind D Y (χ s))) ∧
    (∀ (f : ℂ → G → ℂ) (x₀ : ℝ), (∀ g, IsLaurentPolynomialInPower q fun s => f s g) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧ ∀ s : ℂ, x₀ < s.re → ∀ j ∈ J, rt j (f s) = f s) →
      (∀ s : ℂ, x₀ < s.re → f s ∈ Ind D Y (χ s)) → Fam q (fun s => Ind D Y (χ s)) f) ∧
    ∀ f s₀, Fam q (fun s => Ind D Y (χ s)) f → f s₀ = 0 →
      ∃ g, Fam q (fun s => Ind D Y (χ s)) g ∧ ∀ s, f s = ((q : ℂ) ^ s - (q : ℂ) ^ s₀) • g s)
def JacquetFunctionalRegularFamily : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) U κ UH κH x (μ : Measure D.OppositeUnipotent) Y (q : ℝ) χ, D.Ok → OpenCellData D U κ UH κH x → μ.IsHaarMeasure → 1 < q →
  YOk UH κH Y → Chi D UH q χ → (∀ Λ : ℂ → (G → ℂ) →ₗ[ℂ] ℂ, (∀ s, JacquetWhittakerFunctional D U κ x μ (Ind D Y (χ s)) (Λ s)) →
    Reg U κ q (fun s => Ind D Y (χ s)) Λ) ∧ (∃ Λ, Reg U κ q (fun s => Ind D Y (χ s)) Λ) ∧
  Uni U κ q (fun s => Ind D Y (χ s)) ∧
  ∀ Λ, Reg U κ q (fun s => Ind D Y (χ s)) Λ → ∀ s, One U κ (Ind D Y (χ s)) (Λ s)
def LocalCoefficientFormalProperties : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (κ : G → ℂ) (q : ℝ) (I I' I'' : ℂ → Submodule ℂ (G → ℂ)) A B k k', 1 < q →
  (∀ (c : ℂ) (j : ℤ) (x₀ : ℝ) A' k', c ≠ 0 → (∀ s : ℂ, x₀ < s.re → k' s = c * (q : ℂ) ^ (j * s) * k s) →
    (∀ s : ℂ, x₀ < s.re → ∀ f ∈ I s, A' f = A f) → Kap U κ q I I' A k → Kap U κ q I I' A' k') ∧
  (∀ c : ℂ, c ≠ 0 → (Kap U κ q I I' A k → Kap U κ q I I' (fun f => c • A f) k) ∧
    (Rat q I I' A k → Rat q I I' (fun f => c • A f) k)) ∧
  (Uni U κ q I' → Kap U κ q I I' A k → Kap U κ q I' I'' B k' → Kap U κ q I I'' (fun f => B (A f)) (k * k')) ∧
  (Uni U κ q I → Uni U κ q I' → Kap U κ q I I' A k → Kap U κ q I I' A k' → ∃ (c : ℂ) (j : ℤ) (x₀ : ℝ), c ≠ 0 ∧
    ∀ s : ℂ, x₀ < s.re → k' s = c * (q : ℂ) ^ (j * s) * k s) ∧
  ((∀ (c : ℂ) f, B (c • f) = c • B f) → Rat q I I' A k → Rat q I' I'' B k' → Rat q I I'' (fun f => B (A f)) (k * k'))
def TensorSpaceProperties : Prop := ∀ (H₁ H₂ : Type) [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (U₁ : Subgroup H₁) (U₂ : Subgroup H₂) κ₁ κ₂ Y₁ Y₂, YOk U₁ κ₁ Y₁ → YOk U₂ κ₂ Y₂ →
  YOk (U₁.prod U₂) (fun p => κ₁ p.1 * κ₂ p.2) (tensorFunctionSpace Y₁ Y₂)
def IntertwiningIntegralMemInduced : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D D' : Par G H) (S : Subgroup G) (μ : Measure S) (Y : Submodule ℂ (H → ℂ)) (χ δ : H → ℂ) UH, D.Ok → D'.Ok →
  D'.ι = D.ι → μ.IsHaarMeasure → Fac D'.N (D'.N ⊓ D.N) S → (∀ h, ∀ u ∈ S, D.ι h * u * (D.ι h)⁻¹ ∈ S) →
  (∀ h, Mod S μ (D.ι h) (δ h)) → IsRightInvariantSpace Y → (∀ W ∈ Y, FSmooth W) → Adm Y → IsUnramifiedCharTrivialOn D UH χ →
  (∀ f ∈ Ind D Y χ, ∀ g, Integrable (fun n : S => f (n.1 * g)) μ) →
  ∀ f ∈ Ind D Y χ, Op Subtype.val μ f ∈ Ind D' Y (δ * χ)
def FubiniIntertwiningIntegralFactorisation : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (S S₁ S₂ : Subgroup G) (μ : Measure S) (μ₁ : Measure S₁) (μ₂ : Measure S₂), Big S → Fac S S₁ S₂ →
  μ.IsHaarMeasure → μ₁.IsHaarMeasure → μ₂.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧ ∀ f : G → ℂ, FSmooth f →
    (∀ g, Integrable (fun n : S => f (n.1 * g)) μ) →
    Op Subtype.val μ f = (c : ℂ) • Op Subtype.val μ₂ (Op Subtype.val μ₁ f)
def RkA : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) (μ : Measure D.OppositeUnipotent) (Y : Submodule ℂ (H → ℂ)) UH (q : ℝ) (χ : ℂ → H → ℂ) (δ : H → ℂ) (z : H) (ω : ℂ)
  (b : ℂ → ℂ), D.Ok → μ.IsHaarMeasure → 1 < q → IsRightInvariantSpace Y → (∀ W ∈ Y, FSmooth W) → Chi D UH q χ →
  (∀ h, Mod D.OppositeUnipotent μ (D.ι h) (δ h)) → (∀ h, z * h = h * z) → (∀ W ∈ Y, rt z W = ω • W) → IsLaurentPolynomialInPower q b →
  (∀ s, ∀ f ∈ Ind D Y (χ s), ∀ g ∈ ClosedCell₂ D, f (g * D.ι z) = b s * f g) → (∀ s, Geo D (Ind D Y (χ s))) →
  Cv (Subtype.val : D.OppositeUnipotent → G) μ (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (δ * χ s)) →
  ∃ At, IsIntertwiningContinuation D μ q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (δ * χ s)) At fun s => δ z * χ s z * ω - b s
def CtA : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) (μ : Measure D.OppositeUnipotent) (Y : Submodule ℂ (H → ℂ)) UH (q : ℝ) (χ χ' : ℂ → H → ℂ) (p : ℂ → ℂ),
  D.Ok → μ.IsHaarMeasure → 1 < q → IsRightInvariantSpace Y → (∀ W ∈ Y, FSmooth W) → Adm Y → Chi D UH q χ → Chi D.opp UH q χ' →
  IsLaurentPolynomialInPower q p → Rat q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (χ' s)) (Op Subtype.val μ) p →
  ∃ At, IsIntertwiningContinuation D μ q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (χ' s)) At p
def IntertwiningLeadingTermOrder : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : Par G H) U κ UH κH x x' (μ : Measure D.OppositeUnipotent) Y (q : ℝ) (χ χ' : ℂ → H → ℂ) At (p : ℂ → ℂ), D.Ok →
  OpenCellData D U κ UH κH x → OpenCellData D.opp U κ UH κH x' → μ.IsHaarMeasure → 1 < q → YOk UH κH Y → Chi D UH q χ →
  Chi D.opp UH q χ' → IsLaurentPolynomialInPower q p → p ≠ 0 →
  IsIntertwiningContinuation D μ q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (χ' s)) At p →
  Rat q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (χ' s)) (Op Subtype.val μ) p ∧ ∃ kt, IsLaurentPolynomialInPower q kt ∧
  Kap U κ q (fun s => Ind D Y (χ s)) (fun s => Ind D.opp Y (χ' s)) (Op Subtype.val μ) (kt / p) ∧
  ∀ s₀, ∃ (e : ℕ) (A₀ : (G → ℂ) →ₗ[ℂ] (G → ℂ)), IsIntertwiner₂ (Ind D Y (χ s₀)) (Ind D.opp Y (χ' s₀)) A₀ ∧
    (∃ f ∈ Ind D Y (χ s₀), A₀ f ≠ 0) ∧ e ≤ analyticOrderAt p s₀ ∧ e ≤ analyticOrderAt kt s₀ ∧
    (e = analyticOrderAt kt s₀ ↔ ∃ Λ', Eqv U κ (Ind D.opp Y (χ' s₀)) Λ' ∧ ∃ f ∈ Ind D Y (χ s₀), Λ' (A₀ f) ≠ 0) ∧
    (e = analyticOrderAt p s₀ ↔ ∃ f ∈ OpenCellSections D (Ind D Y (χ s₀)) 1, A₀ f 1 ≠ 0)
def LeviFactorOperator : Prop := ∀ (G G₁ H₁ H₂ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁] [LocallyCompactSpace G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (D D' : Par G (H₁ × H₂)) (DQ : Par G (G₁ × H₂)) (D₁ D₁' : Par G₁ H₁) U κ U₁ κ₁ V₁ κV (V₂ : Subgroup H₂) κ₂ y x₁ x₁'
  Y₁ Y₂ (q : ℝ) (χ₁ χ₁' : ℂ → H₁ → ℂ) (χ₂ : ℂ → H₂ → ℂ) (S : Subgroup G₁) (μ : Measure S) (k : ℂ → ℂ),
  D.Ok → D'.Ok → DQ.Ok → D₁.Ok → D₁'.Ok → InductionInStages₃ D DQ D₁ → InductionInStages₃ D' DQ D₁' → 1 < q → μ.IsHaarMeasure →
  OpenCellData DQ U κ (U₁.prod V₂) (fun p => κ₁ p.1 * κ₂ p.2) y → OpenCellData D₁ U₁ κ₁ V₁ κV x₁ → OpenCellData D₁' U₁ κ₁ V₁ κV x₁' →
  YOk V₁ κV Y₁ → YOk V₂ κ₂ Y₂ → Chi D₁ V₁ q χ₁ → Chi D₁' V₁ q χ₁' → Chi DQ (U₁.prod V₂) q (fun s p => χ₂ s p.2) →
  Chi D (V₁.prod V₂) q (fun s p => χ₁ s p.1 * χ₂ s p.2) → Chi D' (V₁.prod V₂) q (fun s p => χ₁' s p.1 * χ₂ s p.2) →
  Cv (fun n : S => DQ.ι (n.1, 1)) μ (fun s => Ind D (tensorFunctionSpace Y₁ Y₂) fun p => χ₁ s p.1 * χ₂ s p.2)
    (fun s => Ind D' (tensorFunctionSpace Y₁ Y₂) fun p => χ₁' s p.1 * χ₂ s p.2) →
  (Kap U₁ κ₁ q (fun s => Ind D₁ Y₁ (χ₁ s)) (fun s => Ind D₁' Y₁ (χ₁' s)) (Op Subtype.val μ) k →
    Kap U κ q (fun s => Ind D (tensorFunctionSpace Y₁ Y₂) fun p => χ₁ s p.1 * χ₂ s p.2)
      (fun s => Ind D' (tensorFunctionSpace Y₁ Y₂) fun p => χ₁' s p.1 * χ₂ s p.2) (Op (fun n : S => DQ.ι (n.1, 1)) μ) k) ∧
  (Rat q (fun s => Ind D₁ Y₁ (χ₁ s)) (fun s => Ind D₁' Y₁ (χ₁' s)) (Op Subtype.val μ) k →
    Rat q (fun s => Ind D (tensorFunctionSpace Y₁ Y₂) fun p => χ₁ s p.1 * χ₂ s p.2)
      (fun s => Ind D' (tensorFunctionSpace Y₁ Y₂) fun p => χ₁' s p.1 * χ₂ s p.2) (Op (fun n : S => DQ.ι (n.1, 1)) μ) k)
def InducingDataTransfer : Prop := ∀ (G G₁ H₁ H₂ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁] [LocallyCompactSpace G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (D D' : Par G (H₁ × H₂)) (DQ : Par G (G₁ × H₂)) (D₁ : Par G₁ H₁) U κ U₁ κ₁ V₁ κV (V₂ : Subgroup H₂) κ₂ y y'
  Y₁ Y₂ 𝒲 (q : ℝ) (χ₁ : H₁ → ℂ) (χ : ℂ → G₁ × H₂ → ℂ) (δ : G₁ × H₂ → ℂ) (μ : Measure DQ.OppositeUnipotent) (k : ℂ → ℂ),
  D.Ok → D'.Ok → DQ.Ok → D₁.Ok → InductionInStages₃ D DQ D₁ → InductionInStages₃ D' DQ.opp D₁ → 1 < q → μ.IsHaarMeasure →
  OpenCellData DQ U κ (U₁.prod V₂) (fun p => κ₁ p.1 * κ₂ p.2) y → OpenCellData DQ.opp U κ (U₁.prod V₂) (fun p => κ₁ p.1 * κ₂ p.2) y' →
  YOk V₁ κV Y₁ → YOk V₂ κ₂ Y₂ → YOk U₁ κ₁ 𝒲 → IsUnramifiedCharTrivialOn D₁ V₁ χ₁ → InWhittakerModel U₁ κ₁ (Ind D₁ Y₁ χ₁) 𝒲 →
  Chi DQ (U₁.prod V₂) q χ → Chi DQ.opp (U₁.prod V₂) q (fun s => δ * χ s) → (∀ l, Mod DQ.OppositeUnipotent μ (DQ.ι l) (δ l)) →
  (∀ n ∈ D₁.N, δ (n, 1) = 1 ∧ ∀ s, χ s (n, 1) = 1) →
  let I := fun s => Ind D (tensorFunctionSpace Y₁ Y₂) fun p => χ₁ p.1 * χ s (D₁.ι p.1, p.2)
  let I' := fun s => Ind D' (tensorFunctionSpace Y₁ Y₂) fun p => χ₁ p.1 * (δ * χ s) (D₁.ι p.1, p.2)
  let J := fun s => Ind DQ (tensorFunctionSpace 𝒲 Y₂) (χ s)
  let J' := fun s => Ind DQ.opp (tensorFunctionSpace 𝒲 Y₂) (δ * χ s)
  Uni U κ q I → Uni U κ q I' → Cv (Subtype.val : DQ.OppositeUnipotent → G) μ I I' → Cv (Subtype.val : DQ.OppositeUnipotent → G) μ J J' →
  (Kap U κ q I I' (Op Subtype.val μ) k → Kap U κ q J J' (Op Subtype.val μ) k) ∧
  (Rat q I I' (Op Subtype.val μ) k → Rat q J J' (Op Subtype.val μ) k)
structure Abs : Prop where
  ok : OkA
  wf : WfA
  fam : SectionFamilyExistence
  reg : JacquetFunctionalRegularFamily
  kap : LocalCoefficientFormalProperties
  ten : TensorSpaceProperties
  mem : IntertwiningIntegralMemInduced
  intertwiningFactorisationFubini : FubiniIntertwiningIntegralFactorisation
  rk : RkA
  ct : CtA
  ord : IntertwiningLeadingTermOrder
  sa : LeviFactorOperator
  sb : InducingDataTransfer
end LocalCoefficientsStatement
end
end
section
open Topology Set Filter Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficientsStatement.LocalCoefficientFormulas
open LocalFactorsTheory
variable {q : ℝ} {f g : ℂ → ℂ}
theorem q_ne (hq : 1 < q) : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
theorem ofReal_cpow_ne_zero_of_one_lt (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, q_ne hq]
theorem norm_ofReal_cpow_of_one_lt (hq : 1 < q) (s : ℂ) : ‖(q : ℂ) ^ s‖ = q ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq) s
theorem l1_const (c : ℂ) : IsLaurentPolynomialInPower q fun _ => c := ⟨C c, 0, by simp⟩
theorem laurent_ofReal_cpow : IsLaurentPolynomialInPower q fun s => (q : ℂ) ^ s := ⟨X, 0, by simp⟩
theorem l1_add (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s + g s := by
  obtain ⟨P, N, h⟩ := a; obtain ⟨Q, M, k⟩ := b
  refine ⟨P * X ^ M + Q * X ^ N, N + M, fun s => ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, ← h, ← k]; ring
theorem l1_mul (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s * g s := by
  obtain ⟨P, N, h⟩ := a; obtain ⟨Q, M, k⟩ := b
  refine ⟨P * Q, N + M, fun s => ?_⟩
  simp only [eval_mul, ← h, ← k]; ring
theorem l1_sub (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s - g s := by
  simpa [sub_eq_add_neg] using l1_add a (l1_mul (l1_const (-1)) b)
theorem l1_pow (a : IsLaurentPolynomialInPower q f) (n : ℕ) : IsLaurentPolynomialInPower q fun s => f s ^ n := by
  induction n with
  | zero => simpa using l1_const 1
  | succ n h => simpa [pow_succ] using l1_mul h a
theorem l1_sum {ι : Type} (t : Finset ι) {F : ι → ℂ → ℂ} (a : ∀ i, IsLaurentPolynomialInPower q (F i)) :
    IsLaurentPolynomialInPower q fun s => ∑ i ∈ t, F i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using l1_const 0
  | insert i t hi h => simpa [Finset.sum_insert hi] using l1_add (a i) h
theorem l1_mono (hq : 1 < q) (j : ℤ) : IsLaurentPolynomialInPower q fun s => (q : ℂ) ^ (j * s) := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa [Complex.cpow_nat_mul] using l1_pow (laurent_ofReal_cpow (q := q)) n
  · refine ⟨1, n, fun s => ?_⟩
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (q_ne hq)]; simp
def tq (q : ℝ) (s₀ s : ℂ) : ℂ := (q : ℂ) ^ s - (q : ℂ) ^ s₀
theorem laurent_localParameter (s₀ : ℂ) : IsLaurentPolynomialInPower q (tq q s₀) := l1_sub laurent_ofReal_cpow (l1_const _)
theorem tq_self_eq_zero (s : ℂ) : tq q s s = 0 := sub_self _
theorem tq_ne_zero_of_re_lt (hq : 1 < q) {s₀ s : ℂ} (h : s₀.re < s.re) : tq q s₀ s ≠ 0 := fun e => by
  have := congrArg norm (sub_eq_zero.1 e)
  rw [norm_ofReal_cpow_of_one_lt hq, norm_ofReal_cpow_of_one_lt hq] at this
  exact (Real.rpow_lt_rpow_of_exponent_lt hq h).ne' this
theorem differentiable_ofReal_cpow_of_one_lt (hq : 1 < q) : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ s :=
  differentiable_id.const_cpow (Or.inl (q_ne hq))
theorem l1_diff (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) : Differentiable ℂ f := by
  obtain ⟨P, N, h⟩ := a
  have : f = fun s => P.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ N :=
    funext fun s => (eq_div_iff (pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s))).2 (h s)
  rw [this]
  exact (P.differentiable.comp (differentiable_ofReal_cpow_of_one_lt hq)).div ((differentiable_ofReal_cpow_of_one_lt hq).pow N) fun s => pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s)
theorem analyticAt_of_laurent (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (s : ℂ) : AnalyticAt ℂ f s := (l1_diff hq a).analyticAt s
theorem laurent1_eq_of_frequently_eq (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) {z : ℂ} (h : ∃ᶠ s in 𝓝[≠] z, f s = g s) (s) :
    f s = g s :=
  congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun s _ => analyticAt_of_laurent hq a s) (fun s _ => analyticAt_of_laurent hq b s) h) s
theorem l1_ext (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) {x : ℝ} (h : ∀ s : ℂ, x < s.re → f s = g s) (s) :
    f s = g s := by
  refine laurent1_eq_of_frequently_eq hq a b (z := (x + 1 : ℝ)) (Eventually.frequently (nhdsWithin_le_nhds ?_)) s
  exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)) h
theorem l1_vert (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) {z : ℂ} (h : ∀ s : ℂ, s.re = z.re → tq q z s ≠ 0 → f s = 0) (s) :
    f s = 0 := by
  have k : ∀ s, tq q z s * f s = 0 := by
    refine laurent1_eq_of_frequently_eq hq (l1_mul (laurent_localParameter z) a) (l1_const 0) (z := z) ?_
    have T : Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[≠] 0) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine T.frequently (Frequently.of_forall fun t => ?_)
    by_cases e : tq q z (z + t * Complex.I) = 0
    · simp [e]
    · simp [h _ (by simp) e]
  exact l1_ext hq a (l1_const 0) (x := z.re) (fun s hs => (mul_eq_zero.1 (k s)).resolve_left (tq_ne_zero_of_re_lt hq hs)) s
theorem l1_div (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) {z : ℂ} (h : f z = 0) :
    ∃ g, IsLaurentPolynomialInPower q g ∧ ∀ s, f s = tq q z s * g s := by
  obtain ⟨P, N, e⟩ := a
  obtain ⟨Q, rfl⟩ : X - C ((q : ℂ) ^ z) ∣ P := dvd_iff_isRoot.2 (by rw [IsRoot, ← e, h, zero_mul])
  refine ⟨fun s => Q.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ N,
    ⟨Q, N, fun s => div_mul_cancel₀ _ (pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s))⟩, fun s => ?_⟩
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s)), e]; simp [tq]
theorem l1_far (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (h : f ≠ 0) : ∃ x : ℝ, ∀ s : ℂ, x < s.re → f s ≠ 0 := by
  obtain ⟨P, N, e⟩ := a
  have P0 : P ≠ 0 := fun z => h (funext fun s => by simpa [z, ofReal_cpow_ne_zero_of_one_lt hq s] using e s)
  obtain ⟨B, hB⟩ := ((P.roots.toFinset.finite_toSet).image norm).bddAbove
  obtain ⟨x, hx⟩ := ((tendsto_rpow_atTop_of_base_gt_one q hq).eventually_gt_atTop B).exists
  refine ⟨x, fun s hs z => ?_⟩
  have : ‖(q : ℂ) ^ s‖ ≤ B := hB ⟨_, by simp [P0, ← e, z], rfl⟩
  rw [norm_ofReal_cpow_of_one_lt hq] at this
  linarith [Real.rpow_lt_rpow_of_exponent_lt hq hs]
theorem l1_unit (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) (h : ∀ s, f s * g s = 1) {s z : ℂ}
    (r : s.re = z.re) : ‖f s‖ = ‖f z‖ := by
  obtain ⟨P, N, e⟩ := a; obtain ⟨Q, M, k⟩ := b
  have i : P * Q = X ^ (N + M) := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (q : ℂ) ^ (t : ℂ))
      (fun t t' w => ?_) fun t => ?_)
    · have := congrArg norm w
      simp only [norm_ofReal_cpow_of_one_lt hq, Complex.ofReal_re] at this
      exact (Real.rpow_right_inj (zero_lt_one.trans hq) hq.ne').1 this
    · simp only [mem_ofPred_eq, eval_mul, ← e, ← k, eval_pow, eval_X]
      linear_combination ((q : ℂ) ^ (t : ℂ)) ^ (N + M) * h t
  obtain ⟨n, -, u, hu⟩ := (dvd_prime_pow prime_X _).1 (Dvd.intro _ i)
  obtain ⟨c, hc, hc'⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have k : ∀ s : ℂ, ‖f s‖ * (q ^ s.re) ^ N * ‖c‖ = (q ^ s.re) ^ n := fun s => by
    have := congrArg (fun R => ‖eval ((q : ℂ) ^ s) R‖) hu
    simpa [← hc', ← e, norm_ofReal_cpow_of_one_lt hq] using this
  have k1 := k s
  rw [r, ← k z] at k1
  have : (q ^ z.re) ^ N ≠ 0 := pow_ne_zero _ (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _).ne'
  exact mul_right_cancel₀ this (mul_right_cancel₀ (norm_ne_zero_iff.2 hc.ne_zero) k1)
theorem analyticOrderAt_localParameter (hq : 1 < q) (z : ℂ) : analyticOrderAt (tq q z) z = 1 := by
  refine ((differentiable_ofReal_cpow_of_one_lt hq).analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero ?_
  erw [((hasDerivAt_id z).const_cpow (Or.inl (q_ne hq))).deriv]
  have : Complex.log q ≠ 0 := by
    rw [← Complex.ofReal_log (zero_lt_one.trans hq).le]; exact_mod_cast (Real.log_pos hq).ne'
  simp [ofReal_cpow_ne_zero_of_one_lt hq, this]
theorem ord_eq (hq : 1 < q) {p c φ : ℂ → ℂ} {z : ℂ} {e : ℕ} (hp : IsLaurentPolynomialInPower q p) (hc : IsLaurentPolynomialInPower q c)
    (hφ : IsLaurentPolynomialInPower q φ) (h : ∀ s, p s * c s = tq q z s ^ e * φ s) :
    analyticOrderAt p z + analyticOrderAt c z = e + analyticOrderAt φ z := by
  rw [← analyticOrderAt_mul (analyticAt_of_laurent hq hp z) (analyticAt_of_laurent hq hc z), show p * c = tq q z ^ e * φ from funext h,
    analyticOrderAt_mul ((analyticAt_of_laurent hq (laurent_localParameter z) z).pow e) (analyticAt_of_laurent hq hφ z),
    analyticOrderAt_pow (analyticAt_of_laurent hq (laurent_localParameter z) z), analyticOrderAt_localParameter hq]
  simp
theorem ord_ge (hq : 1 < q) {p c φ : ℂ → ℂ} {z : ℂ} {e : ℕ} (hp : IsLaurentPolynomialInPower q p) (hc : IsLaurentPolynomialInPower q c)
    (hφ : IsLaurentPolynomialInPower q φ) (h : ∀ s, p s * c s = tq q z s ^ e * φ s) (c0 : c z ≠ 0) :
    e ≤ analyticOrderAt p z ∧ (e = analyticOrderAt p z → φ z ≠ 0) := by
  have k := ord_eq hq hp hc hφ h
  rw [((analyticAt_of_laurent hq hc z).analyticOrderAt_eq_zero).2 c0, add_zero] at k
  refine ⟨k ▸ le_self_add, fun w => ((analyticAt_of_laurent hq hφ z).analyticOrderAt_eq_zero).1 ?_⟩
  rw [← w] at k
  exact ((ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top e)) (by simpa using k)).symm
theorem ord_le (hq : 1 < q) {p c φ : ℂ → ℂ} {z : ℂ} {e : ℕ} (hp : IsLaurentPolynomialInPower q p) (hc : IsLaurentPolynomialInPower q c)
    (hφ : IsLaurentPolynomialInPower q φ) (h : ∀ s, p s * c s = tq q z s ^ e * φ s) (c0 : φ z ≠ 0) :
    analyticOrderAt p z ≤ e := by
  have k := ord_eq hq hp hc hφ h
  rw [((analyticAt_of_laurent hq hφ z).analyticOrderAt_eq_zero).2 c0, add_zero] at k
  exact k ▸ le_self_add
end LocalCoefficientsStatement.LocalCoefficientFormulas
end
end
