import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.Defs
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety
variable {k : Type} [Field k] {X : Variety k} {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H]

structure Carrier (C : X.Covering Γ) (T : Bool → Cone k) where
  L : Bool → X.G
  generated (i : Bool) : X.Generated (L i)
  Site : Bool → Type
  [fintype (i : Bool) : Fintype (Site i)]
  chart {i : Bool} : Site i → Chart X (T i)
  disjoint (i : Bool) : Pairwise fun c d : Site i => Disjoint (chart c).core (chart d).core
  core_subset {i : Bool} (c : Site i) : (chart c).core ⊆ C.Z
  sheet {i : Bool} : Site i → X.Point → Γ
  move_sheet {i : Bool} (c : Site i) {x y : X.Point} : x ∈ C.Z → x ≤ y → y ∈ (chart c).core → C.move x y * sheet c y = sheet c x
  star {i : Bool} (c : Site i) {x x' y : X.Point} : x ∈ C.Z ∩ lowerClosure (chart c).core → x' ∈ C.Z ∩ lowerClosure (chart c).core → x ≤ y → x' ≤ y →
    (sheet c x)⁻¹ * C.move x y = (sheet c x')⁻¹ * C.move x' y
  pair {i j : Bool} (c : Site i) (d : Site j) : ∃ γ, ∀ x ∈ C.Z ∩ lowerClosure (chart c).core ∩ lowerClosure (chart d).core, (sheet c x)⁻¹ * sheet d x = γ
  a : Bool → ℕ
  a_pos (i : Bool) : 0 < a i
  near {i : Bool} (c : Site i) : (chart c).deg (L i) = 0
  far {i : Bool} (c : Site i) : (chart c).deg (L !i) = a i • (T i).lam
  s : ℝ
  s_pos : 0 < s
  seshadri (i : Bool) (x : X.Point) : (∃ y ∈ C.Z, x ≤ y) → (∀ c : Site i, x ∉ (chart c).core) →
    ∃ b n : ℕ, 0 < b ∧ s * b ≤ n ∧ ∃ f ∈ X.deg (b • L i), f ∉ x.ideal ∧ ∀ c : Site i, (chart c).Vanishes n f

attribute [instance] Carrier.fintype

namespace Carrier
variable {C : X.Covering Γ} {T : Bool → Cone k} (𝒦 : Carrier C T) (x : ∀ i, (T i).EigenvectorSplitting) (ρ : Representation ℂ Γ H)

def cycle {i : Bool} (c : 𝒦.Site i) (f : H) : C.Test ρ :=
  (x i).x.sum fun a n => n • C.gen ρ ((𝒦.chart c).pt ((T i).point a.1)) (ρ (𝒦.sheet c ((𝒦.chart c).pt ((T i).point a.1))) f)

structure Eigenform (ℓ n : ℕ) where
  f (i : Bool) : 𝒦.Site i → H
  ne : f false ≠ 0
  ξ : Bool → C.Test ρ
  ξ_eq (i : Bool) : ξ i = ∑ c, 𝒦.cycle x ρ c (f i c)
  below (i : Bool) : ξ i ∈ C.below ρ (ℓ + 1)
  kills (i : Bool) (u v : ℕ) : u + v = n + 1 → (Test.chern (𝒦.L false) ^ u * Test.chern (𝒦.L true) ^ v : Module.End ℂ (C.Test ρ)) (ξ i) = 0
  b : Bool → ℂ
  meets {i : Bool} (c : 𝒦.Site i) : ∀ y ∈ (T i).probes, C.against ρ ((𝒦.chart c).pt ((T i).point y)) (ξ !i) =
    (b i * (x i).profile y) • ρ (𝒦.sheet c ((𝒦.chart c).pt ((T i).point y))) (f i c)

def bound (n : ℕ) : ℝ := ∏ i, (∑ d ∈ (x i).weights, |(x i).mass d|) * (10 ^ 4 * (1 + 𝒦.a i * (T i).spread / 𝒦.s)) ^ (n + 1)

end Carrier

class Bound : Prop where
  out {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] {X : Variety k}
    [IsDomain X.A] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {C : X.Covering Γ} [C.Smooth] (𝒞 : Colours Ω) [𝒞.Invariant Γ]
    [C.IsLamination 𝒞] [IsSymmetric 𝒞 Γ] {T : Bool → Cone k} (𝒦 : Carrier C T) (x : ∀ i, (T i).EigenvectorSplitting) (z : (T false).Detector) {ℓ n : ℕ} :
    (∀ i, (T i).Dual) → (∀ i, (x i).Positive n) → (x false).profile z.z ≠ 0 → ℓ + ((T false).point z.z).dim ≤ X.dim →
    ∀ u v : ℝ, 𝒦.bound x n ≤ u → u < v → ∃ t ∈ Set.Ioo u v,
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : Representation ℂ Γ H), WeaklyContained 𝒞 ρ →
        ∀ f : 𝒦.Eigenform x ρ ℓ n, f.b false * f.b true ≠ t

end ArthurParameters.Cut
