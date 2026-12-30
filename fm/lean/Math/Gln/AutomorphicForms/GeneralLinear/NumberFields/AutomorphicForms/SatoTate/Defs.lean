import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.ArtinStatement
import Gln.GaussianModel.Corollaries.RepresentationTheorems
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03

open NumberField Filter Matrix ComplexConjugate
open ModelCorollaries.Statement (HasMean CuspFormAnyRank Rep Corresponds Forward)
open FiniteCoverTheory.Statement (satake HasExponents)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.ST

def Scalar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop := ∃ c : ℂ, A = c • 1
def traceNormSq {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : ℂ := U.1.trace * conj U.1.trace
def Irr {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} (ρ : Rep Γ d) : Prop := ModelCorollaries.Statement.IsIrreducible fun u => (ρ u).1

section
variable {J : Type} [Fintype J] (n : J → ℕ)
abbrev MM := ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ
variable {n}
def adj (g : UnitaryGroupProduct₂ n) (X : MM n) : MM n := fun i => (g i).1 * X i * star (g i).1
def Tan (c : ℝ → UnitaryGroupProduct₂ n) (X : MM n) : Prop := c 0 = 1 ∧ ∀ i a b, HasDerivAt (fun t => (c t i).1 a b) (X i a b) 0
def OnePar (γ : ℝ → UnitaryGroupProduct₂ n) : Prop := Continuous γ ∧ ∀ s t, γ (s + t) = γ s * γ t
def FourthMomentsLeUnitary (G : Subgroup (UnitaryGroupProduct₂ n)) : Prop := ∀ i j (m : ℕ), Mean (fun g : G => traceNormSq (g.1 i) * traceNormSq (g.1 j)) m → m ≤ if i = j then 2 else 1
variable (n)
def St_der : Prop := ∀ γ : ℝ → UnitaryGroupProduct₂ n, OnePar γ → ∃ X, Tan γ X ∧ ∀ i, Scalar (X i) → Scalar (γ 1 i).1
def St_lie : Prop := ∀ G : Subgroup (UnitaryGroupProduct₂ n), CompactSpace G → ∃ 𝔤 : Submodule ℝ (MM n), (∀ X ∈ 𝔤, star X = -X ∧ ∀ g ∈ G, adj g X ∈ 𝔤) ∧
  ∀ γ X, OnePar γ → Tan γ X → ((∀ t, γ t ∈ G) → X ∈ 𝔤) ∧ (X ∈ 𝔤 → γ 1 ∈ G)
def St_proj : Prop := ∀ (G : Subgroup (UnitaryGroupProduct₂ n)) (W : Submodule ℂ (MM n)), FourthMomentsLeUnitary G → (∀ X ∈ W, ∀ g ∈ G, adj g X ∈ W) → (∀ i, ∃ X ∈ W, ¬Scalar (X i)) →
  ∀ Y : MM n, (∀ i, (Y i).trace = 0) → Y ∈ W
def LarsenAlternative : Prop := ∀ G : Subgroup (UnitaryGroupProduct₂ n), CompactSpace G → FourthMomentsLeUnitary G → (∀ i, ∃ γ, OnePar γ ∧ (∀ t, γ t ∈ G) ∧ ¬Scalar (γ 1 i).1) → Full n G
variable (K : Type) [Field K] [NumberField K]
def JointFourthMomentBound : Prop := ∀ (α : J → NumberFieldPrime K → Multiset ℂ) G, LawIn n α G → (∀ i, Fourth (α i)) → Pairwise (fun i j => Apart (α i) (α j)) → FourthMomentsLeUnitary G
def St_haar : Prop := ∀ (α : J → NumberFieldPrime K → Multiset ℂ) G, (∀ i, 0 < n i) → LawIn n α G → Full n G → IsHaarEquidistributed n α
variable (J) in
def St_circles : Prop := ∀ α : J → NumberFieldPrime K → Multiset ℂ, SatoTate (fun _ => 2) α → (∀ i, Fourth (α i) ∧ Spread (α i)) → Pairwise (fun i j => Apart (α i) (α j)) →
  Circles (fun i v => (α i v).sum) (∀ᶠ v in cofinite, ∀ i, (α i v).prod = 1)
end

section
variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)
def NoFlow {d : ℕ} (ρ : Rep Λ.group d) : Prop := ∀ (u : Λ.group) (t : ℝ), u = Z.real t → ρ u = 1
def St_law : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (σ : ∀ i, Rep Λ.group (n i)) (α : J → NumberFieldPrime K → Multiset ℂ),
  (∀ i, NoFlow Λ (σ i) ∧ Corresponds Λ (σ i) (α i)) → ∃ G, LawIn n α G ∧ ∀ g, g ∈ G ↔ ∃ u, g = fun i => σ i u
def St_norm : Prop := ∀ (d : ℕ) (ρ : Rep Λ.group d) a, Irr ρ → Corresponds Λ ρ a → ∃ (t : ℝ) (σ : Rep Λ.group d),
  NoFlow Λ σ ∧ Corresponds Λ σ (tw a t) ∧ (∀ u, traceNormSq (σ u) = traceNormSq (ρ u)) ∧ (FiniteDet a → t = 0)
def IrreducibleTraceMoments : Prop := ∀ (d : ℕ) (ρ : Rep Λ.group d) a, Irr ρ → Corresponds Λ ρ a → Mean (fun u => traceNormSq (ρ u)) 1 ∧
  ∀ (k : ℕ) m, Mean (fun u => traceNormSq (ρ u) ^ k) m → HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ (2 * k)) m
def St_inf : Prop := ∀ (d : ℕ) (ρ : Rep Λ.group d) a, Irr ρ → Corresponds Λ ρ a →
  (Spread a ↔ ∃ g z, ¬Scalar (ρ (FiniteCoverTheory.Forms.atCoset Λ ι g (FiniteCoverTheory.Forms.unitExp z))).1)
def St_core : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → NumberFieldPrime K → Multiset ℂ),
  (∀ i, ∃ ρ : Rep Λ.group (n i), Irr ρ ∧ Corresponds Λ ρ (α i)) → SatoTate n α
def St_two : Prop := (∀ η : Λ.group → ℂ, IsChar 1 η → ∃ ψ : Hecke K, ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → η u = ψ.χ v.asIdeal) ∧
  ∀ f : RankTwoForms.Statement.Eigenform K, ∃ ρ : Rep Λ.group 2, Irr ρ ∧ Corresponds Λ ρ (satake f)
end

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
def TwistBy (ρ σ : Rep Γ 2) (η : Γ → ℂ) : Prop := IsChar 1 η ∧ ∀ u, (ρ u).1.charpoly.roots = (σ u).1.charpoly.roots.map (η u * ·)
variable (Γ) in
def St_chars : Prop := ∀ ρ : Rep Γ 2, Irr ρ → (∀ η, TwistBy ρ ρ η → η = 1) → Mean (fun u => traceNormSq (ρ u) ^ 2) 2 ∧
  ∀ σ : Rep Γ 2, (∀ u, traceNormSq (σ u) = traceNormSq (ρ u)) → ∃ η, TwistBy ρ σ η
end

section
variable (K : Type) [Field K] [NumberField K]
def St_all : Prop := Forward K → AllRanks K
def St_exp : Prop := Forward K → (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι) →
  ∀ (π : CuspFormAnyRank K) l, GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.params l → (Spread π.params ↔ ∃ τ, ∃ z ∈ l τ, ∃ w ∈ l τ, z ≠ w)
def St_unr : Prop := ∀ (f : RankTwoForms.Statement.Eigenform K) (ψ : Hecke K), f.level = ⊤ → IsTwist (satake f) (satake f) ψ →
  ∃ ψ' : Hecke K, ψ'.𝔪 = ⊤ ∧ ∀ᶠ v : NumberFieldPrime K in cofinite, ψ'.χ v.asIdeal = ψ.χ v.asIdeal
end
def St_dir : Prop := ∀ ψ : Hecke ℚ, (∀ᶠ v : NumberFieldPrime ℚ in cofinite, ψ.χ v.asIdeal ^ 2 = 1) →
  ∃ η : DirichletCharacter ℂ ψ.𝔪.absNorm, ∀ v : NumberFieldPrime ℚ, η v.asIdeal.absNorm = ψ.χ v.asIdeal
def MinkowskiNoAlgebraicEigenformLevelOne : Prop := ∀ f : RankTwoForms.Statement.Eigenform ℚ, f.level = ⊤ → ¬FiniteCoverTheory.Statement.IsAlgebraic f 0

end GeneralLinearForms.Link.ST
