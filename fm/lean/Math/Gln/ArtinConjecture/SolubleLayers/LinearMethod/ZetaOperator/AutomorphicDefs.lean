import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMapDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentation
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open scoped Real
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ E : Type} [Fintype δ] [DecidableEq δ] [Fintype E] [DecidableEq E]

structure IsComplexCochain (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (η : AdelicCochain K N ℂ δ) : Prop where
  nil : η [] = 0
  left : ∀ γ s a, η (s.map (γ * ·)) (iK K N γ * a) ᵥ* V γ = η s a
  right : ∀ u ∈ U, ∀ s a, η s (a * u) = η s a

structure IsAbsoluteCochain (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (r : ℕ) (c : Ker K N ℂ δ δ) : Prop where
  deg : ∀ t, t.length ≠ r → c t = 0
  left : ∀ γ γ' t a a', c (t.map ((γ, γ') * ·)) (iK K N γ * a) (iK K N γ' * a') * V γ = V γ' * c t a a'
  right : ∀ u ∈ U, ∀ u' ∈ U, ∀ t a a', c t (a * u) (a' * u') = c t a a'

def adet (a : FiniteAdelicGeneralLinear₂ K N) : ℝ := ∏ᶠ w : RamanujanSelberg.Pl K, ‖(cpt w a).val.det‖

variable (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : Loc.Weight N) (k : E → ℤ)

def complexTwistedRep : GL (Fin N) K →* Matrix (E → 𝒱.d) (E → 𝒱.d) ℂ := 𝒱.twist e (∏ σ, Units.map (e σ).toMonoidHom ^ k σ)

def metric (γ : GL (Fin N) K × GL (Fin N) K) : Matrix (Φ × Fin N × Fin N) (Φ × Fin N × Fin N) ℂ := .of fun i j =>
  if i.1 = j.1 then (γ.2.val.map (e i.1) * (γ.2.val.map (e i.1))ᴴ) i.2.2 j.2.2 *
    ((γ.1⁻¹.val.map (e i.1))ᴴ * γ.1⁻¹.val.map (e i.1)) j.2.1 i.2.1 else 0

def symbol (ϕ : GL (Fin N) K → ℂ) (x y : E → 𝒱.d) : Z.K.Frac (Φ × Fin N × Fin N) := fun z u =>
  ∑ᶠ (l : GL (Fin N) K) (_ : ∀ i, z i = e i.1 (l.val i.2.1 i.2.2)), ϕ l * 𝒱.tens (fun σ =>
    if h : σ ∈ Φ then (Matrix.of fun i j => u (⟨σ, h⟩, j, i)).det ^ (k σ + 𝒱.shift - N).toNat • 𝒱.ρ (.of fun i j => u (⟨σ, h⟩, j, i))
    else e σ l.val.det ^ (-k σ) • 𝒱.rep (l⁻¹.map (e σ))) x y

def theta (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) : Ker K N ℂ (E → 𝒱.d) (E → 𝒱.d) := fun t a a' => .of fun x y =>
  Z.K.gauss (fun i => metric e Φ (t.getD (Fintype.equivFin _ i) 1)) (symbol e Φ 𝒱 k (fun l => φ (a⁻¹ * iK K N l * a').val) x y)
end

variable (K : IntermediateField ℚ Qb) [NumberField K] {N : ℕ}

def eulerAt (f : Z.Form) (w : RamanujanSelberg.Pl K) : Polynomial ℂ := Classical.epsilon fun H => ∃ v, ArtinGalois.Z.Under K v w ∧ H = f.euler (f.pl v)

variable {K} in
def HasEigen (𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E), (∀ σ, σ ∈ Φ ↔ e.symm (ComplexEmbedding.conjugate (e σ)) ∉ Φ) →
  ∃ ε : ℤˣ, ∀ (𝒱 : Loc.Weight N) (k : E → ℤ), (∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ) → ∀ U, IsNeat U →
  ∀ φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ, IsLocallyConstant φ → HasCompactSupport φ →
    (∀ u ∈ U, ∀ x, φ (x * u.val) = φ x ∧ φ (u.val * x) = φ x) → (∀ x, x.det = 0 → φ x = 0) →
  ∀ c β, IsAbsoluteCochain (complexTwistedRep e 𝒱 k) U (top K N) c → IsAbsoluteCochain (complexTwistedRep e 𝒱 k) U (top K N - 1) β → cob c = 0 →
    (∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) → (∀ t, t.length = top K N → c t = theta e Φ 𝒱 k φ t + cob β t) → β [] = 0 →
  ∀ (f : Z.Form) η, ArtinGalois.Z.HasWeights₂ f K (fun σ i => 𝒱.wt i + k (e.symm σ)) → IsClass (IsComplexCochain (complexTwistedRep e 𝒱 k) U) (eulerAt K f) η →
  ∀ ξ : AdelicCochain K N ℂ (E → 𝒱.d) →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain (complexTwistedRep e 𝒱 k) U θ → ξ (cob θ) = 0) →
  ∃ (F : ℂ → ℂ) (r : ℝ), Differentiable ℂ F ∧
    (∀ s : ℂ, r < s.re → HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U => (adet d.out : ℂ) ^ s * φ d.out.val *
      ξ fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), η t (a * x.out)) (F s)) ∧
    ξ (cap (𝔣 U) c η) = (ε : ℤ) * (2 * π * Complex.I) ^ low K N * (∏ σ ∈ Φ, 𝒱.fact (k σ) : ℕ) * F 0

def FundEigen : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ), 0 < N →
  ∃ 𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N, IsFund 𝔣 ∧ HasEigen 𝔣

structure Cusp (f : Z.Form) {δ : Type} [Fintype δ] [DecidableEq δ] (V : GL (Fin f.f.n) f.K →* Matrix δ δ ℂ) where
  H : Type
  [group : AddCommGroup H]
  [module : Module ℂ H]
  ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ f.K f.f.n) H
  irr : ρ.IsIrreducible
  smooth : ∀ x, IsOpen {a | ρ a x = x}
  adm : ∀ U, IsNeat U → FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype))
  cl : AdelicCochain f.K f.f.n ℂ δ →ₗ[ℂ] H
  image : ∀ U, IsNeat U → cl '' {η | IsClass (IsComplexCochain V U) f.euler η} = {x | ∀ u ∈ U, ρ u x = x}
  ker : ∀ U, IsNeat U → ∀ η, IsClass (IsComplexCochain V U) f.euler η → (cl η = 0 ↔ Exact (IsComplexCochain V U) η)
  smul : ∀ U, IsNeat U → ∀ η, IsClass (IsComplexCochain V U) f.euler η → ∀ x, cl (fun t a => η t (a * x)) = ρ x (cl η)
  loc : ∀ w σ, RegularReciprocity.St.LocOf w f.f.φ σ → ∃ T : σ.V →ₗ[ℂ] H, T ≠ 0 ∧ ∀ (g : GL (Fin f.f.n) (w.adicCompletion f.K)) y,
    ρ (finitePlaceInclusion₂ w g) (T y) = ((‖g.val.det‖ ^ (f.x + (f.f.n - 1) / 2 : ℝ) : ℝ) : ℂ) • T (σ.π g y)
  unr : ∀ v, f.Unr v ↔ ∃ x ≠ 0, ∀ g ∈ RamanujanSelberg.KO (f.pl v) f.f.n, ρ (finitePlaceInclusion₂ (f.pl v) g) x = x
  sph : ∀ w x, x ≠ 0 → (∀ g ∈ RamanujanSelberg.KO w f.f.n, ρ (finitePlaceInclusion₂ w g) x = x) → (f.euler w).natDegree = f.f.n ∧ ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ f.f.n,
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w f.f.n) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin f.f.n) _) : _ ⧸ RamanujanSelberg.KO w f.f.n), ρ (finitePlaceInclusion₂ w h.out) x = eigen w (f.euler w) j • x

attribute [instance] Cusp.group Cusp.module

def CuspClasses : Prop := ∀ (f : Z.Form) [IsTotallyComplex f.K] (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (f.K →+* ℂ))
  (𝒱 : Loc.Weight f.f.n) (k : E → ℤ), ArtinGalois.Z.HasWeights₂ f f.K (fun σ i => 𝒱.wt i + k (e.symm σ)) → Nonempty (Cusp f (complexTwistedRep e 𝒱 k))

end ArtinSoluble.L.Op
