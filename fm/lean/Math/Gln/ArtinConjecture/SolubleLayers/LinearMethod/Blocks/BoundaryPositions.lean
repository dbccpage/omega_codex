import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusMaps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DeterminantGenerator
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R : Type} [NormedCommRing R]

def primeUnit₂ : Kˣ := .mk0 p (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

def tOf (δ : Kˣ →ₜ* Rˣ) : R := δ (.mk0 (p + 1) (Nat.cast_add_one_ne_zero p)) - 1

structure Near (c : ℕ) (δ : Kˣ →ₜ* Rˣ) : Prop where
  unit : IsUnit (tOf δ)
  bdd : Bornology.IsBounded (Submonoid.closure {x : R | tOf δ ^ c * x = p ∨
    ∃ d : Kˣ, ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 ∧ tOf δ ^ c * x = δ d - 1} : Set R)

def Level (n : ℕ) (δ : Kˣ →ₜ* Rˣ) : Prop := IsScale (tOf δ) ∧ centre p ‖(Module.finrank ℚ_[p] K * p : ℚ_[p])‖ ‖tOf δ‖ = -n

variable [FiniteDimensional ℚ_[p] K]

open Classical in
structure Bd₀ (F : Frame K) where
  c : ℕ
  h : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ), Emb p K → H δ
  basis : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ}, Near c δ →
    ∃ b : Module.Basis (Emb p K) R (H δ), ⇑b = h δ
  map_h : ∀ {R S : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S]
    {f : R →+* S} {δ η} (k : Spec f δ η), Near c δ → ∀ σ, k.map (h δ σ) = h η σ
  span_h : ∀ U : InertiaSubgroupWithElement K, ∃ c', ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ} {T : R},
    U.Near c' T (ofChar δ) → Near c δ ∧ ∀ t, Submodule.span R (h δ '' cmType K t) = pos (ofChar δ) (U.centre T) t
  span_far : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ} {n : ℕ}, Near c δ → Level (2 * n) δ →
    Cut (ofChar δ) 0 ∧ ∀ t, Submodule.span R (h δ '' cmType K t) = pos (ofChar δ) 0 t
  exp_eq : ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {χ : Kˣ →ₜ* Rˣ} {n : ℕ} {t : Bool}, Near c χ → Level (2 * n) χ → (∀ σ ∈ cmType K t, Pos χ σ) → ∃ μ : Rˣ,
    ∀ {S : Type} [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      {f : R →+* S} (δ : Kˣ →ₜ* Sˣ), Continuous f → IsLin p f → (∀ u : Kˣ, ‖(u : K)‖ = 1 → f (χ u) = δ u) →
      ∃ A : Matrix (cmType K t) (cmType K t) S, A.det = f μ * δ primeUnit₂ ^ n ∧ ∀ σ, F.exp δ σ.1 = ∑ τ, A σ τ • h δ τ.1

structure Bd (F : Frame K) extends Bd₀ F where
  vol : ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    (δ : Kˣ →ₜ* Rˣ), H δ [⋀^Emb p K]→ₗ[R] R
  vol_h : ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {δ : Kˣ →ₜ* Rˣ}, Near c δ → vol δ (h δ) = 1
  span_vol : ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {δ : Kˣ →ₜ* Rˣ}, Off δ → Ideal.span (Set.range (vol δ)) = ⊤
  map_vol : ∀ {R S : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
    {f : R →+* S} {δ η} (k : Spec f δ η), IsLin p f → AvoidsH2Collisions δ → ∀ x, vol η (k.map ∘ x) = f (vol δ x)
  vol_mero : ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    (δ : Kˣ →ₜ* Rˣ), ∃ (N : ℕ) (g : Fin N → R) (v : Fin N → H δ [⋀^Emb p K]→ₗ[R] R),
    ∀ {S : Type} [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
      {f : R →+* S} {η} (k : Spec f δ η), IsLin p f → AvoidsH2Collisions η →
      Ideal.span (Set.range (f ∘ g)) = ⊤ ∧ ∀ i x, f (g i) * vol η (k.map ∘ x) = f (v i x)
  vol_int : ∀ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [TopologicalSpace Λ] [T1Space Λ] [Algebra (Unr p) Λ], IsAdic (IsLocalRing.maximalIdeal Λ) → ¬ IsUnit (p : Λ) →
    ∀ χ : K.fixingSubgroup →ₜ* Λˣ, ∃ (N : ℕ) (z : Fin N → Emb p K → K.fixingSubgroup → Λ) (v : Fin N → Λ),
      Generates χ.toMonoidHom z v ∧ (∀ i σ, Continuous (z i σ) ∧ ∀ g g', z i σ (g * g') = z i σ g + χ g * z i σ g') ∧
      (∀ (g) (w : weil K), ((χ g : Λ) - 1) * (χ (weilToGalois w) - algebraMap (Unr p) Λ ⟨_, Subalgebra.algebraMap_mem _ (cyc w.1 : ℤ_[p])⟩) ∈
        (Ideal.span (Set.range v)).radical) ∧
      (∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (f : Λ →ₐ[Unr p] R) {δ : Kˣ →ₜ* Rˣ}, Continuous f →
        (∀ w, f (χ (weilToGalois w)) = δ (recip w)) → Near c δ →
        ∀ i (d : H δ [⋀^Emb p K]→ₗ[R] R), d (h δ) = 1 → d (fun σ => ofGal _ fun g _ => f (z i σ g)) = f (v i)) ∧
      ∀ {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
        (f : Λ →ₐ[Unr p] R) {δ : Kˣ →ₜ* Rˣ}, Continuous f →
        (∀ w, f (χ (weilToGalois w)) = δ (recip w)) → AvoidsH2Collisions δ → ∀ i, vol δ (fun σ => ofGal _ fun g _ => f (z i σ g)) = f (v i)

end ArtinSoluble.L.Blk
