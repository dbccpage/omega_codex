import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] (δ : Kˣ →ₜ* Rˣ)

namespace Bd₀
variable {F : Frame K} (B : Bd₀ F)

def det : H δ [⋀^Emb p K]→ₗ[R] R := Classical.epsilon fun v => v (B.h δ) = 1

variable {δ} (n : Near B.c δ)
include n

theorem det_h : B.det δ (B.h δ) = 1 := by
  classical
  obtain ⟨b, e⟩ := B.basis n
  exact Classical.epsilon_spec (p := fun v : H δ [⋀^Emb p K]→ₗ[R] R => v (B.h δ) = 1) ⟨b.det, e ▸ b.det_self⟩

theorem eq_mul_det (v : H δ [⋀^Emb p K]→ₗ[R] R) (x) : v x = v (B.h δ) * B.det δ x := by
  classical
  obtain ⟨b, e⟩ := B.basis n
  rw [(B.det δ).eq_smul_basis_det b, e, B.det_h n, one_smul, ← e]
  exact congrArg (· x) (v.eq_smul_basis_det b)

theorem map_det {f : R →+* S} {η} (k : Spec f δ η) (n' : Near B.c η) (x) : B.det η (k.map ∘ x) = f (B.det δ x) := by
  classical
  obtain ⟨b, e⟩ := B.basis n
  obtain ⟨b', e'⟩ := B.basis n'
  rw [(B.det δ).eq_smul_basis_det b, (B.det η).eq_smul_basis_det b', e, e', B.det_h n, B.det_h n', one_smul, one_smul,
    b.det_apply, b'.det_apply, f.map_det]
  congr 1; ext i j
  have : k.map (x j) = ∑ i, f (b.repr (x j) i) • b' i := by
    conv_lhs => rw [← b.sum_repr (x j)]
    simp only [map_sum, LinearMap.map_smulₛₗ, e, e', B.map_h k n]
  rw [b'.toMatrix_apply, Function.comp, this, b'.repr_sum_self]; rfl

end Bd₀

namespace BlockVolumeForm

def IsGal : Prop := ∃ χ : K.fixingSubgroup →ₜ* Rˣ, ∀ w, χ (weilToGalois w) = δ (recip w)

def subEps (w : weil K) : R := δ (recip w) - algebraMap (Unr p) R ⟨_, Subalgebra.algebraMap_mem _ (cyc w.1 : ℤ_[p])⟩

def NoEps : Prop := Ideal.span (Set.range (subEps δ)) = ⊤

variable (K) in
structure IwasawaVolumeForm where
  vol : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ), H δ [⋀^Emb p K]→ₗ[R] R
  mero : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ}, IsGal δ → ∀ w x, ∃ v : R,
    ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {η} (k : Spec f δ η), NoEps η →
      subEps η w * vol η (k.map ∘ x) = f v
  span : ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ}, IsGal δ → NoEps δ →
    Ideal.span (Set.range fun u => (δ u : R) - 1) = ⊤ → Ideal.span (Set.range (vol δ)) = ⊤
  int : ∀ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [TopologicalSpace Λ] [T1Space Λ] [Algebra (Unr p) Λ], IsAdic (IsLocalRing.maximalIdeal Λ) → ¬ IsUnit (p : Λ) →
    ∀ χ : K.fixingSubgroup →ₜ* Λˣ, ∃ (N : ℕ) (z : Fin N → Emb p K → K.fixingSubgroup → Λ) (v : Fin N → Λ),
      Generates χ.toMonoidHom z v ∧
      (∀ i σ, Continuous (z i σ) ∧ ∀ g g', z i σ (g * g') = z i σ g + χ g * z i σ g') ∧
      (∀ (g) (w : weil K), ((χ g : Λ) - 1) * (χ (weilToGalois w) - algebraMap (Unr p) Λ ⟨_, Subalgebra.algebraMap_mem _ (cyc w.1 : ℤ_[p])⟩) ∈
        (Ideal.span (Set.range v)).radical) ∧
      ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (f : Λ →ₐ[Unr p] R) {δ : Kˣ →ₜ* Rˣ}, Continuous f →
        (∀ w, f (χ (weilToGalois w)) = δ (recip w)) → NoEps δ → ∀ i, vol δ (fun σ => ofGal _ fun g _ => f (z i σ g)) = f (v i)

variable (K) in
structure Fam where
  {R : Type}
  [ring : NormedCommRing R]
  [alg : NormedAlgebra (PadicAlgCl p) R]
  [one : NormOneClass R]
  [ultra : IsUltrametricDist R]
  [complete : CompleteSpace R]
  δ : Kˣ →ₜ* Rˣ

attribute [instance] Fam.ring Fam.alg Fam.one Fam.ultra Fam.complete

structure Hom (A B : Fam K) where
  f : A.R →+* B.R
  cont : Continuous f
  lin : IsLin p f
  eq : ∀ u, f (A.δ u) = B.δ u

variable (p) in
structure Point (R : Type) [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] where
  {C : Type}
  [field : NormedField C]
  [alg : NormedAlgebra (PadicAlgCl p) C]
  [ultra : IsUltrametricDist C]
  [complete : CompleteSpace C]
  f : R →+* C
  cont : Continuous f
  lin : IsLin p f

attribute [instance] Point.field Point.alg Point.ultra Point.complete

end BlockVolumeForm
end ArtinSoluble.L.Blk
