import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.GeneralizedEigenclassMatrices
open ArtinGalois.Z ArtinGalois.ZZ

def GeneralizedEigencycles {Λ Ω : Type} [CommRing Λ] [Field Ω] (x : Λ →+* Ω) {r0 r1 r2 : ℕ} (D0 : Matrix (Fin r1) (Fin r0) Λ)
    (D1 : Matrix (Fin r2) (Fin r1) Λ) {κ : Type} (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) : Set (Fin r1 → Ω) :=
  {v | D1.map x *ᵥ v = 0 ∧ ∀ k, ∃ n : ℕ, ((T k).map x - x (μ k) • (1 : Matrix (Fin r1) (Fin r1) Ω)) ^ n *ᵥ v ∈
    LinearMap.range (D0.map x).mulVecLin}

def Core : Prop := ∀ (Λ Ω : Type) [CommRing Λ] [IsDomain Λ] [IsIntegrallyClosed Λ] [Field Ω] (pts : Set (Λ →+* Ω)),
  (∀ a, (∀ x ∈ pts, x a = 0) → a = 0) → ∀ (r0 r1 r2 : ℕ) (D0 : Matrix (Fin r1) (Fin r0) Λ) (D1 : Matrix (Fin r2) (Fin r1) Λ)
  (κ : Type) (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) (M : Matrix (Fin r1) (Fin r1) Λ) (s : (Λ →+* Ω) → Ω),
  D1 * D0 = 0 → (∀ k, (∃ T0 : Matrix (Fin r0) (Fin r0) Λ, T k * D0 = D0 * T0) ∧ ∃ T2 : Matrix (Fin r2) (Fin r2) Λ, D1 * T k = T2 * D1) →
  (∃ M0 : Matrix (Fin r0) (Fin r0) Λ, M * D0 = D0 * M0) → (∃ M2 : Matrix (Fin r2) (Fin r2) Λ, D1 * M = M2 * D1) →
  (∀ x ∈ pts, ∀ k l v, D1.map x *ᵥ v = 0 →
    (T k * T l - T l * T k).map x *ᵥ v ∈ LinearMap.range (D0.map x).mulVecLin) →
  (∀ x ∈ pts, ∃ v ∈ GeneralizedEigencycles x D0 D1 T μ, v ∉ LinearMap.range (D0.map x).mulVecLin) →
  (∀ x ∈ pts, ∀ v ∈ GeneralizedEigencycles x D0 D1 T μ, M.map x *ᵥ v - s x • v ∈ LinearMap.range (D0.map x).mulVecLin) →
  ∃ a : Λ, ∀ x ∈ pts, x a = s x

def HeckeLev : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (star : Bool) (Mx : Set QPlace) (G : Geo B star Mx)
  (D : Lev G) (v v' : QPlace) (w w' : RamanujanSelberg.Pl G.K) (j j' : ℕ), v ∉ G.S → v' ∉ G.S → Under G.K v w → Under G.K v' w' →
  j ≤ G.N → j' ≤ G.N → (∀ i, D.C.d i * D.Tm w j i = D.Tm w j (i + 1) * D.C.d i) ∧
  ∀ (i : ℕ) (A : Type) [Field A] (y : D.R →+* A) (u : Fin (G.rk i) → A), (D.C.d i).map y *ᵥ u = 0 →
    (D.Tm w j i * D.Tm w' j' i - D.Tm w' j' i * D.Tm w j i).map y *ᵥ u ∈ D.C.Bd y i

end ArtinGalois.GeneralizedEigenclassMatrices
