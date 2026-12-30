import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.Defs
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.EigenclassGenericFibre
open ArtinGalois.GeneralizedEigenclassMatrices

def GenericGeneralizedEigenclasses : Prop := ∀ (Λ Ω : Type) [CommRing Λ] [IsDomain Λ] [Field Ω] (pts : Set (Λ →+* Ω)),
  (∀ a, (∀ x ∈ pts, x a = 0) → a = 0) → ∀ (r0 r1 r2 : ℕ) (D0 : Matrix (Fin r1) (Fin r0) Λ) (D1 : Matrix (Fin r2) (Fin r1) Λ)
  (κ : Type) (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) (M : Matrix (Fin r1) (Fin r1) Λ) (s : (Λ →+* Ω) → Ω),
  D1 * D0 = 0 → (∀ k, (∃ T0 : Matrix (Fin r0) (Fin r0) Λ, T k * D0 = D0 * T0) ∧ ∃ T2 : Matrix (Fin r2) (Fin r2) Λ, D1 * T k = T2 * D1) →
  (∃ M0 : Matrix (Fin r0) (Fin r0) Λ, M * D0 = D0 * M0) → (∃ M2 : Matrix (Fin r2) (Fin r2) Λ, D1 * M = M2 * D1) →
  (∀ x ∈ pts, ∀ k l v, D1.map x *ᵥ v = 0 →
    (T k * T l - T l * T k).map x *ᵥ v ∈ LinearMap.range (D0.map x).mulVecLin) →
  (∀ x ∈ pts, ∃ v ∈ GeneralizedEigencycles x D0 D1 T μ, v ∉ LinearMap.range (D0.map x).mulVecLin) →
  (∀ x ∈ pts, ∀ v ∈ GeneralizedEigencycles x D0 D1 T μ, M.map x *ᵥ v - s x • v ∈ LinearMap.range (D0.map x).mulVecLin) →
  ∃ c : FractionRing Λ,
    (∃ v ∈ GeneralizedEigencycles (algebraMap Λ (FractionRing Λ)) D0 D1 T μ,
      v ∉ LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin) ∧
    ∀ v ∈ GeneralizedEigencycles (algebraMap Λ (FractionRing Λ)) D0 D1 T μ, M.map (algebraMap Λ (FractionRing Λ)) *ᵥ v - c • v ∈
      LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin

def Spec : Prop := ∀ (Λ Ω : Type) [CommRing Λ] [IsDomain Λ] [Field Ω] (x : Λ →+* Ω) (r0 r1 r2 : ℕ)
  (D0 : Matrix (Fin r1) (Fin r0) Λ) (D1 : Matrix (Fin r2) (Fin r1) Λ)
  (κ : Type) (T : κ → Matrix (Fin r1) (Fin r1) Λ) (μ : κ → Λ) (N : Matrix (Fin r1) (Fin r1) Λ) (σ : Ω),
  D1 * D0 = 0 → (∀ k, (∃ T0 : Matrix (Fin r0) (Fin r0) Λ, T k * D0 = D0 * T0) ∧ ∃ T2 : Matrix (Fin r2) (Fin r2) Λ, D1 * T k = T2 * D1) →
  (∃ N0 : Matrix (Fin r0) (Fin r0) Λ, N * D0 = D0 * N0) → (∃ N2 : Matrix (Fin r2) (Fin r2) Λ, D1 * N = N2 * D1) →
  (∀ k l v, D1.map x *ᵥ v = 0 → (T k * T l - T l * T k).map x *ᵥ v ∈ LinearMap.range (D0.map x).mulVecLin) →
  (∃ v ∈ GeneralizedEigencycles (algebraMap Λ (FractionRing Λ)) D0 D1 T μ,
      v ∉ LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin) →
  (∀ v ∈ GeneralizedEigencycles (algebraMap Λ (FractionRing Λ)) D0 D1 T μ, N.map (algebraMap Λ (FractionRing Λ)) *ᵥ v ∈
      LinearMap.range (D0.map (algebraMap Λ (FractionRing Λ))).mulVecLin) →
  (∃ v ∈ GeneralizedEigencycles x D0 D1 T μ, v ∉ LinearMap.range (D0.map x).mulVecLin) →
  (∀ v ∈ GeneralizedEigencycles x D0 D1 T μ, N.map x *ᵥ v - σ • v ∈ LinearMap.range (D0.map x).mulVecLin) → σ = 0

theorem poly_mem {F : Type} [Field F] {n m : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : Matrix (Fin n) (Fin m) F)
    (A0 : Matrix (Fin m) (Fin m) F) (hA : A * D = D * A0) (c : F) (v : Fin n → F)
    (hv : A *ᵥ v - c • v ∈ LinearMap.range D.mulVecLin) (q : Polynomial F) :
    Polynomial.aeval A q *ᵥ v - q.eval c • v ∈ LinearMap.range D.mulVecLin := by
  have hinv : ∀ w ∈ LinearMap.range D.mulVecLin, A *ᵥ w ∈ LinearMap.range D.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨A0 *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA]
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    have e : Polynomial.aeval A (p + q) *ᵥ v - (p + q).eval c • v =
        (Polynomial.aeval A p *ᵥ v - p.eval c • v) + (Polynomial.aeval A q *ᵥ v - q.eval c • v) := by
      rw [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul]; abel
    rw [e]; exact add_mem hp hq
  | monomial n a h =>
    have e0 : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial F) =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by ring
    rw [e0, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X, ← Matrix.mulVec_mulVec]
    set Q := Polynomial.aeval A (Polynomial.C a * Polynomial.X ^ n)
    set ev := (Polynomial.C a * Polynomial.X ^ n).eval c
    have e : A *ᵥ (Q *ᵥ v) - (c * ev) • v = A *ᵥ (Q *ᵥ v - ev • v) + ev • (A *ᵥ v - c • v) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul, mul_comm c ev]; abel
    rw [e]; exact add_mem (hinv _ h) (Submodule.smul_mem _ _ hv)

theorem charpoly_root {F : Type} [Field F] {n m : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : Matrix (Fin n) (Fin m) F)
    (A0 : Matrix (Fin m) (Fin m) F) (hA : A * D = D * A0) (c : F) (v : Fin n → F)
    (hv : A *ᵥ v - c • v ∈ LinearMap.range D.mulVecLin) (hvB : v ∉ LinearMap.range D.mulVecLin) :
    A.charpoly.eval c = 0 := by
  by_contra h
  have h1 := poly_mem A D A0 hA c v hv A.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, zero_sub] at h1
  have h2 := Submodule.smul_mem _ (A.charpoly.eval c)⁻¹ (Submodule.neg_mem _ h1)
  rw [neg_neg, inv_smul_smul₀ h] at h2
  exact hvB h2

theorem core_of (hG : GenericGeneralizedEigenclasses) (hS : Spec) : ArtinGalois.GeneralizedEigenclassMatrices.Core := by
  unfold ArtinGalois.GeneralizedEigenclassMatrices.Core
  intro Λ Ω _ _ _ _ pts hden r0 r1 r2 D0 D1 κ T μ M s h01 hT hM0 hM2 hcomm hex hsc
  obtain ⟨c, ⟨v, hvE, hvB⟩, hcK⟩ := hG Λ Ω pts hden r0 r1 r2 D0 D1 κ T μ M s h01 hT hM0 hM2 hcomm hex hsc
  obtain ⟨M0, hM0'⟩ := hM0
  obtain ⟨M2, hM2'⟩ := hM2
  have hAK : M.map (algebraMap Λ (FractionRing Λ)) * D0.map (algebraMap Λ (FractionRing Λ)) =
      D0.map (algebraMap Λ (FractionRing Λ)) * M0.map (algebraMap Λ (FractionRing Λ)) := by
    rw [← Matrix.map_mul, hM0', Matrix.map_mul]
  have hroot := charpoly_root _ _ _ hAK c v (hcK v hvE) hvB
  have hint : IsIntegral Λ c := ⟨M.charpoly, M.charpoly_monic, by
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map]; exact hroot⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, fun x hx => ?_⟩
  have hN : ∀ (Ω' : Type) [Field Ω'] (y : Λ →+* Ω') (w : Fin r1 → Ω'),
      (M - a • (1 : Matrix (Fin r1) (Fin r1) Λ)).map y *ᵥ w = M.map y *ᵥ w - y a • w := by
    intro Ω' _ y w
    rw [Matrix.map_sub, Matrix.map_smul', Matrix.map_one (⇑y) y.map_zero y.map_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    all_goals intro a₁ a₂; simp
  have key := hS Λ Ω x r0 r1 r2 D0 D1 κ T μ (M - a • 1) (s x - x a) h01 hT
    ⟨M0 - a • 1, by rw [Matrix.sub_mul, Matrix.mul_sub, hM0', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]⟩
    ⟨M2 - a • 1, by rw [Matrix.sub_mul, Matrix.mul_sub, hM2', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]⟩
    (hcomm x hx) ⟨v, hvE, hvB⟩ (fun w hw => by rw [hN, ha]; exact hcK w hw) (hex x hx)
    (fun w hw => by
      rw [hN]
      have e : M.map x *ᵥ w - x a • w - (s x - x a) • w = M.map x *ᵥ w - s x • w := by
        rw [sub_smul]; abel
      rw [e]; exact hsc x hx w hw)
  exact (sub_eq_zero.mp key).symm

end ArtinGalois.EigenclassGenericFibre
