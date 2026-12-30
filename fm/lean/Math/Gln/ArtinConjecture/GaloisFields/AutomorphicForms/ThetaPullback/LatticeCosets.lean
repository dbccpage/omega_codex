import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.PolynomialExtension
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z

def AdP : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ)
  (a a' : FiniteAdelicGeneralLinear₂ K N), IsLocallyConstant φ → HasCompactSupport φ → ∃ D : ℕ, 0 < D ∧
    ∃ (n : ℕ) (k : Fin n → Matrix (Fin N) (Fin N) K) (c : Fin n → ℂ), ∀ m : Matrix (Fin N) (Fin N) K,
      φ (a⁻¹.val * m.map (algebraMap K (FiniteAdeles₈ K)) * a'.val) = ∑ i, if (∃ z : Matrix (Fin N) (Fin N) (𝓞 K),
        m - k i = (D : K) • z.map (algebraMap (𝓞 K) K)) then c i else 0

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

def scaledIntegralEmbeddingLattice (D : ℕ) : Matrix (Fin N) (Fin N) (𝓞 K) →+ (X.ι → ℂ) where
  toFun z i := (D : ℂ) * i.1.1 (algebraMap (𝓞 K) K (z i.2.1 i.2.2))
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

def lat (D : ℕ) : Submodule ℤ (X.ι → ℂ) := LinearMap.range (scaledIntegralEmbeddingLattice X D).toIntLinearMap

def ScaledIntegralEmbeddingIsLattice : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : ArtinGalois.Z.Setup K N) (D : ℕ), 0 < D →
  ∃ _ : DiscreteTopology (lat X D), IsZLattice ℝ (lat X D)

theorem scaledIntegralEmbeddingLattice_eq_emb (D : ℕ) (z : Matrix (Fin N) (Fin N) (𝓞 K)) :
    scaledIntegralEmbeddingLattice X D z = emb X ((D : K) • z.map (algebraMap (𝓞 K) K)) := by
  ext i
  simp [scaledIntegralEmbeddingLattice, emb]

theorem emb_sub (m k : Matrix (Fin N) (Fin N) K) : emb X (m - k) = emb X m - emb X k := by
  ext i; simp [emb]

theorem emb_add (m k : Matrix (Fin N) (Fin N) K) : emb X (m + k) = emb X m + emb X k := by
  ext i; simp [emb]

theorem mem_lat_iff (D : ℕ) (m k : Matrix (Fin N) (Fin N) K) :
    emb X m - emb X k ∈ lat X D ↔ ∃ z : Matrix (Fin N) (Fin N) (𝓞 K), m - k = (D : K) • z.map (algebraMap (𝓞 K) K) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, emb_inj X ?_⟩
    rw [emb_sub, ← hz]
    exact scaledIntegralEmbeddingLattice_eq_emb X D z
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← emb_sub, hz]; exact scaledIntegralEmbeddingLattice_eq_emb X D z⟩

theorem not_mem_lat (D : ℕ) (l : X.ι → ℂ) (hl : l ∉ Set.range (emb X)) (k : Matrix (Fin N) (Fin N) K) :
    l - emb X k ∉ lat X D := by
  rintro ⟨z, hz⟩
  apply hl
  refine ⟨k + (D : K) • z.map (algebraMap (𝓞 K) K), ?_⟩
  rw [emb_add, ← scaledIntegralEmbeddingLattice_eq_emb]
  rw [show scaledIntegralEmbeddingLattice X D z = l - emb X k from hz]
  abel

theorem conj_mem (σ : K →+* ℂ) (h : σ ∉ X.Φ) : (starRingEnd ℂ).comp σ ∈ X.Φ := by
  refine (X.typ _).mpr ?_
  have e : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by ext; simp
  rw [e]; exact h

def vm (σ : K →+* ℂ) : Fin N × Fin N → X.ι ⊕ X.ι :=
  if h : σ ∈ X.Φ then fun p => Sum.inl (⟨σ, h⟩, p.2, p.1) else fun p => Sum.inr (⟨_, conj_mem X σ h⟩, p.1, p.2)

def TotalPolynomial (R : ∀ σ, Matrix (Fin (X.d σ)) (Fin (X.d σ)) (MvPolynomial (Fin N × Fin N) ℂ)) (v' v : X.δ → ℂ) :
    MvPolynomial (X.ι ⊕ X.ι) ℂ :=
  ∑ s : X.δ, ∑ t : X.δ, MvPolynomial.C (v' s * v t) * ∏ σ, MvPolynomial.rename (vm X σ) (R σ (s σ) (t σ))

theorem eval_totalPolynomial (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (R : ∀ σ, Matrix (Fin (X.d σ)) (Fin (X.d σ)) (MvPolynomial (Fin N × Fin N) ℂ)) (hR : ∀ σ A, P σ A = evalPolynomialMatrix (R σ) A)
    (v' v : X.δ → ℂ) (m : Matrix (Fin N) (Fin N) K) (u : X.ι → ℂ) :
    MvPolynomial.eval (Sum.elim u (star (emb X m))) (TotalPolynomial X R v' v) = v' ⬝ᵥ (Matrix.of fun s t : X.δ => ∏ σ, P σ
      (if h : σ ∈ X.Φ then Matrix.of fun i j => u (⟨σ, h⟩, j, i) else m.map σ) (s σ) (t σ)) *ᵥ v := by
  have hv : ∀ σ, Sum.elim u (star (emb X m)) ∘ vm X σ =
      fun p => (if h : σ ∈ X.Φ then Matrix.of fun i j => u (⟨σ, h⟩, j, i) else m.map σ) p.1 p.2 := by
    intro σ
    funext p
    by_cases h : σ ∈ X.Φ
    · simp [vm, h]
    · simp [vm, h, emb]
  simp only [TotalPolynomial, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_rename, hv, hR, evalPolynomialMatrix,
    Matrix.map_apply, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

theorem good_of (hAd : AdP) (hLat : ScaledIntegralEmbeddingIsLattice) (hHi : PolHi) (hLo : PolLo)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (hP : X.IsPol P)
    (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) :
    Good (X.frac P φ a a' v' v) := by
  choose R hR using pol_poly X hHi hLo P hP
  obtain ⟨D, hD, n, k, c, hk⟩ := hAd K N φ a a' hφ.1 hφ.2.1
  obtain ⟨h1, h2⟩ := hLat K N X D hD
  refine ⟨lat X D, h1, h2, n, fun i => emb X (k i), fun i => MvPolynomial.C (c i) * TotalPolynomial X R v' v, fun l u => ?_⟩
  by_cases hl : l ∈ Set.range (emb X)
  · obtain ⟨m, rfl⟩ := hl
    rw [frac_emb, hk, ← eval_totalPolynomial X P R hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_lat_iff, map_mul, MvPolynomial.eval_C, ite_mul, zero_mul]
  · rw [frac_off X P φ a a' v' v l u hl]
    symm
    exact Finset.sum_eq_zero fun i _ => if_neg (not_mem_lat X D l hl (k i))

end ArtinGaloisProofs.z6pull
