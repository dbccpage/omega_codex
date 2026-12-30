import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.GenericFibre
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EigenclassSpecialization.BoundaryCriterion
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
open ArtinGalois.GeneralizedEigenclassMatrices ArtinGaloisProofs.BoundaryCriterion

theorem ArtinGalois.EigenclassGenericFibre.generic_fibre_holds : ArtinGalois.EigenclassGenericFibre.GenericGeneralizedEigenclasses := by
  unfold ArtinGalois.EigenclassGenericFibre.GenericGeneralizedEigenclasses
  intro Λ Ω _ _ _ pts hden r0 r1 r2 D0 D1 κ T μ M s h01 hT hM0 hM2 hcomm hex hsc
  have hι : Function.Injective (algebraMap Λ (FractionRing Λ)) := IsFractionRing.injective Λ (FractionRing Λ)
  set ι := algebraMap Λ (FractionRing Λ) with hιdef
  let N : κ → Matrix (Fin r1) (Fin r1) Λ := fun k =>
    (T k - μ k • (1 : Matrix (Fin r1) (Fin r1) Λ)) ^ r1
  have hNmap : ∀ (F : Type) [Field F] (f : Λ →+* F) (k : κ),
      (N k).map f = ((T k).map f - f (μ k) • (1 : Matrix (Fin r1) (Fin r1) F)) ^ r1 := by
    intro F _ f k
    have hs : (μ k • (1 : Matrix (Fin r1) (Fin r1) Λ)).map f =
        f (μ k) • (1 : Matrix (Fin r1) (Fin r1) F) := by
      rw [matrix_map_smul_ringHom₁₀, Matrix.map_one _ f.map_zero f.map_one]
    rw [← hs, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_sub, ← map_pow]
  have hpres : ∀ (F : Type) [Field F] (f : Λ →+* F) (k : κ), ∃ A0 : Matrix (Fin r0) (Fin r0) F,
      ((T k).map f - f (μ k) • (1 : Matrix (Fin r1) (Fin r1) F)) * D0.map f = D0.map f * A0 := by
    intro F _ f k
    obtain ⟨T0, hT0⟩ := (hT k).1
    refine ⟨T0.map f - f (μ k) • 1, ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, ← Matrix.map_mul, ← Matrix.map_mul, hT0]
  have hCEr : ∀ (F : Type) [Field F] (f : Λ →+* F) (v : Fin r1 → F), v ∈ GeneralizedEigencycles f D0 D1 T μ → ∀ k,
      (N k).map f *ᵥ v ∈ LinearMap.range (D0.map f).mulVecLin := by
    intro F _ f v hv k
    obtain ⟨n, hn⟩ := hv.2 k
    rw [hNmap F f k]
    exact stab _ _ (hpres F f k) v n hn
  obtain ⟨GK, hGK⟩ := ginv (D0.map ι)
  obtain ⟨g, hg0, G, hG⟩ := clearM GK
  have hGΛ : D0 * G * D0 = g • D0 := by
    refine Matrix.map_injective hι ?_
    show (D0 * G * D0).map ι = (g • D0).map ι
    rw [Matrix.map_mul, Matrix.map_mul, hG, matrix_map_smul_ringHom₁₀, Matrix.mul_smul, Matrix.smul_mul, hGK]
  let P : Matrix (Fin r1) (Fin r1) Λ := g • (1 : Matrix (Fin r1) (Fin r1) Λ) - D0 * G
  have hB : ∀ (F : Type) [Field F] (f : Λ →+* F), f g ≠ 0 → ∀ y : Fin r1 → F,
      y ∈ LinearMap.range (D0.map f).mulVecLin ↔ P.map f *ᵥ y = 0 :=
    fun F _ f hf y => bd_iff f D0 G g hGΛ hf y
  have hιg : ι g ≠ 0 := fun h => hg0 (hι (by rw [h, map_zero]))
  have hNP : ∀ (F : Type) [Field F] (f : Λ →+* F) (k : κ) (w : Fin r1 → F),
      (P * N k).map f *ᵥ w = P.map f *ᵥ ((N k).map f *ᵥ w) := by
    intro F _ f k w
    rw [Matrix.map_mul, Matrix.mulVec_mulVec]
  have hdown : ∀ v : Fin r1 → Λ, ι ∘ v ∈ GeneralizedEigencycles ι D0 D1 T μ →
      D1 *ᵥ v = 0 ∧ ∀ k, P *ᵥ (N k *ᵥ v) = 0 := by
    intro v hv
    constructor
    · funext i
      apply hι
      have h1 := hv.1
      simp only [← sp] at h1
      have := congrFun h1 i
      simpa using this
    · intro k
      funext i
      apply hι
      have h1 := (hB _ ι hιg _).1 (hCEr _ ι _ hv k)
      simp only [← sp] at h1
      have := congrFun h1 i
      simpa using this
  have hup : ∀ (F : Type) [Field F] (f : Λ →+* F), f g ≠ 0 → ∀ v : Fin r1 → Λ,
      D1 *ᵥ v = 0 → (∀ k, P *ᵥ (N k *ᵥ v) = 0) → f ∘ v ∈ GeneralizedEigencycles f D0 D1 T μ := by
    intro F _ f hf v h1 h2
    refine ⟨?_, fun k => ⟨r1, ?_⟩⟩
    · rw [← sp, h1]
      funext i
      simp
    · rw [← hNmap F f k, hB F f hf]
      simp only [← sp]
      rw [h2 k]
      funext i
      simp
  let W : Finset κ → Submodule (FractionRing Λ) (Fin r1 → FractionRing Λ) := fun F =>
    LinearMap.ker (D1.map ι).mulVecLin ⊓ ⨅ k ∈ F, LinearMap.ker ((P * N k).map ι).mulVecLin
  have hWmem : ∀ (F : Finset κ) (v : Fin r1 → FractionRing Λ),
      v ∈ W F ↔ D1.map ι *ᵥ v = 0 ∧ ∀ k ∈ F, (P * N k).map ι *ᵥ v = 0 := by
    intro F v
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have eq_zero_of_refineMap_eq_zero_of_cocycle : ∃ d, ∃ F : Finset κ, Module.finrank (FractionRing Λ) (W F) = d := ⟨_, ∅, rfl⟩
  obtain ⟨F0, hF0⟩ := Nat.find_spec eq_zero_of_refineMap_eq_zero_of_cocycle
  have hWk : ∀ k, ∀ v ∈ W F0, (P * N k).map ι *ᵥ v = 0 := by
    intro k v hv
    have hle : W (insert k F0) ≤ W F0 := by
      intro w hw
      rw [hWmem] at hw ⊢
      exact ⟨hw.1, fun j hj => hw.2 j (Finset.mem_insert_of_mem hj)⟩
    have heq : W (insert k F0) = W F0 :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hF0]; exact Nat.find_min' eq_zero_of_refineMap_eq_zero_of_cocycle ⟨insert k F0, rfl⟩)
    rw [← heq, hWmem] at hv
    exact hv.2 k (Finset.mem_insert_self k F0)
  have hWCE : ∀ v ∈ W F0, v ∈ GeneralizedEigencycles ι D0 D1 T μ := by
    intro v hv
    refine ⟨((hWmem F0 v).1 hv).1, fun k => ⟨r1, ?_⟩⟩
    rw [← hNmap _ ι k, hB _ ι hιg, ← hNP]
    exact hWk k v hv
  have hP1 : ∃ v ∈ GeneralizedEigencycles ι D0 D1 T μ, v ∉ LinearMap.range (D0.map ι).mulVecLin := by
    by_contra hcon
    push_neg at hcon
    let Big : Matrix (Fin r2 ⊕ (F0 × Fin r1)) (Fin r1) Λ :=
      Matrix.fromRows D1 (Matrix.of fun (p : F0 × Fin r1) j => (P * N p.1) p.2 j)
    have hBig : ∀ (F : Type) [Field F] (f : Λ →+* F) (w : Fin r1 → F), Big.map f *ᵥ w = 0 ↔
        D1.map f *ᵥ w = 0 ∧ ∀ k ∈ F0, (P * N k).map f *ᵥ w = 0 := by
      intro F _ f w
      have e1 : ∀ i, (Big.map f *ᵥ w) (Sum.inl i) = (D1.map f *ᵥ w) i := fun i => rfl
      have e2 : ∀ (k : F0) i, (Big.map f *ᵥ w) (Sum.inr (k, i)) = ((P * N k).map f *ᵥ w) i :=
        fun k i => rfl
      constructor
      · intro h
        refine ⟨funext fun i => by rw [← e1, h]; rfl, fun k hk => funext fun i => ?_⟩
        rw [← e2 ⟨k, hk⟩, h]
        rfl
      · rintro ⟨h1, h2⟩
        funext a
        rcases a with i | ⟨⟨k, hk⟩, i⟩
        · rw [e1, h1]
          rfl
        · rw [e2, h2 k hk]
          rfl
    obtain ⟨Ψ, hΨ⟩ := factor (P.map ι) (Big.map ι) (fun w hw => by
      have hwW : w ∈ W F0 := (hWmem F0 w).2 ((hBig _ ι w).1 hw)
      exact (hB _ ι hιg w).1 (hcon w (hWCE w hwW)))
    obtain ⟨e, he0, Ψ', hΨ'⟩ := clearM Ψ
    have hΛ : e • P = Ψ' * Big := by
      refine Matrix.map_injective hι ?_
      show (e • P).map ι = (Ψ' * Big).map ι
      rw [Matrix.map_mul, hΨ', matrix_map_smul_ringHom₁₀, hΨ, Matrix.smul_mul]
    obtain ⟨x, hx, hxeg⟩ : ∃ x ∈ pts, x (e * g) ≠ 0 := by
      by_contra h
      push_neg at h
      exact mul_ne_zero he0 hg0 (hden _ h)
    rw [map_mul] at hxeg
    have hxe : x e ≠ 0 := left_ne_zero_of_mul hxeg
    have hxg : x g ≠ 0 := right_ne_zero_of_mul hxeg
    obtain ⟨v, hvE, hvB⟩ := hex x hx
    apply hvB
    rw [hB Ω x hxg]
    have h0 : Big.map x *ᵥ v = 0 := by
      rw [hBig]
      refine ⟨hvE.1, fun k _ => ?_⟩
      rw [hNP, ← hB Ω x hxg]
      exact hCEr Ω x v hvE k
    have h1 : (e • P).map x *ᵥ v = 0 := by
      rw [hΛ, Matrix.map_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [matrix_map_smul_ringHom₁₀, Matrix.smul_mulVec, smul_eq_zero] at h1
    exact h1.resolve_left hxe
  obtain ⟨vK, hvKE, hvKB⟩ := hP1
  have hsmulCE : ∀ (c : FractionRing Λ) (v : Fin r1 → FractionRing Λ),
      v ∈ GeneralizedEigencycles ι D0 D1 T μ → c • v ∈ GeneralizedEigencycles ι D0 D1 T μ := by
    intro c v hv
    refine ⟨by rw [Matrix.mulVec_smul, hv.1, smul_zero], fun k => ?_⟩
    obtain ⟨n, hn⟩ := hv.2 k
    exact ⟨n, by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hn⟩
  obtain ⟨e0, he0, v0, hv0⟩ := clearV vK
  have hιe0 : ι e0 ≠ 0 := fun h => he0 (hι (by rw [h, map_zero]))
  have hv0E : ι ∘ v0 ∈ GeneralizedEigencycles ι D0 D1 T μ := by
    rw [hv0]
    exact hsmulCE _ _ hvKE
  obtain ⟨i, hi⟩ : ∃ i, (P *ᵥ v0) i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hvKB
    rw [hB _ ι hιg]
    have h2 : P.map ι *ᵥ (ι ∘ v0) = 0 := by
      rw [← sp]
      funext j
      simp [h j]
    rw [hv0, Matrix.mulVec_smul, smul_eq_zero] at h2
    exact h2.resolve_left hιe0
  have hxv : ∀ v : Fin r1 → Λ, ι ∘ v ∈ GeneralizedEigencycles ι D0 D1 T μ → ∀ x ∈ pts, x g ≠ 0 →
      ∀ j, x ((P *ᵥ (M *ᵥ v)) j) = s x * x ((P *ᵥ v) j) := by
    intro v hv x hx hxg j
    obtain ⟨h1, h2⟩ := hdown v hv
    have hE := hup Ω x hxg v h1 h2
    have hs := (hB Ω x hxg _).1 (hsc x hx _ hE)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hs
    simp only [← sp] at hs
    have := congrFun hs j
    simpa using this
  have hkey : ∀ v : Fin r1 → Λ, ι ∘ v ∈ GeneralizedEigencycles ι D0 D1 T μ → ∀ j,
      (P *ᵥ (M *ᵥ v)) j * (P *ᵥ v0) i = (P *ᵥ v) j * (P *ᵥ (M *ᵥ v0)) i := by
    intro v hv j
    have hz : ((P *ᵥ (M *ᵥ v)) j * (P *ᵥ v0) i - (P *ᵥ v) j * (P *ᵥ (M *ᵥ v0)) i) * g = 0 := by
      apply hden
      intro x hx
      by_cases hxg : x g = 0
      · rw [map_mul, hxg, mul_zero]
      · rw [map_mul, map_sub, map_mul, map_mul, hxv v hv x hx hxg j, hxv v0 hv0E x hx hxg i]
        ring
    rcases mul_eq_zero.1 hz with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hg0
  have hιi : ι ((P *ᵥ v0) i) ≠ 0 := fun h => hi (hι (by rw [h, map_zero]))
  refine ⟨ι ((P *ᵥ (M *ᵥ v0)) i) / ι ((P *ᵥ v0) i), ⟨vK, hvKE, hvKB⟩, fun v hv => ?_⟩
  obtain ⟨e, he, v', hv'⟩ := clearV v
  replace hv' : ι ∘ v' = ι e • v := hv'
  have hιe : ι e ≠ 0 := fun h => he (hι (by rw [h, map_zero]))
  have hv'E : ι ∘ v' ∈ GeneralizedEigencycles ι D0 D1 T μ := by
    rw [hv']
    exact hsmulCE _ _ hv
  rw [hB _ ι hιg]
  have hk := hkey v' hv'E
  have e1 : ι e • (P.map ι *ᵥ (M.map ι *ᵥ v - (ι ((P *ᵥ (M *ᵥ v0)) i) / ι ((P *ᵥ v0) i)) • v)) =
      P.map ι *ᵥ (M.map ι *ᵥ (ι e • v)) -
        (ι ((P *ᵥ (M *ᵥ v0)) i) / ι ((P *ᵥ v0) i)) • (P.map ι *ᵥ (ι e • v)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
    rw [smul_comm (ι e)]
  have hz : ι e • (P.map ι *ᵥ (M.map ι *ᵥ v - (ι ((P *ᵥ (M *ᵥ v0)) i) / ι ((P *ᵥ v0) i)) • v)) = 0 := by
    rw [e1, ← hv']
    simp only [← sp]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hιi, ← map_mul, ← map_mul, hk j, mul_comm]
  rw [smul_eq_zero] at hz
  exact hz.resolve_left hιe
