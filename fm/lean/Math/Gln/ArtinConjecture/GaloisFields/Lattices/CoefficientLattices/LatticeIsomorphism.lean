import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Reduction
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGalois.CoefficientLatticeShape

def AdelicEmbeddingExtensionUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K] (σ : K →+* ℂ)
  (e e' : FiniteAdeles₈ K →+* ℂ_[p]), Continuous e → Continuous e' → (∀ x : K, e (algebraMap K (FiniteAdeles₈ K) x) = B.ι (σ x)) →
  (∀ x : K, e' (algebraMap K (FiniteAdeles₈ K) x) = B.ι (σ x)) → e = e'

def HighestWeightUniquePadic : Prop := ∀ (p : ℕ) [Fact p.Prime] (N d d' : ℕ) (a : Fin N → ℤ)
  (ξ : GL (Fin N) ℂ_[p] →* Matrix (Fin d) (Fin d) ℂ_[p]) (ξ' : GL (Fin N) ℂ_[p] →* Matrix (Fin d') (Fin d') ℂ_[p]),
  IsHighestWeightRep₂ a ξ → IsHighestWeightRep₂ a ξ' → ∃ (A : Matrix (Fin d) (Fin d') ℂ_[p]) (A' : Matrix (Fin d') (Fin d) ℂ_[p]),
    A * A' = 1 ∧ A' * A = 1 ∧ ∀ g, ξ g * A = A * ξ' g

def SchurU : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K] (N : ℕ)
  (k : (K →+* ℂ) → Fin N → ℤ) (O : Subring ℂ_[p]) (n : ℕ) (V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin n) (Fin n) ℂ_[p]),
  IsLat B.ι k O V → ∀ A : Matrix (Fin n) (Fin n) ℂ_[p],
    (∀ g : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) → V g * A = A * V g) → ∃ c : ℂ_[p], A = c • 1

def IntertwinerIntegralDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Subring ℂ_[p]) (I : Type) (n n' : ℕ)
  (P : I → Matrix (Fin n) (Fin n) ℂ_[p]) (Q : I → Matrix (Fin n') (Fin n') ℂ_[p]),
  IsO O → (∀ j a b, P j a b ∈ O) → (∀ j a b, Q j a b ∈ O) →
  (∃ (A : Matrix (Fin n) (Fin n') ℂ_[p]) (A' : Matrix (Fin n') (Fin n) ℂ_[p]), A * A' = 1 ∧ A' * A = 1 ∧
    ∀ j, P j * A = A * Q j) →
  ∃ (e : ℕ) (M : Matrix (Fin n) (Fin n') ℂ_[p]) (M' : Matrix (Fin n') (Fin n) ℂ_[p]),
    (∀ i j, M i j ∈ O ∧ M' j i ∈ O) ∧ M * M' = (p : ℂ_[p]) ^ e • 1 ∧ M' * M = (p : ℂ_[p]) ^ e • 1 ∧
    ∀ j, P j * M = M * Q j

section kron
variable {R : Type} [CommRing R] {S : Type} [Fintype S] [DecidableEq S]

def kron {a b : S → ℕ} (P : ∀ s, Matrix (Fin (a s)) (Fin (b s)) R) :
    Matrix (∀ s, Fin (a s)) (∀ s, Fin (b s)) R := Matrix.of fun x y => ∏ s, P s (x s) (y s)

theorem kron_mul {a b c : S → ℕ} (P : ∀ s, Matrix (Fin (a s)) (Fin (b s)) R)
    (Q : ∀ s, Matrix (Fin (b s)) (Fin (c s)) R) : kron P * kron Q = kron fun s => P s * Q s := by
  ext x z
  simp only [kron, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum (fun s => (Finset.univ : Finset (Fin (b s))))
    (fun s j => P s (x s) j * Q s j (z s)), Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

omit [DecidableEq S] in
theorem kron_one {a : S → ℕ} : kron (fun s => (1 : Matrix (Fin (a s)) (Fin (a s)) R)) = 1 := by
  ext x y
  simp only [kron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have : ∃ s, x s ≠ y s := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨s, hs⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_neg hs])

end kron

theorem latIso_of (hE : AdelicEmbeddingExtensionUnique) (hH : HighestWeightUniquePadic) (hS : SchurU) (hD : IntertwinerIntegralDescent) : LatIso := by
  intro p _ B K _ N k O n n' V V' _ _ hO hV hV'
  obtain ⟨_, hint, d, ξ, e, X, Y, hHW, he, hXY, hYX, hVe⟩ := hV
  obtain ⟨_, hint', d', ξ', e', X', Y', hHW', he', hXY', hYX', hVe'⟩ := hV'
  have hee : ∀ σ, e' σ = e σ := fun σ => hE p B K σ _ _ (he' σ).1 (he σ).1 (he' σ).2 (he σ).2
  choose A A' hA1 hA2 hA3 using fun σ => hH p N (d σ) (d' σ) _ (ξ σ) (ξ' σ) (hHW σ) (hHW' σ)
  have hA4 : ∀ σ h, A' σ * ξ σ h = ξ' σ h * A' σ := by
    intro σ h
    calc A' σ * ξ σ h = A' σ * ξ σ h * (A σ * A' σ) := by rw [hA1 σ, Matrix.mul_one]
      _ = A' σ * (ξ σ h * A σ) * A' σ := by simp only [Matrix.mul_assoc]
      _ = A' σ * (A σ * ξ' σ h) * A' σ := by rw [hA3 σ h]
      _ = ξ' σ h * A' σ := by rw [← Matrix.mul_assoc, hA2 σ, Matrix.one_mul]
  let Z := kron fun σ => (A' σ)ᵀ
  let Zi := kron fun σ => (A σ)ᵀ
  have hT : ∀ g : FiniteAdelicGeneralLinear₂ K N, (Matrix.of fun a b : ∀ σ, Fin (d σ) =>
      ∏ σ, ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹) (b σ) (a σ)) =
      kron fun σ => (ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ := fun _ => rfl
  have hT' : ∀ g : FiniteAdelicGeneralLinear₂ K N, (Matrix.of fun a b : ∀ σ, Fin (d' σ) =>
      ∏ σ, ξ' σ (Matrix.GeneralLinearGroup.map (e' σ) g⁻¹) (b σ) (a σ)) =
      kron fun σ => (ξ' σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ := by
    intro g; simp only [hee]; rfl
  have hTZ : ∀ g : FiniteAdelicGeneralLinear₂ K N, (kron fun σ => (ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ) * Z =
      Z * kron fun σ => (ξ' σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ := by
    intro g
    simp only [Z, kron_mul]
    congr 1; funext σ
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hA4]
  have hZZ : Z * Zi = 1 := by
    simp only [Z, Zi, kron_mul]
    rw [← kron_one]; congr 1; funext σ
    rw [← Matrix.transpose_mul, hA1 σ, Matrix.transpose_one]
  have hZZ' : Zi * Z = 1 := by
    simp only [Z, Zi, kron_mul]
    rw [← kron_one]; congr 1; funext σ
    rw [← Matrix.transpose_mul, hA2 σ, Matrix.transpose_one]
  let A0 := X * Z * Y'
  let A1 := X' * Zi * Y
  have hA01 : A0 * A1 = 1 := by
    calc A0 * A1 = X * Z * (Y' * X') * Zi * Y := by simp only [A0, A1, Matrix.mul_assoc]
      _ = 1 := by rw [hYX', Matrix.mul_one, Matrix.mul_assoc X, hZZ, Matrix.mul_one, hXY]
  have hA10 : A1 * A0 = 1 := by
    calc A1 * A0 = X' * Zi * (Y * X) * Z * Y' := by simp only [A0, A1, Matrix.mul_assoc]
      _ = 1 := by rw [hYX, Matrix.mul_one, Matrix.mul_assoc X', hZZ', Matrix.mul_one, hXY']
  have hint0 : ∀ g, V g * A0 = A0 * V' g := by
    intro g
    rw [hVe g, hVe' g, hT g, hT' g]
    calc X * kron (fun σ => (ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ) * Y * (X * Z * Y')
        = X * (kron (fun σ => (ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ) * Z) * Y' := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Y, hYX, Matrix.one_mul]
      _ = X * (Z * kron (fun σ => (ξ' σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ)) * Y' := by rw [hTZ]
      _ = X * Z * Y' * (X' * kron (fun σ => (ξ' σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))ᵀ) * Y') := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Y', hYX', Matrix.one_mul]
  clear_value A0 A1
  have hint1 : ∀ g, A1 * V g = V' g * A1 := by
    intro g
    calc A1 * V g = A1 * V g * (A0 * A1) := by rw [hA01, Matrix.mul_one]
      _ = A1 * (V g * A0) * A1 := by simp only [Matrix.mul_assoc]
      _ = A1 * (A0 * V' g) * A1 := by rw [hint0]
      _ = V' g * A1 := by rw [← Matrix.mul_assoc, hA10, Matrix.one_mul]
  obtain ⟨e0, M, M', hM, hMM, hMM', hMint⟩ := hD p O {g : FiniteAdelicGeneralLinear₂ K N // ∀ w, cpt w g ∈ RamanujanSelberg.KO w N} n n'
    (fun g => V g.1) (fun g => V' g.1) hO (fun g a b => hint g.1 g.2 a b) (fun g a b => hint' g.1 g.2 a b)
    ⟨A0, A1, hA01, hA10, fun g => hint0 g.1⟩
  obtain ⟨c, hc⟩ := hS p B K N k O n V ⟨‹_›, hint, d, ξ, e, X, Y, hHW, he, hXY, hYX, hVe⟩ (M * A1) (by
    intro g hg
    calc V g * (M * A1) = M * V' g * A1 := by rw [← Matrix.mul_assoc, hMint ⟨g, hg⟩]
      _ = M * A1 * V g := by rw [Matrix.mul_assoc, ← hint1, Matrix.mul_assoc])
  have hMc : M = c • A0 := by
    calc M = M * A1 * A0 := by rw [Matrix.mul_assoc, hA10, Matrix.mul_one]
      _ = c • A0 := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨e0, M, M', hM, hMM, hMM', fun u => ?_⟩
  rw [hMc, Matrix.mul_smul, Matrix.smul_mul, hint0]

end ArtinGalois.CoefficientLatticeShape
