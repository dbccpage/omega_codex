import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.ConstantTerms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section four
variable {K : Type} [Field K] [NumberField K]

theorem exM {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (r : ι) (hr : ∀ a, a ≤ r) (ξ : ι → K)
    (hξ : ξ ≠ 0) : ∃ M : Matrix ι ι K, IsUnit M.det ∧ ∀ b, M r b = ξ b := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hξ
  let σ : Equiv.Perm ι := Equiv.swap r i0
  let M' : Matrix ι ι K := updateRow 1 r (fun b => ξ (σ b))
  have hlow : M'.IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := hab
    have har : a ≠ r := fun e => by rw [e] at hab'; exact absurd (hr b) (not_le.2 hab')
    simp only [M', updateRow_apply, if_neg har]
    exact Matrix.one_apply_ne (ne_of_lt hab')
  have hdet : M'.det = ξ i0 := by
    rw [det_of_isLowerTriangular _ hlow]
    simp only [M', updateRow_apply, Matrix.one_apply_eq]
    rw [Finset.prod_ite_eq' Finset.univ r (fun b => ξ (σ b))]
    simp [σ]
  refine ⟨M'.submatrix id σ, ?_, ?_⟩
  · rw [det_permute', hdet]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero ?_ hi0)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · intro b
    simp [M', σ]

theorem exγ {n : ℕ} (j : Fin n) (M : Matrix {a : Fin n // a < j} {a : Fin n // a < j} K) (hM : IsUnit M.det) :
    ∃ γ : GL (Fin n) K, R j.val γ ∧ ∀ a b : {a : Fin n // a < j}, γ.val a b = M a b := by
  let Mb : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
    if h : a < j ∧ b < j then M ⟨a, h.1⟩ ⟨b, h.2⟩ else (1 : Matrix (Fin n) (Fin n) K) a b
  have hd := Matrix.twoBlockTriangular_det Mb (fun a => a < j) (fun a ha b hb => by
    simp only [Mb, Matrix.of_apply, dif_neg (fun h : a < j ∧ b < j => ha h.1)]
    exact Matrix.one_apply_ne (fun e => by rw [e] at ha; exact ha hb))
  have h1 : Mb.toSquareBlockProp (fun a => a < j) = M := by
    ext a b; simp [Mb, toSquareBlockProp, toBlock, a.2, b.2]
  have h2 : (Mb.toSquareBlockProp fun a => ¬ a < j) = 1 := by
    ext a b
    show Mb a.1 b.1 = (1 : Matrix {a : Fin n // ¬ a < j} {a : Fin n // ¬ a < j} K) a b
    simp only [Mb, Matrix.of_apply]
    rw [dif_neg (fun h : a.1 < j ∧ b.1 < j => a.2 h.1)]
    by_cases e : a = b
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun e' => e (Subtype.ext e'))]
  rw [h1, h2, det_one, mul_one] at hd
  have hu : IsUnit Mb := (Matrix.isUnit_iff_isUnit_det _).2 (hd ▸ hM)
  refine ⟨hu.unit, ?_, ?_⟩
  · intro a b ha
    rw [IsUnit.unit_spec]
    have : ¬ a < j := by rw [Fin.lt_def]; omega
    simp [Mb, this]
  · intro a b
    rw [IsUnit.unit_spec]
    simp [Mb, a.2, b.2]

variable {n : ℕ}

def eCol (j : Fin n) : E n j.val j.val ≃ {a : Fin n // a < j} where
  toFun p := ⟨p.1.1, p.2.1⟩
  invFun a := ⟨(a.1, j), a.2, le_rfl, le_rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Fin.ext (by show j.val = p.1.2.val; have := p.2.2; omega)))
  right_inv _ := rfl

theorem columnUnipotent_eq_blockUnipotent (j : Fin n) (w : E n j.val j.val → RamanujanSelberg.Ad K) : columnUnipotent j (fun a => w ((eCol j).symm a)) = uE w := by
  apply Units.ext; ext a b
  rw [columnUnipotent_val₂, val_uE_eq_one_add_bE, Matrix.add_apply, Matrix.add_apply, columnMatrix_apply]
  congr 1
  simp only [bE, Matrix.of_apply, cv]
  by_cases hb : b = j
  · subst hb
    rw [if_pos rfl]
    by_cases ha : a < b
    · rw [dif_pos ha, dif_pos ⟨ha, le_rfl, le_rfl⟩]; rfl
    · rw [dif_neg ha, dif_neg (fun h => ha h.1)]
  · rw [if_neg hb, dif_neg (fun h => hb (Fin.ext (by omega)))]

end four
end ArtinGaloisProofs.WhittakerNonvanishing
