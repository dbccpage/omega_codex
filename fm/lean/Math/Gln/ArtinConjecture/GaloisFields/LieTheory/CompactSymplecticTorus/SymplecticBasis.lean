import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.QuaternionicStructure
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SymplecticDiagonalization
open ArtinGalois.AW

variable {n : ℕ} (u : Fin n → OddEuclideanSpace n)

def fam (a : Fin (2 * n + 1)) : OddEuclideanSpace n :=
  if h0 : a.val = 0 then e0 else if h : a.val ≤ n then u ⟨a.val - 1, by omega⟩
  else -quaternionicStructureMap (u ⟨2 * n - a.val, by omega⟩)

lemma fam_cases (a : Fin (2 * n + 1)) :
    (a.val = 0 ∧ fam u a = e0) ∨ (∃ k : Fin n, a.val = k.val + 1 ∧ fam u a = u k) ∨
    (∃ k : Fin n, a.val = 2 * n - k.val ∧ fam u a = -quaternionicStructureMap (u k)) := by
  have := a.isLt
  unfold fam
  by_cases h0 : a.val = 0
  · exact Or.inl ⟨h0, by rw [dif_pos h0]⟩
  · by_cases h : a.val ≤ n
    · exact Or.inr (Or.inl ⟨⟨a.val - 1, by omega⟩, by simp only; omega, by rw [dif_neg h0, dif_pos h]⟩)
    · exact Or.inr (Or.inr ⟨⟨2 * n - a.val, by omega⟩, by simp only; omega,
        by rw [dif_neg h0, dif_neg h]⟩)

lemma e0_inner_e0 : ⟪(e0 : OddEuclideanSpace n), e0⟫_ℂ = 1 := by simp [e0]

lemma e0_inner {x : OddEuclideanSpace n} (hx : x ∈ OrthogonalComplementFirstVector n) : ⟪e0, x⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx

lemma inner_e0 {x : OddEuclideanSpace n} (hx : x ∈ OrthogonalComplementFirstVector n) : ⟪x, e0⟫_ℂ = 0 := by
  rw [← inner_conj_symm, e0_inner hx, map_zero]

lemma jv_e0_eq_zero : quaternionicStructureMap (e0 : OddEuclideanSpace n) = 0 := by
  ext i
  rw [jv_apply_eq_sg_mul_conj]
  by_cases h0 : i.val = 0
  · rw [sg_eq_zero i h0, zero_mul]; rfl
  · have : rv i ≠ 0 := fun h => h0 ((rv_val_eq_zero_iff i).mp (by rw [h]; rfl))
    simp [e0, this]

lemma jv_neg_eq_neg (x : OddEuclideanSpace n) : quaternionicStructureMap (-x) = -quaternionicStructureMap x := by
  have := jv_smul_eq_conj_smul (-1) x
  simpa using this

variable (hu : ∀ a, u a ∈ OrthogonalComplementFirstVector n) (h1 : ∀ a, ⟪u a, u a⟫_ℂ = 1)
  (ho : ∀ a b, a ≠ b → ⟪u a, u b⟫_ℂ = 0) (hj : ∀ a b, ⟪u a, quaternionicStructureMap (u b)⟫_ℂ = 0)
include hu h1 ho hj

lemma fam_orth (a b : Fin (2 * n + 1)) : ⟪fam u a, fam u b⟫_ℂ = if a = b then 1 else 0 := by
  have ha' := a.isLt; have hb' := b.isLt
  have hjV : ∀ k, -quaternionicStructureMap (u k) ∈ OrthogonalComplementFirstVector n := fun k => (OrthogonalComplementFirstVector n).neg_mem (jv_mem_orthogonalComplementFirstVector _)
  rcases fam_cases u a with ⟨ha, ea⟩ | ⟨k, ha, ea⟩ | ⟨k, ha, ea⟩ <;>
  rcases fam_cases u b with ⟨hb, eb⟩ | ⟨l, hb, eb⟩ | ⟨l, hb, eb⟩ <;> rw [ea, eb]
  · rw [if_pos (Fin.ext (by omega)), e0_inner_e0]
  · rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), e0_inner (hu l)]
  · rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), e0_inner (hjV l)]
  · rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), inner_e0 (hu k)]
  · by_cases hkl : k = l
    · subst hkl; rw [if_pos (Fin.ext (by omega)), h1]
    · have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), ho k l hkl]
  · have := k.isLt; have := l.isLt
    rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), inner_neg_right, hj, neg_zero]
  · rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), inner_e0 (hjV k)]
  · have := k.isLt; have := l.isLt
    rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), inner_neg_left, ← inner_conj_symm, hj,
      map_zero, neg_zero]
  · rw [inner_neg_left, inner_neg_right, neg_neg, inner_jv_jv _ _ (hu k)]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos (Fin.ext (by omega)), h1]
    · have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      rw [if_neg (fun h => by rw [Fin.ext_iff] at h; omega), ho l k (Ne.symm hkl)]

lemma fam_form (a b : Fin (2 * n + 1)) :
    (WithLp.ofLp (fam u a)) ⬝ᵥ (DegenerateAlternatingMatrix n *ᵥ WithLp.ofLp (fam u b)) = DegenerateAlternatingMatrix n a b := by
  have ha' := a.isLt; have hb' := b.isLt
  rw [form_eq]
  simp only [DegenerateAlternatingMatrix, of_apply]
  rcases fam_cases u a with ⟨ha, ea⟩ | ⟨k, ha, ea⟩ | ⟨k, ha, ea⟩ <;>
  rcases fam_cases u b with ⟨hb, eb⟩ | ⟨l, hb, eb⟩ | ⟨l, hb, eb⟩ <;> rw [ea, eb]
  all_goals first
    | (rw [jv_e0_eq_zero, inner_zero_left, neg_zero, if_neg (by omega)])
    | skip
  · rw [if_neg (by omega), inner_e0 (jv_mem_orthogonalComplementFirstVector _), neg_zero]
  · have := k.isLt; have := l.isLt
    rw [if_neg (by omega), ← inner_conj_symm, hj, map_zero, neg_zero]
  · have := k.isLt; have := l.isLt
    rw [inner_neg_right, neg_neg, inner_jv_jv _ _ (hu k)]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos (by omega), if_pos (by rw [Fin.lt_def]; omega), h1]
    · have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      rw [if_neg (by omega), ho l k (Ne.symm hkl)]
  · rw [jv_neg_eq_neg, jv_jv_eq_neg _ (hu k), neg_neg, if_neg (by omega), inner_e0 (hu k), neg_zero]
  · have := k.isLt; have := l.isLt
    rw [jv_neg_eq_neg, jv_jv_eq_neg _ (hu k), neg_neg]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos (by omega), if_neg (by rw [Fin.lt_def]; omega), h1]
    · have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      rw [if_neg (by omega), ho k l hkl, neg_zero]
  · have := k.isLt; have := l.isLt
    rw [jv_neg_eq_neg, jv_jv_eq_neg _ (hu k), neg_neg, if_neg (by omega), inner_neg_right, hj, neg_zero,
      neg_zero]

end ArtinGaloisProofs.SymplecticDiagonalization
end
