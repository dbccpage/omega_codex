import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.KernelFormEquivariant
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

section idx
variable {V : Type} [Zero V] {q q' : ℕ}

def SplitVectorFamily (e' : Fin q → V) (u : Fin q' → V) : Fin (q + q') → V × V := fun k =>
  if h : k.val < q then (e' ⟨k.val, h⟩, 0) else (0, u ⟨k.val - q, by have := k.isLt; omega⟩)

def SplitVectorFamilySucc (e' : Fin q → V) (U : Fin (q' + 1) → V) : Fin (q + q' + 1) → V × V := fun k =>
  if h : k.val < q then (e' ⟨k.val, h⟩, 0) else (0, U ⟨k.val - q, by have := k.isLt; omega⟩)

def ConcatenatedVectors {n : ℕ} (U : Fin (q' + 1) → V) (W : Fin n → V × V) : Fin (n + 1 + q') → V × V := fun k =>
  if h : k.val < n then W ⟨k.val, h⟩ else (0, U ⟨k.val - n, by have := k.isLt; omega⟩)

lemma Vd_add_index (e' : Fin q → V) (U : Fin (q' + 1) → V) (k : Fin (q' + 1)) :
    SplitVectorFamilySucc e' U ⟨q + k.val, by omega⟩ = (0, U k) := by
  simp only [SplitVectorFamilySucc, show ¬ (q + k.val < q) by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]

lemma Vd_lower_index (e' : Fin q → V) (U : Fin (q' + 1) → V) (i : Fin q) :
    SplitVectorFamilySucc e' U ⟨i.val, by omega⟩ = (e' i, 0) := by
  simp only [SplitVectorFamilySucc, i.isLt, dif_pos]

lemma R1 (e' : Fin q → V) (U : Fin (q' + 1) → V) (k : Fin (q' + 1)) :
    Fin.removeNth (⟨q + k.val, by omega⟩ : Fin (q + q' + 1)) (SplitVectorFamilySucc e' U) = SplitVectorFamily e' (Fin.removeNth k U) := by
  funext i
  simp only [Fin.removeNth, SplitVectorFamilySucc, SplitVectorFamily]
  have hv := succAbove_val (⟨q + k.val, by omega⟩ : Fin (q + q' + 1)) i
  simp only [Fin.val_mk] at hv
  by_cases hi : i.val < q
  · have h1 : ((⟨q + k.val, by omega⟩ : Fin (q + q' + 1)).succAbove i).val < q := by
      rw [hv]; split_ifs <;> omega
    rw [dif_pos h1, dif_pos hi]
    congr 2
    apply Fin.ext
    simp only [hv, Fin.val_mk]
    split_ifs <;> omega
  · have h1 : ¬ ((⟨q + k.val, by omega⟩ : Fin (q + q' + 1)).succAbove i).val < q := by
      rw [hv]; split_ifs <;> omega
    rw [dif_neg h1, dif_neg hi]
    congr 2
    apply Fin.ext
    simp only [succAbove_val, hv, Fin.val_mk]
    split_ifs <;> omega

lemma R2 {n : ℕ} (e' : Fin (n + 1) → V) (U : Fin (q' + 1) → V) (i : Fin (n + 1)) :
    ConcatenatedVectors U (Fin.removeNth i (fun j => (e' j, (0 : V)))) =
      Fin.removeNth (⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1)) (SplitVectorFamilySucc e' U) := by
  funext k
  simp only [Fin.removeNth, SplitVectorFamilySucc, ConcatenatedVectors]
  have hv := succAbove_val (⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1)) k
  simp only [Fin.val_mk] at hv
  by_cases hk : k.val < n
  · have h1 : ((⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1)).succAbove k).val < n + 1 := by
      rw [hv]; split_ifs <;> omega
    rw [dif_pos hk, dif_pos h1]
    congr 2
    apply Fin.ext
    simp only [succAbove_val, hv, Fin.val_mk]
  · have h1 : ¬ ((⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1)).succAbove k).val < n + 1 := by
      rw [hv]; split_ifs <;> omega
    rw [dif_neg hk, dif_neg h1]
    congr 2
    apply Fin.ext
    simp only [hv, Fin.val_mk]
    split_ifs <;> omega

lemma sum_split (g : Fin (q + q' + 1) → ℂ) :
    ∑ i, g i = ∑ i : Fin q, g ⟨i.val, by omega⟩ + ∑ k : Fin (q' + 1), g ⟨q + k.val, by omega⟩ := by
  have := Fin.sum_univ_add (a := q) (b := q' + 1) (fun i => g (Fin.cast (by omega) i))
  simp only [Fin.cast, Fin.coe_castAdd, Fin.coe_natAdd] at this
  rw [← this]
  exact (Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => rfl))

end idx
end ArtinGaloisProofs.RayFormClosedness
