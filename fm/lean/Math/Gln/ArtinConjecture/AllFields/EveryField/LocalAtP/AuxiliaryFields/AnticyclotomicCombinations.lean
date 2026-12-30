import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_comb {α : Type} {n : ℕ} (a : Fin n → α → ℤ_[p]) (X : Finset α) (h : X.card < n) :
    ∃ c : Fin n → ℤ_[p], c ≠ 0 ∧ ∀ x ∈ X, ∑ i, c i * a i x = 0 := by
  let e := X.equivFin
  let M : Matrix (Fin n) (Fin n) ℤ_[p] := fun r i =>
    if hr : r.val < X.card then a i (e.symm ⟨r.val, hr⟩).1 else 0
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨X.card, h⟩ fun j => by simp [M]
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv, fun x hx => ?_⟩
  have k2 : (e ⟨x, hx⟩).val < X.card := (e ⟨x, hx⟩).2
  have hk := congrFun hMv ⟨(e ⟨x, hx⟩).val, k2.trans h⟩
  have ee : e.symm ⟨(e ⟨x, hx⟩).val, k2⟩ = ⟨x, hx⟩ := by simp
  simp only [Matrix.mulVec, dotProduct, M, dif_pos k2, ee, Pi.zero_apply] at hk
  simpa [mul_comm] using hk

theorem comb_ne_zero {α ι : Type} [Fintype ι] (a : ι → α → ℤ_[p]) (g : ι → α) (h : ∀ i j, a i (g j) = 0 ↔ i ≠ j)
    (c : ι → ℤ_[p]) (hc : c ≠ 0) : ∃ j, ∑ i, c i * a i (g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  refine ⟨j, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [(h i j).2 hij, mul_zero]) (fun hj' => absurd (Finset.mem_univ j) hj')]
  exact mul_ne_zero (by simpa using hj) (fun e => (h j j).1 e rfl)

theorem Anti.comb {D : Setting p} {F' : Subgroup (𝔾 p)} {Q : Set (Place p)} {n : ℕ} {a : Fin n → 𝔾 p → ℤ_[p]}
    (h : ∀ i, Anti D F' Q (a i)) (c : Fin n → ℤ_[p]) : Anti D F' Q fun g => ∑ i, c i * a i g where
  add g hg k hk := by
    have e i := (h i).add g hg k hk
    simp only [e, mul_add, Finset.sum_add_distrib]
  cont := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).cont
  anti g hg := by
    have e i := (h i).anti g hg
    simp only [e, mul_neg, Finset.sum_neg_distrib]
  unr w hw g hg hI := by
    have e i := (h i).unr w hw g hg hI
    simp only [e, mul_zero, Finset.sum_const_zero]

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
