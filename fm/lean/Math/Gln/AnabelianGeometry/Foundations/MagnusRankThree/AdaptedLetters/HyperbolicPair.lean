import Gln.AnabelianGeometry.Foundations.MagnusExpansion.OrthogonalLift

namespace PadicSections
namespace MagnusRankThree

open Module MagnusFiltration

variable {p : ℕ} [Fact p.Prime]

theorem exists_hyperbolic_pair_orthogonal_three {g : ℕ} (hg : 4 ≤ g) (e : Fin 3 → SL g → ℤ_[p])
    (he : LinearIndependent (ZMod p) fun k => CoordReductionModP (e k)) :
    ∃ u v : SL g → ℤ_[p], SurfaceSymplecticForm u v = 1 ∧ (∀ k, SurfaceSymplecticForm (e k) u = 0) ∧
      ∀ k, SurfaceSymplecticForm (e k) v = 0 := by
  classical
  let X1 : SL g := (⟨1, by omega⟩, true)
  let X2 : SL g := (⟨1, by omega⟩, false)
  let X3 : SL g := (⟨2, by omega⟩, true)
  have d12 : X1 ≠ X2 := by simp [X1, X2]
  have d13 : X1 ≠ X3 := by simp [X1, X3]
  have d23 : X2 ≠ X3 := by simp [X2, X3]
  let j : Fin 3 → SL g := ![X1, X2, X3]
  have hj : Function.Injective j := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [j, X1, X2, X3] at hab)
  obtain ⟨cb, hcb, hcbj⟩ := exists_linearIndependent_extend_injective (card_letters_eq_finrank (p := p) g) _ he j hj
  obtain ⟨c, hc, hcj⟩ := exists_lift_family_mod_p_extending cb e j hj (fun i => (hcbj i).symm)
  have hcl : LinearIndependent (ZMod p) fun a => CoordReductionModP (c a) := by
    simpa [hc] using hcb
  obtain ⟨d, hd⟩ := exists_surfaceForm_dual_family c hcl
  let db : SL g → SL g → ZMod p := fun b => CoordReductionModP (d b)
  have hdb : ∀ a b, SurfaceSymplecticForm (cb a) (db b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hc a, ← toZMod_surfaceSymplecticForm, hd]
    split_ifs <;> simp
  have hdbl : LinearIndependent (ZMod p) db := by
    rw [Fintype.linearIndependent_iff]
    intro y hy b
    have h1 := congrArg (SurfaceSymplecticForm (cb b)) hy
    rw [surfaceSymplecticForm_sum_smul_right, surfaceSymplecticForm_zero_right] at h1
    simpa [hdb] using h1
  have hkey : ∃ b b', b ≠ X1 ∧ b ≠ X2 ∧ b ≠ X3 ∧ b' ≠ X1 ∧ b' ≠ X2 ∧ b' ≠ X3 ∧
      IsUnit (SurfaceSymplecticForm (d b) (d b')) := by
    by_contra hne
    have h0 : ∀ b b', b ≠ X1 → b ≠ X2 → b ≠ X3 → b' ≠ X1 → b' ≠ X2 → b' ≠ X3 →
        SurfaceSymplecticForm (db b) (db b') = 0 := by
      intro b b' h1 h2 h3 h4 h5 h6
      by_contra hz
      rw [← toZMod_surfaceSymplecticForm] at hz
      exact hne ⟨b, b', h1, h2, h3, h4, h5, h6, padicInt_isUnit_of_toZMod_ne_zero hz⟩
    have hform : ∀ b, b ≠ X1 → b ≠ X2 → b ≠ X3 →
        db b = SurfaceSymplecticForm (db b) (db X1) • cb X1 + SurfaceSymplecticForm (db b) (db X2) • cb X2 +
          SurfaceSymplecticForm (db b) (db X3) • cb X3 := by
      intro b h1 h2 h3
      rw [← sub_eq_zero]
      apply surfaceForm_nondegenerate
      intro y
      obtain ⟨s, hs⟩ := exists_sum_smul_eq_of_linearIndependent db hdbl y
      rw [← hs, surfaceSymplecticForm_sum_smul_right]
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp only [surfaceSymplecticForm_sub_left, surfaceSymplecticForm_add_left, surfaceSymplecticForm_smul_left, hdb]
      by_cases e1 : b' = X1
      · subst e1
        simp [d12, d13, Ne.symm d12, Ne.symm d13]
      · by_cases e2 : b' = X2
        · subst e2
          simp [d12, d23, Ne.symm d12, Ne.symm d23]
        · by_cases e3 : b' = X3
          · subst e3
            simp [d13, d23, Ne.symm d13, Ne.symm d23]
          · simp [e1, e2, e3, Ne.symm e1, Ne.symm e2, Ne.symm e3, h0 b b' h1 h2 h3 e1 e2 e3]
    let k : Fin 4 → SL g := ![(⟨0, by omega⟩, true), (⟨0, by omega⟩, false), (⟨2, by omega⟩, false),
      (⟨3, by omega⟩, true)]
    have hk : Function.Injective k := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [k] at hab)
    have hk1 : ∀ i, k i ≠ X1 := by
      intro i; fin_cases i <;> simp [k, X1]
    have hk2 : ∀ i, k i ≠ X2 := by
      intro i; fin_cases i <;> simp [k, X2]
    have hk3 : ∀ i, k i ≠ X3 := by
      intro i; fin_cases i <;> simp [k, X3]
    have hf : LinearIndependent (ZMod p) (db ∘ k) := hdbl.comp k hk
    let q : Fin 3 → SL g → ZMod p := ![cb X1, cb X2, cb X3]
    have hle : Submodule.span (ZMod p) (Set.range (db ∘ k)) ≤
        Submodule.span (ZMod p) (Set.range q) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [Function.comp]
      rw [hform (k i) (hk1 i) (hk2 i) (hk3 i)]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
    have h3 := finrank_span_eq_card hf
    have h4 := Submodule.finrank_mono hle
    have h5 : finrank (ZMod p) (Submodule.span (ZMod p) (Set.range q)) ≤ Fintype.card (Fin 3) :=
      finrank_range_le_card (R := ZMod p) q
    simp only [Fintype.card_fin] at h3 h5
    omega
  obtain ⟨b, b', h1, h2, h3, h4, h5, h6, hU⟩ := hkey
  refine ⟨d b, (↑hU.unit⁻¹ : ℤ_[p]) • d b', ?_, fun i => ?_, fun i => ?_⟩
  · rw [surfaceSymplecticForm_smul_right]
    exact hU.val_inv_mul
  · rw [← hcj i, hd]
    fin_cases i <;> simp [j, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · rw [← hcj i, surfaceSymplecticForm_smul_right, hd]
    fin_cases i <;> simp [j, Ne.symm h4, Ne.symm h5, Ne.symm h6]

end MagnusRankThree
end PadicSections
