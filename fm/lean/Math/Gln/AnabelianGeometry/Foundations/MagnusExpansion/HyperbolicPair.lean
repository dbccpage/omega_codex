import Gln.AnabelianGeometry.Foundations.MagnusExpansion.OrthogonalLift

namespace PadicSections
namespace MagnusFiltration

open Module

variable {p : ℕ} [Fact p.Prime]

theorem exists_hyperbolic_pair_orthogonal_plane {g : ℕ} (hg : 3 ≤ g) (e : Fin 2 → SL g → ℤ_[p])
    (he : LinearIndependent (ZMod p) fun k => CoordReductionModP (e k)) :
    ∃ u v : SL g → ℤ_[p], SurfaceSymplecticForm u v = 1 ∧ (∀ k, SurfaceSymplecticForm (e k) u = 0) ∧
      ∀ k, SurfaceSymplecticForm (e k) v = 0 := by
  classical
  let X1 : SL g := (⟨1, by omega⟩, true)
  let X2 : SL g := (⟨1, by omega⟩, false)
  let j : Fin 2 → SL g := ![X1, X2]
  have hj : Function.Injective j := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [j, X1, X2]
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
  have hkey : ∃ b b', b ≠ X1 ∧ b ≠ X2 ∧ b' ≠ X1 ∧ b' ≠ X2 ∧
      IsUnit (SurfaceSymplecticForm (d b) (d b')) := by
    by_contra hne
    have h0 : ∀ b b', b ≠ X1 → b ≠ X2 → b' ≠ X1 → b' ≠ X2 → SurfaceSymplecticForm (db b) (db b') = 0 := by
      intro b b' h1 h2 h3 h4
      by_contra hz
      rw [← toZMod_surfaceSymplecticForm] at hz
      exact hne ⟨b, b', h1, h2, h3, h4, padicInt_isUnit_of_toZMod_ne_zero hz⟩
    have hform : ∀ b, b ≠ X1 → b ≠ X2 →
        db b = SurfaceSymplecticForm (db b) (db X1) • cb X1 + SurfaceSymplecticForm (db b) (db X2) • cb X2 := by
      intro b h1 h2
      rw [← sub_eq_zero]
      apply surfaceForm_nondegenerate
      intro y
      obtain ⟨s, hs⟩ := exists_sum_smul_eq_of_linearIndependent db hdbl y
      rw [← hs, surfaceSymplecticForm_sum_smul_right]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [surfaceSymplecticForm_sub_left, surfaceSymplecticForm_add_left, surfaceSymplecticForm_smul_left, surfaceSymplecticForm_smul_left, hdb, hdb]
      by_cases e1 : b' = X1
      · subst e1
        have : X2 ≠ X1 := by simp [X1, X2]
        simp [this]
      · by_cases e2 : b' = X2
        · subst e2
          simp [Ne.symm e1]
        · simp [e1, e2, Ne.symm e1, Ne.symm e2, h0 b b' h1 h2 e1 e2]
    let k : Fin 3 → SL g := ![(⟨0, by omega⟩, true), (⟨0, by omega⟩, false), (⟨2, by omega⟩, true)]
    have hk : Function.Injective k := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [k] at hab)
    have hk1 : ∀ i, k i ≠ X1 := by
      intro i; fin_cases i <;> simp [k, X1]
    have hk2 : ∀ i, k i ≠ X2 := by
      intro i; fin_cases i <;> simp [k, X2]
    have hf : LinearIndependent (ZMod p) (db ∘ k) := hdbl.comp k hk
    let q : Fin 2 → SL g → ZMod p := ![cb X1, cb X2]
    have hle : Submodule.span (ZMod p) (Set.range (db ∘ k)) ≤
        Submodule.span (ZMod p) (Set.range q) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [Function.comp]
      rw [hform (k i) (hk1 i) (hk2 i)]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    have h3 := finrank_span_eq_card hf
    have h4 := Submodule.finrank_mono hle
    have h5 : finrank (ZMod p) (Submodule.span (ZMod p) (Set.range q)) ≤ Fintype.card (Fin 2) :=
      finrank_range_le_card (R := ZMod p) q
    simp only [Fintype.card_fin] at h3 h5
    omega
  obtain ⟨b, b', h1, h2, h3, h4, hU⟩ := hkey
  refine ⟨d b, (↑hU.unit⁻¹ : ℤ_[p]) • d b', ?_, fun i => ?_, fun i => ?_⟩
  · rw [surfaceSymplecticForm_smul_right]
    exact hU.val_inv_mul
  · rw [← hcj i, hd]
    fin_cases i <;> simp [j, Ne.symm h1, Ne.symm h2]
  · rw [← hcj i, surfaceSymplecticForm_smul_right, hd]
    fin_cases i <;> simp [j, Ne.symm h3, Ne.symm h4]

end MagnusFiltration
end PadicSections
