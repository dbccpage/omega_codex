import Mathlib

noncomputable section

open Classical

namespace PadicSections.G

open Matrix

theorem exists_maximal_minor_ne_zero {Ω : Type} [Field Ω] {ρ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    [DecidableEq ι] {g : ℕ} (A : Matrix ρ ι Ω) (hA : ∀ c, A *ᵥ c = 0 → c = 0)
    (hcard : Fintype.card ρ = Fintype.card ι + g) :
    ∃ (σ : ι → ρ) (T : Fin g → ρ), Function.Injective σ ∧ Function.Injective T ∧
      (∀ r, (∃ k, σ k = r) ∨ ∃ t, T t = r) ∧ (A.submatrix σ id).det ≠ 0 := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc; exact hA c hc
  have hrank : A.rank = Fintype.card ι := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hspan : Submodule.span Ω (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent Ω (Set.range A.row)
  rw [hspan] at hbspan
  let bb := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have hfin : Finite b := Module.Finite.finite_basis bb
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis bb, Module.finrank_fintype_fun_eq_card]
  have hsel : ∀ x : b, ∃ r, A.row r = x := fun x => hbs x.2
  choose sel hsel using hsel
  have hselinj : Function.Injective sel := fun x y h => Subtype.ext (by rw [← hsel x, ← hsel y, h])
  let e : ι ≃ b := Fintype.equivOfCardEq hcb.symm
  set σ : ι → ρ := sel ∘ e with hσ
  have hσinj : Function.Injective σ := hselinj.comp e.injective
  have hdet : (A.submatrix σ id).det ≠ 0 := by
    have hrows : (A.submatrix σ id).row = fun k => ((e k : b) : ι → Ω) := by
      funext k; rw [← hsel (e k)]; rfl
    have hli : LinearIndependent Ω (A.submatrix σ id).row := by
      rw [hrows]; exact hbli.comp e e.injective
    have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  set S : Finset ρ := Finset.univ \ Finset.univ.image σ with hS
  have hcS : S.card = g := by
    rw [hS, Finset.card_univ_sdiff, Finset.card_image_of_injective _ hσinj, Finset.card_univ, hcard]
    simp
  have hcS' : Fintype.card (Fin g) = Fintype.card S := by rw [Fintype.card_fin, Fintype.card_coe, hcS]
  let eT : Fin g ≃ S := Fintype.equivOfCardEq hcS'
  refine ⟨σ, fun t => (eT t : ρ), hσinj, fun x y h => eT.injective (Subtype.ext h), fun r => ?_, hdet⟩
  by_cases hr : ∃ k, σ k = r
  · exact Or.inl hr
  · right
    have hrS : r ∈ S := by
      rw [hS, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun h => hr ?_⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      exact ⟨k, hk⟩
    obtain ⟨t, ht⟩ := eT.surjective ⟨r, hrS⟩
    exact ⟨t, by simp only [ht]⟩

end PadicSections.G
