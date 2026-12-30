import Mathlib

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_sum_algebraMap_mul_coeff_mem (F₀ : Subfield F) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀)
    (L : IntermediateField K Ω) (hL : ∀ c ∈ L, IsIntegral K c) {e : F}
    (he : e ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap Ω F '' (L : Set Ω))) :
    ∃ (n : ℕ) (f : Fin n → F) (c : Fin n → Ω), (∀ i, f i ∈ F₀) ∧ (∀ i, c i ∈ L) ∧
      e = ∑ i, algebraMap Ω F (c i) * f i := by
  classical
  let iK0 : Algebra K F₀ := ((algebraMap K F).codRestrict F₀ hK0).toAlgebra
  haveI : IsScalarTower K F₀ F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let G : Set F := algebraMap Ω F '' (L : Set Ω)
  let T : Subalgebra F₀ F := Algebra.adjoin F₀ G
  have hint : T ≤ integralClosure F₀ F := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    have h1 : IsIntegral K (algebraMap Ω F c) := (hL c hc).map (IsScalarTower.toAlgHom K Ω F)
    exact h1.tower_top
  let T' : Subfield F :=
    { T.toSubring with
      inv_mem' := fun x hx =>
        T.inv_mem_of_algebraic (x := ⟨x, hx⟩) (IsIntegral.isAlgebraic (hint hx)) }
  have hcl : Subfield.closure ((F₀ : Set F) ∪ G) ≤ T' := by
    rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact T.algebraMap_mem (⟨y, hy⟩ : F₀)
    · exact Algebra.subset_adjoin hy
  have heT : e ∈ Subalgebra.toSubmodule T := hcl he
  rw [Algebra.adjoin_eq_span] at heT
  have hG : (Submonoid.closure G : Set F) ⊆ G := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem z hz => exact hz
    | one => exact ⟨1, L.one_mem, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' * b', L.mul_mem ha' hb', map_mul _ _ _⟩
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 heT
  choose c hc hcg using fun i => hG (g i).2
  refine ⟨n, fun i => (f i : F), c, fun i => (f i).2, hc, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcg i, Algebra.smul_def, mul_comm]
  rfl

end PadicSections.G.ThetaVarieties
