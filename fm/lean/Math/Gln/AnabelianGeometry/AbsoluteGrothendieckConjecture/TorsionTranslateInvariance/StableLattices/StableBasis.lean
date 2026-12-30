import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.StableComplement

namespace AbsoluteGrothendieck.W72.Sex
open Submodule

section
variable {K : Type} [NormedField K] {E : Type} [AddCommGroup E] [Module K E]

theorem mul_eq_one_of_inverse_matrices_in_basis {N : ℕ} {c : Fin N → E} (hc : LinearIndependent K c) (F F' : E →ₗ[K] E)
    (hFF : ∀ x, F' (F x) = x) (A A' : Matrix (Fin N) (Fin N) K) (hA : ∀ l, F (c l) = ∑ j, A l j • c j)
    (hA' : ∀ l, F' (c l) = ∑ j, A' l j • c j) : A * A' = 1 := by
  ext l k
  have key : ∑ k, ((A * A') l k - (1 : Matrix (Fin N) (Fin N) K) l k) • c k = 0 := by
    have h1 : c l = ∑ k, (A * A') l k • c k := by
      calc c l = F' (F (c l)) := (hFF _).symm
        _ = ∑ j, A l j • ∑ k, A' j k • c k := by rw [hA, map_sum]; simp only [map_smul, hA']
        _ = ∑ k, (A * A') l k • c k := by
          simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
          exact Finset.sum_comm
    have h2 : c l = ∑ k, (1 : Matrix (Fin N) (Fin N) K) l k • c k := by
      simp [Matrix.one_apply]
    simp only [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
  have := Fintype.linearIndependent_iff.mp hc _ key k
  exact sub_eq_zero.mp this

variable [CharZero K] {G : Type} [Group G] [Fintype G] [DecidableEq G] {ρ : G →* Module.End K E}

theorem exists_stable_basis_block_matrices {Pr : E → Prop} (hC : actionClosedPredicate ρ Pr) {N : ℕ} (z : Fin N → E) (hz : LinearIndependent K z)
    (hzP : ∀ i, Pr (z i)) (hPW : ∀ x, Pr x → x ∈ span K (Set.range z)) {n : ℕ} (b0 : Fin n → E)
    (hb0 : LinearIndependent K b0) (hb0P : ∀ j, Pr (b0 j)) (hfix : ∀ g j, ρ g (b0 j) = b0 j) :
    ∃ (c : Fin N → E) (ι : Fin n ↪ Fin N), (∀ j, c (ι j) = b0 j) ∧ LinearIndependent K c ∧
      (∀ l, Pr (c l)) ∧ ∀ g, ∃ A A' : Matrix (Fin N) (Fin N) K, (∀ l j, ‖A l j‖ ≤ 1) ∧
        (∀ l j, ‖A' l j‖ ≤ 1) ∧ A * A' = 1 ∧ A' * A = 1 ∧
        (∀ l j, (l ∈ Set.range ι ↔ j ∉ Set.range ι) → A l j = 0) ∧ ∀ l, ρ g (c l) = ∑ j, A l j • c j := by
  classical
  obtain ⟨J, hJ, f, ι0, T, hf0, hfli, hfsp, hfP, hιT, hTfix, hTc⟩ := exists_basis_fixed_and_stable_complement hC z hzP hPW b0 hb0 hb0P hfix
  have hcard : Fintype.card J = N := by
    have h1 := finrank_span_eq_card hfli
    have h2 := finrank_span_eq_card hz
    rw [hfsp] at h1
    rw [← h1, h2, Fintype.card_fin]
  let e : J ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let c : Fin N → E := f ∘ e.symm
  let ι : Fin n ↪ Fin N := ι0.trans e.toEmbedding
  let T' : Set (Fin N) := {l | e.symm l ∈ T}
  have hιT' : Set.range ι ⊆ T' := by
    rintro _ ⟨j, rfl⟩
    show e.symm (e (ι0 j)) ∈ T
    rw [Equiv.symm_apply_apply]
    exact hιT ⟨j, rfl⟩
  have hrow : ∀ (g : G) (l : Fin N), ∃ a : Fin N → K, (∀ j, ‖a j‖ ≤ 1) ∧
      (l ∈ T' → ∀ j, j ≠ l → a j = 0) ∧ (l ∉ T' → ∀ j ∈ T', a j = 0) ∧ ρ g (c l) = ∑ j, a j • c j := by
    intro g l
    by_cases hl : l ∈ T'
    · refine ⟨Pi.single l 1, fun j => ?_, fun _ j hj => by simp [hj], fun h => absurd hl h, ?_⟩
      · by_cases hj : j = l
        · subst hj; simp
        · simp [hj]
      · rw [show ρ g (c l) = c l from hTfix _ hl g]
        simp [Pi.single_apply]
    · obtain ⟨la, hla, hlaT, heq⟩ := hTc (e.symm l) hl g
      refine ⟨fun j => la (e.symm j), fun j => hla _, fun h => absurd h hl, fun _ j hj => hlaT _ hj, ?_⟩
      show ρ g (f (e.symm l)) = ∑ j, la (e.symm j) • f (e.symm j)
      rw [heq]
      exact (e.symm.sum_comp (fun j' => la j' • f j')).symm
  have hmat : ∀ g : G, ∃ A : Matrix (Fin N) (Fin N) K, (∀ l j, ‖A l j‖ ≤ 1) ∧
      (∀ l j, (l ∈ Set.range ι ↔ j ∉ Set.range ι) → A l j = 0) ∧ ∀ l, ρ g (c l) = ∑ j, A l j • c j := by
    intro g
    choose a ha1 ha2 ha3 ha4 using hrow g
    refine ⟨Matrix.of a, fun l j => ha1 l j, fun l j hlj => ?_, fun l => ha4 l⟩
    show a l j = 0
    by_cases hl : l ∈ Set.range ι
    · have hj : j ∉ Set.range ι := hlj.mp hl
      exact ha2 l (hιT' hl) j (fun h => hj (h ▸ hl))
    · have hj : j ∈ Set.range ι := by
        by_contra hj; exact hl (hlj.mpr hj)
      by_cases hl' : l ∈ T'
      · exact ha2 l hl' j (fun h => hl (h ▸ hj))
      · exact ha3 l hl' j (hιT' hj)
  have hcli : LinearIndependent K c := hfli.comp e.symm e.symm.injective
  refine ⟨c, ι, fun j => by simp [c, ι, hf0], hcli, fun l => hfP _, fun g => ?_⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := hmat g
  obtain ⟨A', hA'1, -, hA'3⟩ := hmat g⁻¹
  have i1 : ∀ x, ρ g⁻¹ (ρ g x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have i2 : ∀ x, ρ g (ρ g⁻¹ x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  exact ⟨A, A', hA1, hA'1, mul_eq_one_of_inverse_matrices_in_basis hcli _ _ i1 A A' hA3 hA'3, mul_eq_one_of_inverse_matrices_in_basis hcli _ _ i2 A' A hA'3 hA3, hA2, hA3⟩

end
end AbsoluteGrothendieck.W72.Sex
