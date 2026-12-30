import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false

open scoped IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace ArtinGaloisProofs.desc
variable {p : ℕ} [Fact p.Prime]

theorem def_fld_mat {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) (A : Γ p → Matrix ι ι (Qp p))
    (hm : ∀ a ∈ H, ∀ b ∈ H, A (a * b) = A a * A b) (hcA : ContinuousOn A H) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ a b, A g a b ∈ E := by
  let j : Qb →+* Qp p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Qp p)).toRingHom
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc : Continuous fun g : H => A g := hcA.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : H | ∀ a b, A g a b ∈ ℚ_[p]⟮j y⟯}) (fun y => by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hcl : IsClosed (ℚ_[p]⟮j y⟯ : Set (Qp p)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[p]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage (hc.matrix_elem a b)) (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : ι × ι => A g c.1 c.2
      obtain ⟨y, rfl⟩ := LarsenPink.cofinal j E
      exact Set.mem_iUnion.2 ⟨y, fun a b => hE (a, b)⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : T × ι × ι => A c.1 c.2.1 c.2.2
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (j y))
  refine ⟨E ⊔ ℚ_[p]⟮j y⟯, inferInstance, fun g hg a b => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : A g = A x * A (x⁻¹ * ⟨g, hg⟩ : H) := by
    rw [← hm _ x.2 _ (Subtype.prop _)]; simp
  rw [e, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem ((le_sup_left : E ≤ _) (hE (⟨x, hx⟩, a, c)))
    ((le_sup_right : _ ≤ E ⊔ _) (h2 c b))

end ArtinGaloisProofs.desc
