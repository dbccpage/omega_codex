import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.NormBoundLevels.NormBound

namespace AbsoluteGrothendieck.W77.TowerExistence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.W77.FormDecomposition AbsoluteGrothendieck.W77.NormBoundLevels

theorem to_fd {F K Ω : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] (L : IntermediateField F K) (n : ℕ)
    (h : ∀ ψ : Fin n → (K →ₐ[F] Ω), ∃ i j, i ≠ j ∧ ∀ z ∈ L, ψ i z = ψ j z) : FiniteDimensional F L := by
  classical
  have h1 : ∀ E : IntermediateField F K, E ≤ L → FiniteDimensional F E → Module.finrank F E < n := by
    intro E hE _
    by_contra hc
    rw [not_lt, ← AlgHom.card F E Ω] at hc
    let φ : Fin n ↪ (E →ₐ[F] Ω) := (Fin.castLEEmb hc).trans (Fintype.equivFin _).symm.toEmbedding
    haveI : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
    choose ψ hψ using fun i => IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := F) (L := E) (M := Ω)
      (E := K) (φ i)
    obtain ⟨i, j, a, b⟩ := h ψ
    refine a (φ.injective ?_)
    rw [← hψ, ← hψ]
    exact AlgHom.ext fun z => b z (hE z.2)
  obtain ⟨E, ⟨hE, hE'⟩, hmax⟩ : ∃ E : IntermediateField F K,
      (E ≤ L ∧ FiniteDimensional F E) ∧ ∀ E' : IntermediateField F K, E' ≤ L → FiniteDimensional F E' →
        Module.finrank F E' ≤ Module.finrank F E := by
    let P : ℕ → Prop := fun m => ∃ E : IntermediateField F K, (E ≤ L ∧ FiniteDimensional F E) ∧ Module.finrank F E = m
    have h0 : P (Nat.findGreatest P n) := Nat.findGreatest_spec (m := Module.finrank F (⊥ : IntermediateField F K))
      (h1 ⊥ bot_le inferInstance).le ⟨⊥, ⟨bot_le, inferInstance⟩, rfl⟩
    obtain ⟨E, a, b⟩ := h0
    exact ⟨E, a, fun E' c d => b ▸ Nat.le_findGreatest (h1 E' c d).le ⟨E', ⟨c, d⟩, rfl⟩⟩
  have : E = L := le_antisymm hE fun z hz => by
    haveI := IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    have e := IntermediateField.eq_of_le_of_finrank_le (le_sup_left : E ≤ E ⊔ IntermediateField.adjoin F {z})
      (hmax _ (sup_le hE (IntermediateField.adjoin_simple_le_iff.2 hz)) inferInstance)
    rw [e]
    exact (le_sup_right : _ ≤ E ⊔ IntermediateField.adjoin F {z}) (IntermediateField.mem_adjoin_simple_self F z)
  exact this ▸ hE'

theorem to_alg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : IntermediateField k Ω)
    (hR : Algebra.trdeg k R = 1) {x z : Ω} (hx : x ∈ R) (hz : z ∈ R) (ht : Transcendental k x) :
    IsAlgebraic (Algebra.adjoin k {x}) z := by
  by_contra hc
  have h1 : AlgebraicIndependent k fun o : Option Unit => o.elim z fun _ => x :=
    (algebraicIndependent_unique_type_iff.2 ht).option_iff_transcendental z |>.2 (by rwa [Set.range_const])
  have h2 : AlgebraicIndependent k fun o : Option Unit => (o.elim ⟨z, hz⟩ fun _ => ⟨x, hx⟩ : R) :=
    AlgebraicIndependent.of_comp R.val (by convert h1 with o; cases o <;> rfl)
  have h3 := h2.cardinalMk_le_trdeg
  rw [hR] at h3
  norm_num at h3

end
end AbsoluteGrothendieck.W77.TowerExistence
