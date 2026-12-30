import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.IsometryFixesConstants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

noncomputable section

namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch AbsoluteGrothendieck.W72.Eta

theorem derivationKernelReduction_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : DerivationKernelReductionAtEveryPrime p := by
  classical
  intro hP hKer n
  obtain ⟨ε, ε0, ε1, εd⟩ := exists_eps_lt_prime_rpow_neg_three_mul p n
  obtain ⟨la, la0, hla⟩ := hP n ε ε0
  refine ⟨la, la0, fun g g' G G' ι φ hn hio hθ L x0 F hL D hD hF j0 y S hS hy γ hγ hγφ hγt f hf hf0 => ?_⟩
  have hle : ∀ a ∈ G'.FF, a ∈ L := fun a ha => coe_FF0_subset_FF (G'.ext hL) ha
  have hθL : ∀ m, G'.θ m ∈ L := fun m => hle _ (et_θ_mem G' m)
  have hj : ι j0 ∉ S := fun h => (hS _).1 h ⟨j0, rfl⟩
  obtain ⟨ph, h1, h2, h3⟩ := hla g' G' L x0 F hL hF (ι j0) (G'.θ (ι j0) + ∑ l ∈ S, G'.θ l * y l)
    (add_mem (hθL _) (sum_mem fun m hm => mul_mem (hθL m) (hy m hm).1)) (by
      rw [add_sub_cancel_left]
      exact ultrametric_norm_sum_le₄ _ _ la0.le fun m hm => by rw [norm_mul, et_θ_norm, one_mul]; exact (hy m hm).2.1)
  have hk : ∀ l, l ∉ Set.range ι → D l (ph.symm ⟨f, hf⟩ : L) = 0 := fun l hl =>
    derivation_eq_zero_of_automorphism_relation (G'.ext hL) hD ph (fun a => norm_eq_of_norm_sub_le_mul_lt_one ε1 (h1 a)) h2 (ι j0) _ h3 l (fun e => hl ⟨j0, e.symm⟩) (y l)
      (moved_variable_derivation_relation (G'.ext hL) hD (ι j0) y S hj (fun m hm => (hy m hm).1) l ((hS l).2 hl)
        fun m hm => (hy m hm).2.2 l ((hS l).2 hl)) (ph.symm ⟨f, hf⟩)
      (by
        have := hf0 l ((hS l).2 hl)
        rwa [show f = (ph (ph.symm ⟨f, hf⟩) : G'.CC) by rw [ph.apply_symm_apply]] at this)
  obtain ⟨a, Q, ha, hQ0, hQ, hQa, hQd⟩ := hKer g g' G G' ι φ hn hio hθ L x0 F hL D hD _ (ph.symm ⟨f, hf⟩).2 hk
  obtain ⟨o, F0, hL1, hde⟩ := GaussFieldAbelConverse.integralGeneratorDifferentBound_holds p G.CC G.C' G.FF a G.norm_p G.C'_alg
    (fun c hc => by obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc; exact gaussField_constant_mem_subfield G b)
    (by rw [G.FF_eq]; exact isClosed_closure) G.dense ⟨Q, hQ0, hQ, hQa⟩
  have hd := εd _ ((natDegree_le_of_genOver_closure G.FF a o Q F0 hQ0 hQ hQa hL1).trans (hQd.trans hF))
  have ho : ‖o‖ ≤ 1 := norm_x_le_one (G.ext hL1)
  have hFF : ∀ b ∈ G.FF, b ∈ Subfield.closure ((G.FF : Set G.CC) ∪ {a}) := fun b hb =>
    Subfield.subset_closure (Or.inl hb)
  have haL : a ∈ Subfield.closure ((G.FF : Set G.CC) ∪ {a}) := Subfield.subset_closure (Or.inr rfl)
  have hφ : Subfield.closure ((G.FF : Set G.CC) ∪ {a}) ≤ L.comap φ := by
    refine Subfield.closure_le.2 ?_
    rintro b (hb | rfl)
    · exact hle _ (gaussField_map_mem_subfield G G' φ hn hio (fun j => hθ j ▸ et_θ_mem G' _) hb)
    · show φ b ∈ L
      rw [← ha]; exact (ph.symm ⟨f, hf⟩).2
  generalize Subfield.closure ((G.FF : Set G.CC) ∪ {a}) = L1 at hL1 hFF haL hφ
  obtain ⟨j1, hj1⟩ : ∃ j1 : L1 →+* G'.CC, ∀ b : L1, j1 b = ph ⟨φ b, hφ b.2⟩ :=
    ⟨L.subtype.comp (ph.toRingHom.comp ((φ.comp L1.subtype).codRestrict L fun b => hφ b.2)), fun _ => rfl⟩
  obtain ⟨j2, hj2⟩ : ∃ j2 : L1 →+* G'.CC, ∀ b : L1, j2 b = γ (j1 b) := ⟨γ.toRingHom.comp j1, fun _ => rfl⟩
  have e1 : ∀ b : L1, ‖j1 b - φ b‖ ≤ ε * ‖(b : G.CC)‖ := fun b => by
    rw [hj1, ← hn]; exact h1 ⟨φ b, hφ b.2⟩
  have e2 : ∀ b : L1, ‖j2 b - φ b‖ ≤ ε * ‖(b : G.CC)‖ := fun b => by
    rw [hj2, ← hγφ, ← map_sub, hγ]; exact e1 b
  have hag := bounded_embeddings_agree_of_generators _ G.FF L1 G.FF_eq hFF j1 j2 ε
    (fun b => by rw [← sub_sub_sub_cancel_right _ _ (φ b)]; exact ultrametric_norm_sub_le₃ (e2 b) (e1 b)) (by
      rintro b (hb | ⟨j, hb⟩)
      · obtain ⟨c, hc⟩ := (G.memIffMemRangeEmbedding b).1 hb
        rw [hj2, hj1, h2 _ ((G'.memIffMemRangeEmbedding _).2 ⟨c, by rw [← hio, hc]⟩)]
        exact hγφ _
      · rw [hj2, hj1, h3 (ι j) _ (by rw [← hθ, hb])]
        split_ifs
        · rw [map_add, hγt, ← hθ, hγφ]
        · rw [← hθ, hγφ])
  have := embeddings_near_isometry_agree G.FF L1 o F0 hL1 ho φ hn ε0.le ε1 (hd.trans_le hde) j1 j2 e1 e2 hag ⟨a, haL⟩
  rw [hj2, hj1, show (⟨φ a, hφ haL⟩ : L) = ph.symm ⟨f, hf⟩ from Subtype.ext ha.symm, ph.apply_symm_apply] at this
  exact this

end AbsoluteGrothendieck.W80.Ker

end
