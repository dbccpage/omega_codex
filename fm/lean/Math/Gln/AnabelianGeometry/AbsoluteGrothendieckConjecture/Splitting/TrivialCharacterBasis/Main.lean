import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.AdaptedBasis

namespace AbsoluteGrothendieck.WeightTowerSplitting.Cons
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Ext MvPowerSeries Matrix Module
open AbsoluteGrothendieck.L0 (dZ form)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section

theorem co_cons (p : ℕ) [Fact p.Prime] : co_Cut p := by
  classical
  rintro A act hA hP ⟨g0, m0, hg0, hJ0, hm0⟩
  choose e he using fun k : Fin A.h => ex_d_onto hA (ν := X k) (by simp)
  obtain ⟨q, m, c, hJ, hli, hsp, hρ⟩ := co_m hA he hg0 hJ0 hm0
  have hpp := co_perp hA hli hsp
  obtain ⟨t, w, hw, hli2, hsp2⟩ := co_ext (co_v A) m hli {w | ∀ j, A.b w (m j) = 0}
  obtain ⟨d1, d2, d3⟩ := co_dim hA hP he
  have hW : Submodule.span ℂ_[p] (Set.range (co_v A ∘ Sum.elim m w)) = A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x | x, rfl⟩
      · exact Submodule.mem_sup_left (hsp ▸ Submodule.subset_span ⟨x, rfl⟩)
      · exact Submodule.mem_sup_right (hpp ▸ Submodule.subset_span ⟨_, hw x, rfl⟩)
    · refine sup_le ?_ (hpp ▸ Submodule.span_le.2 hsp2)
      rw [← hsp]
      exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨Sum.inl x, rfl⟩)
  have c1 := finrank_span_eq_card hli
  have c2 := finrank_span_eq_card hli2
  rw [hsp, Fintype.card_fin] at c1
  rw [hW, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at c2
  have c3 : finrank ℂ_[p] (A.radicalAt 1) ≤ finrank ℂ_[p] (A.SpanOfValuesAt 1) := Submodule.finrank_mono inf_le_left
  have hdw : ∀ i, A.d (w i) = 0 := by
    intro i
    have h1 : A.b (w i) (g0 • A.ρ) = 0 := by
      rw [hρ]
      refine Finset.sum_induction _ (fun x => A.b (w i) x = 0) (fun a b ha hb => ?_) (ap_b_zero_right A _)
        (fun j _ => ?_)
      · rw [ap_b_add_right, ha, hb, add_zero]
      · rw [ap_b_smul_right, hw i j, mul_zero]
    rw [ap_b_smul_right, hA.2.2.2.1] at h1
    refine neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left fun h => hg0 ?_)
    rw [ap_inv_eq_zero.1 h, map_zero]
  let f : (Fin q ⊕ Fin t) ⊕ Fin A.h → A.P := Sum.elim (Sum.elim m w) e
  have hli3 : LinearIndependent ℂ_[p] (co_v A ∘ f) := by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    rw [Fintype.sum_sum_type] at ha
    have h1 : ∀ l, a (Sum.inr l) = 0 := by
      intro l
      have h2 := congrArg (co_x A l ⬝ᵥ ·) ha
      have h3 : ∀ x, co_x A l ⬝ᵥ (co_v A ∘ f) (Sum.inl x) = 0 := fun x =>
        d3 l _ (hW ▸ Submodule.subset_span ⟨x, rfl⟩)
      have h4 : ∀ k, co_x A l ⬝ᵥ (co_v A ∘ f) (Sum.inr k) = if l = k then 1 else 0 := latticeForm_dotProduct_eq_ite he l
      simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, h3, h4, dotProduct_zero] at h2
      simpa using h2
    simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at ha
    rintro (x | x)
    · exact Fintype.linearIndependent_iff.1 hli2 (fun x => a (Sum.inl x)) ha x
    · exact h1 x
  let τ : Fin A.R ≃ (Fin q ⊕ Fin t) ⊕ Fin A.h := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨g, π, hg, hπ, hv⟩ := co_coord f τ
  obtain ⟨σ, hσ⟩ := GenericRank₂.minor_field hli
  have hel : ∀ ζ : Fin A.h → ℂ_[p], Sum.elim (fun j r => ev p ζ (m j r)) (fun i r => ev p ζ (w i r)) =
      fun x r => ev p ζ (Sum.elim m w x r) := fun ζ => funext fun x => by cases x <;> rfl
  refine ⟨q, t, m, w, e, Matrix.of fun l => π (Sum.inr l), g, inv p A.h (Matrix.of fun i j => m i (σ j)).det,
    by omega, by unfold ChainFormData.kz; omega, hJ, hw, he, fun j => funext fun l => ?_, fun i => funext fun l => ?_,
    fun v => ?_, ?_, ?_, fun ζ hζ h => ?_, fun ζ hζ h => ?_, hsp, ?_, hdw, g0, c, ?_, hρ⟩
  · exact (hπ (Sum.inr l) (Sum.inl (Sum.inl j))).trans (if_neg (by simp))
  · exact (hπ (Sum.inr l) (Sum.inl (Sum.inr i))).trans (if_neg (by simp))
  · have h1 := congrArg (boundaryLinearMap A) (hv v)
    rw [map_smul, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    simp only [map_smul, boundaryLinearMap_apply, f, Sum.elim_inl, Sum.elim_inr, hdw, he, hA.2.2.2.2.2.2 _ (hJ _),
      smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · rw [hg, co_map 1 ap_tor_one]
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 (hli3.comp τ τ.injective))).ne_zero
  · rw [ap_ev_inv ap_tor_one, inv_one, co_map 1 ap_tor_one]
    exact hσ
  · rw [hg, co_map ζ hζ] at h
    have h1 := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (fun x => τ.symm (Sum.inl x))
      (τ.symm.injective.comp Sum.inl_injective)
    have h2 : ((fun i => Matrix.of (fun i j => ev p ζ (Matrix.of (fun c r => f (τ c) r) i j)) i) ∘
        fun x => τ.symm (Sum.inl x)) = fun x r => ev p ζ (Sum.elim m w x r) := by
      funext x r
      simp [f]
    rw [hel, ← h2]
    exact h1
  · rw [ap_ev_inv hζ, co_map _ (ap_tor_inv hζ)] at h
    exact GenericRank₂.linearIndependent_of_minor_det_ne_zero σ h
  · rw [hel]; exact hW
  · rw [ev_one_eq_constantCoeff₂]
    exact fun h => hg0 (PadicInt.coe_eq_zero.1 ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 h))

end
end AbsoluteGrothendieck.WeightTowerSplitting.Cons
