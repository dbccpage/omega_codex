import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.Reduction
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
open scoped NumberField TensorProduct Topology Matrix
open NumberField Polynomial SimpleTraceFormula
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ConjugationProperness

theorem prp_centralizer_of_continuousMulEquiv {H H' : Type} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H'] (e : H ≃ₜ* H') (γ : H)
    (h : IsTwistedConjProperMod (Subgroup.centralizer {e γ}).subtype id (e γ)) : IsTwistedConjProperMod (Subgroup.centralizer {γ}).subtype id γ := by
  intro Q hQ
  obtain ⟨Q', hQ', h'⟩ := h (e '' Q) (hQ.image e.continuous)
  refine ⟨e.symm '' Q', hQ'.image e.symm.continuous, fun x hx => ?_⟩
  obtain ⟨t, q, hq, he⟩ := h' (e x) ⟨_, hx, by simp [map_mul, map_inv]⟩
  refine ⟨⟨e.symm t, ?_⟩, e.symm q, ⟨q, hq, rfl⟩, ?_⟩
  · rw [Subgroup.mem_centralizer_singleton_iff]
    have := Subgroup.mem_centralizer_singleton_iff.1 t.2
    apply e.injective; simpa using this
  · apply e.injective; simpa using he

theorem prp_centralizer_coe_of_forall_mem {H : Type} [Group H] [TopologicalSpace H] (S : Subgroup H) (hS : ∀ x, x ∈ S) (g : S)
    (h : IsTwistedConjProperMod (Subgroup.centralizer {g}).subtype id g) : IsTwistedConjProperMod (Subgroup.centralizer {(g : H)}).subtype id (g : H) := by
  intro Q hQ
  have hr : Set.range ((↑) : S → H) = Set.univ := Set.eq_univ_of_forall fun x => ⟨⟨x, hS x⟩, rfl⟩
  obtain ⟨Q', hQ', h'⟩ := h _ (Topology.IsInducing.subtypeVal.isCompact_preimage (hr ▸ isClosed_univ) hQ)
  refine ⟨(↑) '' Q', hQ'.image continuous_subtype_val, fun x hx => ?_⟩
  obtain ⟨t, q, hq, he⟩ := h' ⟨x, hS x⟩ (by simpa using hx)
  refine ⟨⟨t.1, ?_⟩, q, ⟨q, hq, rfl⟩, by simpa using congrArg Subtype.val he⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 t.2)

theorem matrix_centralizer_proper : MatrixCentralizerProper := by
  intro hT hS E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn ⟨M⟩ γ hγ
  have ap := (SimpleTraceFormula.ap hT SimpleTraceFormula.conjugationProperFinitePlace_holds E (2 * n + 1) (by omega)).1
  have hmin : (M.α γ.val).charpoly = minpoly E γ.val := by
    rw [← minpoly.algEquiv_eq M.α γ.val]
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (Matrix.charpoly_monic _) (Matrix.minpoly_dvd_charpoly _) ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, minpoly.algEquiv_eq, hγ.2]
  have hsep : (M.α γ.val).charpoly.Separable := hmin ▸ hγ.1
  have h0 : (M.α γ.val).charpoly.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]; intro h
    have hd := Matrix.det_eq_sign_charpoly_coeff (M.α γ.val); rw [h, mul_zero] at hd
    have : IsUnit (M.α γ.val) := γ.isUnit.map M.α
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero hd
  let g : FiniteAdelicGLAwayFrom₂ (2 * n + 1) (∅ : Finset (Pl E)) := ⟨M.e (rat γ), by simp [FiniteAdelicGLAwayFrom₂]⟩
  have hcp : HasCharpolyAwayFrom ∅ g.1 (M.α γ.val).charpoly := fun w _ => by
    have : (cp w g.1).val = (M.α γ.val).map (algebraMap E (Fv E w)) := by
      ext i j; simp [cp, g, M.rat_e]; rfl
    rw [this, Matrix.charpoly_map]
  exact prp_centralizer_of_continuousMulEquiv M.e (rat γ) (prp_centralizer_coe_of_forall_mem _ (fun x => by simp [FiniteAdelicGLAwayFrom₂]) g (ap ∅ _ g hsep h0 hcp).1)

end UnitaryBaseChange.ConjugationProperness
