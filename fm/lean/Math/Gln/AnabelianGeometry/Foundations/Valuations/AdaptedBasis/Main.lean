import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.BlockResidueBasis

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem residue_eq_of_valuation_sub_lt_one {L : Type} [Field L] (B : ValuationSubring L) {x y : L} (hx : x ∈ B) (hy : y ∈ B)
    (h : B.valuation (x - y) < 1) : residueOrZero₂ B x = residueOrZero₂ B y := by
  rw [residueOrZero_of_mem B hx, residueOrZero_of_mem B hy, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact h

theorem residue_eq_zero_of_valuation_lt_one {F : Type} [Field F] (A : ValuationSubring F) {a : F}
    (h : A.valuation a < 1) : residueOrZero₂ A a = 0 := by
  have ha : a ∈ A := A.mem_of_valuation_le_one _ h.le
  rw [residueOrZero_of_mem A ha, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact h

theorem discreteValuationBlockMatrixForm_holds : DiscreteValuationBlockMatrixForm := by
  intro F L _ _ _ hfin A t S hS e hAd hSd ht0 ht1 htu hπ hfd hsum
  have hU : ∀ O ∈ S, isDiscreteWithNonunit O (algebraMap F L t) := fun O hO =>
    ⟨hSd O hO, valuation_algebraMap_lt_one_of_comap_eq A O ((hS O).1 hO) ht0 ht1⟩
  have H := isAdaptedValuationFamily_holds (A := A) (t := t) (S := S) (hS := hS) (e := e) hfd hπ ht0 hU
  let z := indexApproximatingElement (A := A) (t := t) (S := S) (hS := hS) (e := e) hfd hπ ht0 hU
  have hli := adaptedFamily_linearIndependent ht0 htu H
  have hcard : Fintype.card (TvI A S hS e) = Module.finrank F L := (card_adaptedIndex_eq_sum_ramification_mul_inertia A S hS e).trans hsum
  haveI : Nonempty (TvI A S hS e) := by
    rw [← Fintype.card_pos_iff, hcard]; exact Module.finrank_pos
  let b0 := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : ∀ x, b0 x = z x := fun x => by
    simp [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let eqv := Fintype.equivFin (TvI A S hS e)
  let b := b0.reindex eqv
  have hbj : ∀ s, b s = z (eqv.symm s) := fun s => by
    simp [b, Module.Basis.reindex_apply, hb0]
  have hentry : ∀ c r s, Algebra.leftMulMatrix b c r s =
      b0.repr (c * z (eqv.symm s)) (eqv.symm r) := by
    intro c r s
    rw [Algebra.leftMulMatrix_eq_repr_mul, hbj, Module.Basis.repr_reindex_apply]
  have hg : ∀ c x, c * z x =
      ∑ k, b0.repr (c * z x) k • z k := by
    intro c x
    conv_lhs => rw [← b0.sum_repr (c * z x)]
    simp only [hb0]
  have hcz : ∀ c, (∀ B ∈ S, c ∈ B) → ∀ x, ∀ B ∈ S, c * z x ∈ B :=
    fun c hc x B hB => B.mul_mem _ _ (hc B hB) (H.2.2.2.2.1 x B hB)
  have hA : ∀ c, (∀ B ∈ S, c ∈ B) → ∀ x k, b0.repr (c * z x) k ∈ A :=
    fun c hc x => adaptedFamily_coord_mem ht0 htu H _ (hcz c hc x) _ (hg c x)
  refine ⟨Fintype.card (TvI A S hS e), b, fun r => indexBlockNumber (eqv.symm r), tvO S e, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc r s
    rw [hentry]; exact hA c hc _ _
  · intro r; rw [tvO_indexBlockNumber]; exact nthValuationRingAbove_mem S _
  · intro O' hO'
    have hpos : ∀ O' ∈ S, 0 < residueDegreeAbove A S hS O' := by
      intro O' hO'
      letI := (residueFieldMapOver₂ A O' ((hS O').1 hO')).toAlgebra
      haveI := hfd O' hO'
      rw [residueDegreeAbove, dif_pos hO', residueDegreeOver]
      exact Module.finrank_pos
    have himg : (Finset.univ.image (fun r => indexBlockNumber (eqv.symm r))) =
        Finset.univ.image (indexBlockNumber (A := A) (S := S) (hS := hS) (e := e)) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨eqv x, by rw [Equiv.symm_apply_apply]⟩
    rw [himg]
    exact card_blockNumber_eq_ramificationIdx hpos O' hO'
  · intro c hc r s hlt
    show residueOrZero₂ A (Algebra.leftMulMatrix b c r s) = 0
    rw [hentry]
    exact residue_eq_zero_of_valuation_lt_one A (tvZero ht0 htu H c hc (eqv.symm s) _ (hg c _) (eqv.symm r) (indexBlockNumber_lt hlt))
  · intro i hO
    beta_reduce at hO ⊢
    letI := (residueFieldMapOver₂ A _ ((hS _).1 hO)).toAlgebra
    obtain ⟨β, hβ⟩ := block_residues_form_basis hfd H eqv i hO
    refine ⟨β, fun c hc => ?_⟩
    have hBA := (hS (tvO S e (indexBlockNumber (eqv.symm i)))).1 hO
    have hxB : indexValuationRing (eqv.symm i) = (tvO S e (indexBlockNumber (eqv.symm i))) := (tvO_indexBlockNumber _).symm
    have hcB : c ∈ (tvO S e (indexBlockNumber (eqv.symm i))) := hc _ hO
    have hbtB : ∀ k, indexValuationRing k = (tvO S e (indexBlockNumber (eqv.symm i))) → indexResidueLift hfd k ∈ (tvO S e (indexBlockNumber (eqv.symm i))) := fun k hk => hk ▸ H.2.2.2.2.2.2.2.1 k
    ext r s
    show residueOrZero₂ A (Algebra.leftMulMatrix b c r.1 s.1) =
      Algebra.leftMulMatrix β (residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) c) r s
    rw [hentry, Algebra.leftMulMatrix_eq_repr_mul]
    have hs2 := s.2
    have hβs := hβ s
    generalize hX : eqv.symm s.1 = xs at hs2 hβs ⊢
    have hgx := hg c xs
    have hAx := hA c hc xs
    generalize hG : b0.repr (c * z xs) = g at hgx hAx ⊢
    have hsB : indexValuationRing xs = (tvO S e (indexBlockNumber (eqv.symm i))) := (indexBlockNumber_eq.mp hs2).1.trans hxB
    have hsl : indexLevel xs = indexLevel (eqv.symm i) := (indexBlockNumber_eq.mp hs2).2
    have hres := adaptedFamily_residue_eq_block_sum ht0 htu H c hc xs g hgx
    rw [hsB] at hres
    have hmem : ∀ k ∈ Finset.univ.filter (fun k : TvI A S hS e => indexValuationRing k = (tvO S e (indexBlockNumber (eqv.symm i))) ∧ indexLevel k = indexLevel xs),
        algebraMap F L (g k) * indexResidueLift hfd k ∈ (tvO S e (indexBlockNumber (eqv.symm i))) := fun k hk =>
      (tvO S e (indexBlockNumber (eqv.symm i))).mul_mem _ _ (by
        have : g k ∈ (tvO S e (indexBlockNumber (eqv.symm i))).comap (algebraMap F L) := by rw [hBA]; exact hAx k
        exact this) (hbtB k (Finset.mem_filter.mp hk).2.1)
    have e2 : residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) c * residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) (indexResidueLift hfd xs) =
        residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) (c * indexResidueLift hfd xs) :=
      (residueOrZero_mul (tvO S e (indexBlockNumber (eqv.symm i))) hcB (hbtB _ hsB)).symm
    have e3 := residue_eq_of_valuation_sub_lt_one (tvO S e (indexBlockNumber (eqv.symm i))) ((tvO S e (indexBlockNumber (eqv.symm i))).mul_mem _ _ hcB (hbtB _ hsB)) ((tvO S e (indexBlockNumber (eqv.symm i))).sum_mem hmem) hres
    have e4 := residueOrZero_sum (tvO S e (indexBlockNumber (eqv.symm i)))
      (Finset.univ.filter (fun k : TvI A S hS e => indexValuationRing k = (tvO S e (indexBlockNumber (eqv.symm i))) ∧ indexLevel k = indexLevel xs)).attach
      (fun k => algebraMap F L (g k.1) * indexResidueLift hfd k.1) (fun k => hmem k.1 k.2)
    rw [Finset.sum_attach _ (fun k => algebraMap F L (g k) * indexResidueLift hfd k)] at e4
    have hkey : residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) c * β s =
        ∑ j : {j // indexBlockNumber (eqv.symm j) = indexBlockNumber (eqv.symm i)},
          residueOrZero₂ A (g (eqv.symm j)) • β j := by
      rw [hβs, e2, e3, e4]
      refine Finset.sum_bij' (fun k _ => (⟨eqv k.1, ?_⟩ : {j // indexBlockNumber (eqv.symm j) = indexBlockNumber (eqv.symm i)}))
        (fun j _ => (⟨eqv.symm j.1, ?_⟩ : (Finset.univ.filter
          (fun k : TvI A S hS e => indexValuationRing k = (tvO S e (indexBlockNumber (eqv.symm i))) ∧ indexLevel k = indexLevel xs)))) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => Finset.mem_attach _ _) (fun k _ => ?_) (fun j _ => ?_) (fun k _ => ?_)
      · rw [Equiv.symm_apply_apply]
        obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp k.2).2
        exact indexBlockNumber_eq.mpr ⟨hk1.trans hxB.symm, hk2.trans hsl⟩
      · obtain ⟨h1, h2⟩ := indexBlockNumber_eq.mp j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hxB, h2.trans hsl.symm⟩
      · apply Subtype.ext; simp
      · apply Subtype.ext; simp
      · have hkB := (Finset.mem_filter.mp k.2).2.1
        have t1 := hβ ⟨eqv k.1, by
          rw [Equiv.symm_apply_apply]
          obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp k.2).2
          exact indexBlockNumber_eq.mpr ⟨hk1.trans hxB.symm, hk2.trans hsl⟩⟩
        simp only [Equiv.symm_apply_apply] at t1
        have t2 := residueOrZero_algebraMap_mul A (tvO S e (indexBlockNumber (eqv.symm i))) hBA ⟨g k.1, hAx k.1⟩
          (hbtB k.1 hkB)
        have t3 := residueOrZero_of_mem A (hAx k.1)
        simp only [Equiv.symm_apply_apply]
        rw [t1, t3, Algebra.smul_def]
        exact t2
    have h3 := congrArg (fun w : IsLocalRing.ResidueField (tvO S e (indexBlockNumber (eqv.symm i))) => β.repr w r) hkey
    have h4 := congrFun (Module.Basis.repr_sum_self β (fun j => residueOrZero₂ A (g (eqv.symm j)))) r
    exact (h3.trans h4).symm
