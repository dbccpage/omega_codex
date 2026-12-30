import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.PointMultiplicity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem gs_EP_sub_nInf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (σ : Ω ≃ₐ[K] Ω) (hinf : C.gp σ C.inf = C.inf) (P : Fin C.g → C.CurvePlace₂) :
    C.gs σ (C.PlaceSumDivisor₂ P - C.nInf C.g) = C.PlaceSumDivisor₂ (fun j => C.gp σ (P j)) - C.nInf C.g := by
  show Finsupp.mapDomain.addMonoidHom (C.gp σ) (C.PlaceSumDivisor₂ P - C.nInf C.g) = _
  rw [map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain.addMonoidHom_apply,
    mapDomain_EP]
  congr 1
  apply mapDomain_eq_self_of_fixed_on_support
  intro V hV
  have hs : (C.nInf C.g).support ⊆ {C.inf} := by
    unfold Cv.nInf
    exact (Finsupp.support_smul).trans Finsupp.support_single_subset
  rw [Finset.mem_singleton.1 (hs hV)]
  exact hinf

theorem generic_class_of_generic_tuple (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) (hAv : PlaceDivisorSixthStatement) (hGn : PlaceDivisorTowerClause)
    (hGv : GenericValuesStatement) (hJ5 : J5) (hPc : GaloisActionFirstClause) (hPv : PlaceDivisorSecondStatement) (hAc : PlaceDivisorThirdStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : C.Dv) (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints L P)
    (hXP : X - (C.PlaceSumDivisor₂ P - C.nInf C.g) ∈ B.Prin Ω C.F) : C.Gen L X := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdeg : ∀ V : B.HPlace Ω C.F, V.deg = 1 := hbase.2.2.2.2.2.1
  have hunif : ∀ V : C.CurvePlace₂, ∃ t : C.F, B.IsUnif V t := hbase.2.1
  have hdg : ∀ D : C.Dv, D.deg = B.degHom Ω C.F D := fun _ => rfl
  have hd1 : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := fun V => by
    show B.HDiv.deg _ = 1
    rw [PadicSections.G.RiemannRochInterpolation.deg_single, hdeg]
    simp
  have hdEP : (C.PlaceSumDivisor₂ P).deg = C.g := by
    rw [hdg]
    unfold Cv.PlaceSumDivisor₂
    rw [map_sum]
    simp [hd1]
  have hdN : (C.nInf C.g).deg = C.g := by
    rw [hdg]
    unfold Cv.nInf
    rw [map_zsmul, hd1]
    simp
  have hD0 : C.PlaceSumDivisor₂ P - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F (C.PlaceSumDivisor₂ P - C.nInf C.g) = 0
    rw [map_sub, ← hdg, ← hdg, hdEP, hdN, sub_self]
  have hJ5D := hJ5 p K k Ω hp hU C hC L _ _ hD0 hD0
  have hfl : C.fl X = C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) := by
    have h := (hJ5D.2.1 _ hXP).1
    rwa [add_sub_cancel] at h
  unfold Cv.Gen
  rw [hfl]
  choose tt htt0 httV httn using fun V => exists_regular_nonconstant_mem_baseFunctionField hGn hp hU C hC V
  have htrF : Algebra.trdeg K ↥(L ⊔ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g)) < Cardinal.aleph0 :=
    (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt (Cardinal.add_lt_aleph0 hL.2
      (lt_of_le_of_lt hJ5D.2.2.2.2.1 Cardinal.natCast_lt_aleph0))
  have hL2 := isAlgClosedFiniteTrdeg_algebraicClosure _ htrF
  have hinf0 : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hinf : ∀ σ : Ω ≃ₐ[K] Ω, C.gp σ C.inf = C.inf := fun σ =>
    ((hAc p K k Ω hp hU C hC).2.2 σ).2.2 ⊥ C.inf hinf0 (fun c hc => by
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hc
      exact σ.commutes r)
  have hℓ1 := ell_tupleDivisor_eq_one_of_generic hXt hJ8 hJR hJ8L hAv hp hU C hC L hL P hP
  set L2 : IntermediateField K Ω :=
    (algebraicClosure ↥(L ⊔ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g)) Ω).restrictScalars K with hyp202
  have hflL2 : ∀ a ∈ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g), a ∈ L2 := fun a ha => by
    rw [hyp202, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨a, le_sup_right (a := L) ha⟩ :
      ↥(L ⊔ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g)))
  have horb : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L2, σ c = c) → ∀ j, ∃ i, P i = C.gp σ (P j) := by
    intro σ hσ j
    have hpr := (hJ5D.2.2.2.1 σ).2 (fun a ha => hσ a (hflL2 a ha))
    have hEP : C.PlaceSumDivisor₂ (fun j => C.gp σ (P j)) = C.PlaceSumDivisor₂ P := by
      refine effective_eq_of_ell_eq_one_of_sub_principal C hunif (EP_apply_nonneg C P) (EP_apply_nonneg C _) hℓ1 ?_
      have e : C.PlaceSumDivisor₂ (fun j => C.gp σ (P j)) - C.PlaceSumDivisor₂ P =
          C.gs σ (C.PlaceSumDivisor₂ P - C.nInf C.g) - (C.PlaceSumDivisor₂ P - C.nInf C.g) := by
        rw [gs_EP_sub_nInf C σ (hinf σ)]
        abel
      rw [e]
      exact hpr
    apply exists_eq_of_tupleDivisor_pos C P
    rw [← hEP]
    exact lt_of_lt_of_le one_pos (one_le_tupleDivisor_apply C (fun j => C.gp σ (P j)) j)
  have hPt : ∀ j, C.IsRationalPointOver L2 (P j) := by
    intro j
    have hc := hPc p K k Ω hp hU C hC L2 (P j) hL2
    refine hc.1.1 (hc.2 ((Set.finite_range P).subset ?_))
    rintro W ⟨σ, hσ, rfl⟩
    exact horb σ hσ j
  have ha : ∀ j, C.vl (P j) (tt (P j)) ∈ L2 := fun j =>
    (hPv p K k Ω hp hU C hC L2 (P j)).1 (hPt j) _ (htt0 _) (httV _)
  have hFA : ∀ x ∈ L ⊔ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g),
      x ∈ IntermediateField.adjoin L (C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) : Set Ω) := by
    have hle : L ⊔ C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) ≤
        (IntermediateField.adjoin L (C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) : Set Ω)).restrictScalars K := by
      refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · exact (IntermediateField.adjoin L (C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) : Set Ω)).algebraMap_mem
          (⟨x, hx⟩ : L)
      · exact IntermediateField.subset_adjoin L _ hx
    exact fun x hx => hle hx
  have haY : ∀ j, C.vl (P j) (tt (P j)) ∈ (algebraicClosure (IntermediateField.adjoin L
      (C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) : Set Ω)) Ω).restrictScalars L := by
    intro j
    have h1 := ha j
    rw [hyp202, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h1
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_of_intermediateField_subset _ _ hFA h1
  have hind := algebraicIndependent_placeValue_of_generic hGv hp hU C hC L tt htt0 httV httn P hP
  have hx : AlgebraicIndependent L (fun j => (⟨_, haY j⟩ : ↥((algebraicClosure
      (IntermediateField.adjoin L (C.fl (C.PlaceSumDivisor₂ P - C.nInf C.g) : Set Ω)) Ω).restrictScalars L))) :=
    AlgebraicIndependent.of_comp (IntermediateField.val _) hind
  have hge := hx.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq] at hge
  exact le_antisymm ((trdeg_adjoin_le_trdeg L _).trans hJ5D.2.2.2.2.1) hge

end PadicSections.G.ThetaVarieties
