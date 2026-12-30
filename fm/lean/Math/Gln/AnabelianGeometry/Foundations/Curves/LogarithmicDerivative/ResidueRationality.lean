import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Descent
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part02
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residue_infinity_mem_of_mem_functions (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    {y : C.F} (hy : y ∈ C.FunctionSubfieldOver L) : Δ.rs C.inf y ∈ L := by
  have hPt : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, hτu⟩ := hPt.1
  have hsub : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver L := by
    refine Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono ?_))
    exact SetLike.coe_subset_coe.2 bot_le
  have hτL : τ ∈ C.FunctionSubfieldOver L := hsub hτ
  have hPtL : C.IsRationalPointOver L C.inf := by
    have h1 := (placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1 hPt
    exact (placeDivisorSecondStatement_holds p K k Ω hp hU C hC L C.inf).2 (fun f hf hfV => (bot_le : (⊥ : IntermediateField K Ω) ≤ L) (h1 f hf hfV))
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 C.inf y).2 τ hτu]
  have hd : Δ.dr τ ∈ C.FunctionSubfieldOver L := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).2 τ hτL
  have hJ := (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L 0 (by simp)).2.1
  exact hJ C.inf τ (y / Δ.dr τ) 1 hPtL hτL hτu (Subfield.div_mem _ hy hd)

theorem localEquationFourthProperty_of (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRs : ResidueStatement) : LocalEquationFourthProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ x h X hD hδ hx hK hh hX hhL γ hγ
  have : IsAlgClosed Ω := hU.2.2.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hKp : ∀ V : C.CurvePlace₂, V ≠ C.inf → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1 := by
    intro V hV f hf hfV
    have := hK V f hf hfV
    rwa [Finsupp.single_apply, if_neg (Ne.symm hV), zero_mul, sub_zero] at this
  obtain ⟨φ, hφL, hφ⟩ := exists_logDeriv_sub_regular hRs hp hU hC Δ L δ hδ.1 hKp X hX γ hγ
  have T := localTermDependsOnOrder_holds p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have M := localTermAdditive_holds p K k Ω hp hU C hC Δ L D δ x h hD hδ hx hK hh
  have h1 : ∀ V, LocalPlaceTerm Δ δ x h V 1 = 0 := by
    intro V
    have := M V 1 1 (Subfield.one_mem _) (Subfield.one_mem _) one_ne_zero one_ne_zero
    rw [mul_one] at this
    linear_combination (-1 : Ω) * this
  have hne : ∀ V, γ V ≠ 0 := by
    intro V h0
    obtain ⟨t, ht⟩ := hun V
    have := (hγ V).2 t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
  have hoff : ∀ V, X V = 0 → LocalPlaceTerm Δ δ x h V (γ V) = 0 := by
    intro V hV
    rw [T V (γ V) 1 (hγ V).1 (Subfield.one_mem _) (hne V) one_ne_zero ?_, h1]
    obtain ⟨t, ht⟩ := hun V
    rw [(hγ V).2 t ht, hV, zpow_zero, map_one]
  have hfin : ∀ V, V ≠ C.inf → LocalPlaceTerm Δ δ x h V (γ V) = Δ.rs V (φ * h) := by
    intro V hV
    unfold LocalPlaceTerm
    rw [Finsupp.single_apply, if_neg (Ne.symm hV), zero_mul, sub_zero]
    have e : δ (γ V) / γ V * h = φ * h + (δ (γ V) / γ V - φ) * h := by ring
    rw [e, residue_add₂ hp hU hC Δ V,
      PadicSections.G.Mv.RegularDifferentialsPart22.regularDifferentials_lemma2 hp hU hC Δ (hφ V hV) hh, add_zero]
  let S := insert C.inf X.support
  have hinf : C.inf ∈ S := Finset.mem_insert_self _ _
  have hres : ∑ V ∈ S, Δ.rs V (φ * h) = 0 := by
    rw [← (hRs p K k Ω hp hU C hC Δ).1 (φ * h)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro V hV
    by_contra hVS
    apply hV
    have hVi : V ≠ C.inf := fun e => hVS (by rw [e]; exact hinf)
    have hXV : X V = 0 := by
      by_contra h'
      exact hVS (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 h'))
    show Δ.rs V (φ * h) = 0
    rw [← hfin V hVi, hoff V hXV]
  have e1 : Δ.av δ x X γ h = ∑ V ∈ S, LocalPlaceTerm Δ δ x h V (γ V) := by
    change ∑ V ∈ X.support, LocalPlaceTerm Δ δ x h V (γ V) = _
    refine Finset.sum_subset (Finset.subset_insert _ _) (fun V _ hV => hoff V ?_)
    simpa [Finsupp.mem_support_iff] using hV
  have e2 : ∑ V ∈ S.erase C.inf, LocalPlaceTerm Δ δ x h V (γ V) =
      ∑ V ∈ S.erase C.inf, Δ.rs V (φ * h) :=
    Finset.sum_congr rfl (fun V hV => hfin V (Finset.ne_of_mem_erase hV))
  have e3 := Finset.add_sum_erase S (fun V => Δ.rs V (φ * h)) hinf
  rw [e1, ← Finset.add_sum_erase S _ hinf, e2]
  have e4 : ∑ V ∈ S.erase C.inf, Δ.rs V (φ * h) = -Δ.rs C.inf (φ * h) := by
    rw [hres] at e3; linear_combination e3
  rw [e4, ← sub_eq_add_neg]
  refine L.sub_mem (residue_infinity_mem_of_mem_functions hDe2 hCa0 hp hU hC Δ L ?_)
    (residue_infinity_mem_of_mem_functions hDe2 hCa0 hp hU hC Δ L (Subfield.mul_mem _ hφL hhL))
  have hγi := (hγ C.inf).1
  have hdr : Δ.dr (γ C.inf) ∈ C.FunctionSubfieldOver L := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).2 _ hγi
  rw [Finsupp.single_eq_same]
  exact Subfield.mul_mem _ (Subfield.div_mem _ (Subfield.sub_mem _ (hδ.1 _ hγi _ hγi).1
    (Subfield.mul_mem _ hx hdr)) hγi) hhL

end PadicSections.G.Mv
