import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.NonGenericPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RationalPointSpanProof

theorem spanAtRationalPoint_of (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) : RationalPointSpanModel.SpanAtRationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v hv N
  have hk1 : ∀ a : K, algebraMap k C.F (algebraMap K k a) ∈ F₁ := fun a =>
    hF.1 ⟨algebraMap K k a, ⟨a, rfl⟩, rfl⟩
  have hsub : ∀ f ∈ F₁, f ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun f hf => by
    rw [← hF.2.1]; exact Subfield.subset_closure (Or.inr hf)
  have hsm : ∀ (x : k) (y : C.F), x • y = algebraMap k C.F x * y := fun x y => Algebra.smul_def x y
  have hkW : ∀ (W : C.CurvePlace₂) (x : k), algebraMap k C.F x ∈ W.1 := fun W x => by
    rw [IsScalarTower.algebraMap_apply k Ω C.F]; exact W.2.1 _
  obtain ⟨t, htF, htu⟩ : ∃ t : C.F, t ∈ (Cv.dn K C F₁ v).FunctionSubfieldOver ⊥ ∧ B.IsUnif v t := hv.1
  have htF1 : t ∈ F₁ := by
    have hle : Subfield.closure ((F₁ : Set C.F) ∪
        algebraMap Ω C.F '' ((⊥ : IntermediateField K Ω) : Set Ω)) ≤ F₁ := by
      rw [Subfield.closure_le]
      refine Set.union_subset le_rfl ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
      have := hk1 c
      rwa [IsScalarTower.algebraMap_apply k Ω C.F, ← IsScalarTower.algebraMap_apply K k Ω] at this
    exact hle htF
  have ht0 : t ≠ 0 := by
    have := NongenericPointRational.unif_ne_const htu 0
    rwa [map_zero] at this
  have hvPt : C.IsRationalPointOver (k0 k k Ω) v :=
    NongenericPointRational.rationalPoint_of_not_generic hPv hp hU' C hC v (NongenericPointRational.not_generic_of_isUnif (hsub t htF1) htu)
  show B.LSp ((N : ℤ) • C.pnt v) = Submodule.span Ω ((B.LSp ((N : ℤ) • C.pnt v) : Set C.F) ∩ F₁)
  set D : C.Dv := (N : ℤ) • C.pnt v with hDdef
  have hDv : D v = N := by simp [hDdef, Cv.pnt]
  have hDW : ∀ W, W ≠ v → D W = 0 := fun W hW => by
    simp [hDdef, Cv.pnt, Finsupp.single_apply, Ne.symm hW]
  obtain ⟨G, hG, hGpt, -⟩ := hRa p k k Ω hp hU' C hC (k0 k k Ω)
  have hDG : D ∈ G := G.zsmul_mem (hGpt v hvPt) N
  have hOvr : C.IsSpannedOverSubfield (k0 k k Ω) (B.LSp D) := by
    have := (hG D).1 hDG 0
    simpa [Cv.nInf] using this
  apply le_antisymm
  swap
  · exact Submodule.span_le.2 Set.inter_subset_left
  refine hOvr.le.trans (Submodule.span_le.2 ?_)
  rintro h ⟨hhL, hhk⟩
  have hInL := (PadicSections.G.RiemannRochSpaceTransport.mem_riemannRochSpace_iff_inL D h).1 hhL
  have hvt0 : v.1.valuation t ≠ 0 := by rwa [Ne, map_eq_zero]
  have hhv : h * t ^ N ∈ v.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow]
    have h1 := hInL v t htu
    rw [hDv] at h1
    calc v.1.valuation h * v.1.valuation t ^ N ≤ v.1.valuation t ^ (-(N : ℤ)) * v.1.valuation t ^ N :=
          mul_le_mul_left h1 _
      _ = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hvt0, neg_add_cancel, zpow_zero]
  have hhtk : h * t ^ N ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.mul_mem _ hhk (Subfield.pow_mem _ (hsub t htF1) N)
  obtain ⟨n, c, f, hf, hrep⟩ := hF.2.2.2 v hvPt _ hhtk hhv
  have htN : t ^ N ≠ 0 := pow_ne_zero _ ht0
  let g : Fin n → C.F := fun i => f i * (t ^ N)⁻¹
  have hg : ∀ i, g i ∈ F₁ := fun i =>
    F₁.mul_mem (hf i).1 (F₁.inv_mem (F₁.pow_mem htF1 N))
  have hrepg : h = ∑ i, c i • g i := by
    have e1 : h = (h * t ^ N) * (t ^ N)⁻¹ := by field_simp
    rw [e1, hrep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
  let β := Module.Basis.ofVectorSpace K k
  let J := Finset.univ.biUnion fun i => (β.repr (c i)).support
  let ψ : _ → C.F := fun j => ∑ i, (algebraMap K k (β.coord j (c i))) • g i
  have hψF : ∀ j, ψ j ∈ F₁ := fun j => F₁.sum_mem fun i _ => by
    rw [hsm]; exact F₁.mul_mem (hk1 _) (hg i)
  have hci : ∀ i, c i = ∑ j ∈ J, β.repr (c i) j • β j := fun i => by
    conv_lhs => rw [← β.linearCombination_repr (c i)]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ => zero_smul _ _)
    intro j hj
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hj⟩
  have hhψ : h = ∑ j ∈ J, β j • ψ j := by
    rw [hrepg]
    simp_rw [ψ, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hci i]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.coord_apply, smul_smul]
    congr 1
    rw [Algebra.smul_def, mul_comm]
  have hψL : ∀ j, ψ j ∈ B.LSp D := fun j => by
    refine (PadicSections.G.RiemannRochSpaceTransport.mem_riemannRochSpace_iff_inL D _).2 fun W t' ht' => ?_
    by_cases hWv : W = v
    · subst hWv
      rw [hDv, ← NongenericPointRational.unif_eq htu ht']
      have hnum : ∑ i, (algebraMap K k (β.coord j (c i))) • f i ∈ W.1 :=
        W.1.sum_mem fun i _ => by rw [hsm]; exact W.1.mul_mem _ _ (hkW W _) (hf i).2
      have hψe : ψ j = (∑ i, (algebraMap K k (β.coord j (c i))) • f i) * (t ^ N)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]
      rw [hψe, map_mul, map_inv₀, map_pow, ← zpow_natCast, ← zpow_neg]
      calc _ ≤ 1 * W.1.valuation t ^ (-(N : ℤ)) :=
            mul_le_mul_left ((ValuationSubring.valuation_le_one_iff _ _).2 hnum) _
        _ = _ := one_mul _
    · rw [hDW W hWv, neg_zero, zpow_zero, ValuationSubring.valuation_le_one_iff]
      by_cases hgp : C.IsGenericPointOver (k0 k k Ω) W
      · exact ((((PadicSections.G.ThetaVarieties.genericValuesStatement_holds p k k Ω hp hU' C hC (k0 k k Ω)).2 W).1).1 hgp) _ (hsub _ (hψF j))
      · have hWpt := NongenericPointRational.rationalPoint_of_not_generic hPv hp hU' C hC W hgp
        have hhW : h ∈ W.1 := by
          have h1 := hInL W t' ht'
          rw [hDW W hWv, neg_zero, zpow_zero] at h1
          exact (ValuationSubring.valuation_le_one_iff _ _).1 h1
        obtain ⟨n', c', f', hf', hrep'⟩ := hF.2.2.2 W hWpt h hhk hhW
        have h0 : ∑ i, (Fin.append c (fun i => -c' i)) i • (Fin.append g f') i = 0 := by
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
          rw [← hrepg, ← hrep', add_neg_cancel]
        have hfF : ∀ i, (Fin.append g f') i ∈ F₁ := fun i => by
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · rw [Fin.append_left]; exact hg i
          · rw [Fin.append_right]; exact (hf' i).1
        have hpj := PadicSections.G.Mv.LinearProjectionToBase.pj C F₁ hF _ _ hfF h0 (β.coord j)
        rw [Fin.sum_univ_add] at hpj
        simp only [Fin.append_left, Fin.append_right, map_neg, neg_smul,
          Finset.sum_neg_distrib] at hpj
        have hψ' : ψ j = ∑ i, (algebraMap K k (β.coord j (c' i))) • f' i :=
          (add_neg_eq_zero.1 hpj)
        rw [hψ']
        exact W.1.sum_mem fun i _ => by rw [hsm]; exact W.1.mul_mem _ _ (hkW W _) (hf' i).2
  rw [hhψ]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← algebraMap_smul Ω (β j) (ψ j)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hψL j, hψF j⟩)

end RationalPointSpanProof

end PadicSections.G.Mv
