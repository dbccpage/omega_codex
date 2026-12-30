import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem nInf_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (a b : ℤ) :
    C.nInf (a + b) = C.nInf a + C.nInf b := by
  unfold Cv.nInf; rw [add_smul]

theorem nInf_sub_kappa_mem_div0 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) :
    C.nInf ((C.g : ℤ) - 1) - C.κ ∈ B.DegreeZeroDivisors Ω C.F := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hk : B.degHom Ω C.F C.κ = (C.g : ℤ) - 1 := hC.2.2.2.2.2.2.2.2.2.1
  rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, Cv.nInf, map_zsmul, JacobianThetaDegree.deg_single hC.1, hk]
  simp

theorem pointSum_sub_nInf_mem_div0 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (P : Fin C.g → C.CurvePlace₂) : C.PlaceSumDivisor₂ P - C.nInf C.g ∈ B.DegreeZeroDivisors Ω C.F := by
  have : IsAlgClosed Ω := hU.2.2.1
  rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, Cv.PlaceSumDivisor₂, map_sum, Cv.nInf, map_zsmul]
  simp only [JacobianThetaDegree.deg_single hC.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

theorem divisorClassField_infinity_sub_thetaCharacteristic_le (hJ5 : J5) (hAc : PlaceDivisorThirdStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) :
    C.fl (C.nInf ((C.g : ℤ) - 1) - C.κ) ≤ L := by
  have h0 := c0_of p K k Ω hp hU
  have hY := nInf_sub_kappa_mem_div0 hp hU C hC
  intro a ha
  refine (h0.2.1 L hL).2 a fun σ _ => ?_
  have hfix : C.gs σ (C.nInf ((C.g : ℤ) - 1) - C.κ) = C.nInf ((C.g : ℤ) - 1) - C.κ := by
    refine JacobianThetaDegree.galois_divisor_eq_self_of_fixed_on_support σ _ fun V hV => ?_
    have hPt : C.IsRationalPointOver ⊥ V := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
      · have h2 : V ∈ (Finsupp.single C.inf (1 : ℤ)).support :=
          Finsupp.support_smul (by unfold Cv.nInf at h; exact h)
        rw [Finsupp.mem_support_single] at h2
        rw [h2.1]; exact hC.2.2.2.2.2.2.2.1
      · exact hC.2.2.2.2.2.2.2.2.1 V h
    exact ((hAc p K k Ω hp hU C hC).2.2 σ).2.2 ⊥ V hPt fun c hc => by
      obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
      exact σ.commutes c'
  have h5 := ((hJ5 p K k Ω hp hU C hC L _ _ hY hY).2.2.2.1 σ).1
  rw [hfix, sub_self] at h5
  exact h5 (zero_mem _) a ha

theorem divisorClassField_le_of_zsmul_le (hJ5 : J5) (hJ12 : JacobianTwelfthClause) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L' : IntermediateField K Ω) (hL' : IsAlgClosedFiniteTrdeg L')
    (A : C.Dv) (hA : A ∈ B.DegreeZeroDivisors Ω C.F) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) (h : C.fl (n • A) ≤ L') :
    C.fl A ≤ L' := by
  have hm : ¬ p ∣ n.natAbs := fun h => hn (Int.natCast_dvd.2 h)
  rcases Int.natAbs_eq n with hn' | hn'
  · refine hJ12 p K k Ω hp hU C hC L' n.natAbs A hL' hm hA ?_
    have e : n.natAbs • A = n • A := by rw [← natCast_zsmul, ← hn']
    rw [e]; exact h
  · have h1 : C.fl (-A) ≤ L' := by
      refine hJ12 p K k Ω hp hU C hC L' n.natAbs (-A) hL' hm (neg_mem hA) ?_
      have e : n.natAbs • (-A) = n • A := by
        rw [← natCast_zsmul, smul_neg, ← neg_smul, ← hn']
      rw [e]; exact h
    have h2 := (hJ5 p K k Ω hp hU C hC L' 0 (-A) (zero_mem _) (neg_mem hA)).2.2.2.2.2.1
    have h3 := ((hJ5 p K k Ω hp hU C hC L' 0 0 (zero_mem _) (zero_mem _)).2.1 0 (zero_mem _)).2
    rw [zero_sub, neg_neg, h3, bot_sup_eq] at h2
    exact h2.trans h1

theorem trdeg_adjoin_eq_of_trdeg_adjoin_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L L' E F : IntermediateField K Ω)
    (g : ℕ) (hLL' : L ≤ L') (hF : F ≤ L') (halg : ∀ a ∈ L', IsAlgebraic ↥(L ⊔ E) a)
    (hE : Algebra.trdeg K E ≤ g) (hFg : Algebra.trdeg L (IntermediateField.adjoin L (F : Set Ω)) = g) :
    Algebra.trdeg L (IntermediateField.adjoin L (E : Set Ω)) = g := by
  apply le_antisymm (trdeg_adjoin_le_of_trdeg_le L E g hE)
  rw [← hFg]
  apply trdeg_le_of_forall_isAlgebraic
  intro x hx
  have hxL' : x ∈ L' := by
    have hS : IntermediateField.adjoin L (F : Set Ω) ≤ IntermediateField.extendScalars hLL' :=
      IntermediateField.adjoin_le_iff.2 fun z hz => (IntermediateField.mem_extendScalars hLL').2 (hF hz)
    exact (IntermediateField.mem_extendScalars hLL').1 (hS hx)
  refine isAlgebraic_of_intermediateField_subset (L ⊔ E) (IntermediateField.adjoin L (E : Set Ω)) ?_ (halg x hxL')
  intro y hy
  have h4 : L ⊔ E ≤ (IntermediateField.adjoin L (E : Set Ω)).restrictScalars K := by
    refine sup_le (fun z hz => ?_) (fun z hz => IntermediateField.subset_adjoin L _ hz)
    exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : L)
  exact h4 hy

end PadicSections.G.ThetaVarieties
