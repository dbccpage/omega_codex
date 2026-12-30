import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.EffectiveDecomposition

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem ell_tupleDivisor_eq_one_of_generic (hXt : PlaceDivisorEleventhStatement) (hJ8 : J8) (hJR : CurveWithFormFifthStatement) (hJ8L : J8L) (hAv : PlaceDivisorSixthStatement) {p : ℕ}
    {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints L P) :
    C.ℓ (C.PlaceSumDivisor₂ P) = 1 := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F (C.g : ℤ) := hC.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdeg : ∀ V : B.HPlace Ω C.F, V.deg = 1 := hbase.2.2.2.2.2.1
  have hL0 : Module.finrank Ω (B.LSp (0 : C.Dv)) = 1 := hbase.2.2.2.1
  have hdg : ∀ D : C.Dv, D.deg = B.degHom Ω C.F D := fun _ => rfl
  have hd1 : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := fun V => by
    show B.HDiv.deg _ = 1
    rw [PadicSections.G.RiemannRochInterpolation.deg_single, hdeg]
    simp
  have hdEP : ∀ R : Fin C.g → C.CurvePlace₂, (C.PlaceSumDivisor₂ R).deg = C.g := by
    intro R
    rw [hdg]
    unfold Cv.PlaceSumDivisor₂
    rw [map_sum]
    simp [hd1]
  obtain ⟨Kc, hKd, hRR⟩ := PadicSections.G.RiemannRochInterpolation.canon hF hg
  have hℓK : C.ℓ Kc = C.g := by
    have h1 := hRR Kc
    rw [sub_self, hL0, hKd] at h1
    unfold Cv.ℓ
    omega
  obtain ⟨Qn, -, -, hQn⟩ := hAv p K k Ω hp hU C hC {Kc} ∅
  let Q : Fin C.g → C.CurvePlace₂ := fun j => Qn j
  have hEQ : C.PlaceSumDivisor₂ Q = ∑ i ∈ Finset.range C.g, C.pnt (Qn i) := by
    unfold Cv.PlaceSumDivisor₂ Cv.pnt
    exact Fin.sum_univ_eq_sum_range (fun i => Finsupp.single (Qn i) 1) C.g
  have hQ0 : C.ℓ (Kc - C.PlaceSumDivisor₂ Q) = 0 := by
    rw [hEQ, hQn Kc (Finset.mem_singleton_self _) C.g, hℓK, Nat.sub_self]
  have hQ1 : C.ℓ (C.PlaceSumDivisor₂ Q) = 1 := by
    have h1 := hRR (C.PlaceSumDivisor₂ Q)
    rw [hdEP] at h1
    unfold Cv.ℓ at hQ0 ⊢
    rw [hQ0] at h1
    omega
  have hsemi := ell_add_generic_tupleDivisor_le hXt hJ8 hJR hJ8L hp hU C hC L hL P hP 0 (by simp) Q
  rw [zero_add, zero_add, hQ1] at hsemi
  have hlow : 1 ≤ C.ℓ (C.PlaceSumDivisor₂ P) := by
    have h1 := hRR (C.PlaceSumDivisor₂ P)
    rw [hdEP] at h1
    unfold Cv.ℓ
    omega
  omega

theorem algebraicIndependent_placeValue_of_generic (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (tt : C.CurvePlace₂ → C.F) (htt0 : ∀ V, tt V ∈ C.F₀) (httV : ∀ V, tt V ∈ V.1)
    (httn : ∀ V, tt V ∉ Set.range (algebraMap Ω C.F)) (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints L P) :
    AlgebraicIndependent L (fun j => C.vl (P j) (tt (P j))) := by
  have httL : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), tt V ∈ C.FunctionSubfieldOver M :=
    fun M V => Subfield.subset_closure (Or.inl (htt0 V))
  have htr : ∀ i : Fin C.g, Transcendental ↥(L ⊔ ⨆ (m : Fin C.g) (_ : m ≠ i), C.ptF L (P m))
      (C.vl (P i) (tt (P i))) := fun i =>
    ((((hGv p K k Ω hp hU C hC _).2 (P i)).2.2.2 (tt (P i)) (httL _ _) (httV _) (httn _)).1).1 (hP i)
  have key : ∀ s : Finset (Fin C.g), AlgebraicIndepOn L (fun j => C.vl (P j) (tt (P j))) ↑s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty ↥((∅ : Finset (Fin C.g)) : Set (Fin C.g)) := ⟨fun x => by simpa using x.2⟩
      exact algebraicIndependent_empty_type
    | insert i s hi ih =>
      rw [Finset.coe_insert]
      apply AlgebraicIndepOn.insert ih
      intro halg
      have hLle : L ≤ L ⊔ ⨆ (m' : Fin C.g) (_ : m' ≠ i), C.ptF L (P m') := le_sup_left
      have hle : Algebra.adjoin L ((fun j => C.vl (P j) (tt (P j))) '' ↑s) ≤
          (IntermediateField.extendScalars hLle).toSubalgebra := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨m, hm, rfl⟩
        have hmi : m ≠ i := fun h => hi (h ▸ hm)
        have h1 : C.vl (P m) (tt (P m)) ∈ C.ptF L (P m) :=
          placeValue_mem_ptF C L (P m) _ (httL L _) (httV _)
        exact le_sup_right (a := L) ((le_iSup₂ (f := fun (m' : Fin C.g) (_ : m' ≠ i) =>
          C.ptF L (P m')) m hmi) h1)
      exact htr i (alg_sa _ (L ⊔ ⨆ (m' : Fin C.g) (_ : m' ≠ i), C.ptF L (P m'))
        (fun x hx => hle hx) halg)
  have h := key Finset.univ
  rw [Finset.coe_univ] at h
  exact AlgebraicIndepOn.univ.1 h

end PadicSections.G.ThetaVarieties
