import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
  {w : Fin R → Fin R → PowerSeries CC}

theorem mulVec_w (w : Fin R → Fin R → PowerSeries CC) (f : Fin R → PowerSeries CC) :
    (Matrix.of w)ᵀ *ᵥ f = ∑ i, f i • w i := by
  funext r
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem det_ne_zero_of_split (hs : Split p β T x w) : (Matrix.of w).det ≠ 0 := by
  obtain ⟨-, -, -, A1, A2, -, -, h2⟩ := hs
  intro h0
  have h3 := congrArg Matrix.det h2
  rw [det_mul, det_transpose, h0, zero_mul, det_smul, det_one, mul_one] at h3
  exact pow_ne_zero _ X_ne_zero h3

theorem eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ (hd : (Matrix.of w).det ≠ 0) {f : Fin R → PowerSeries CC} (hf : ∑ i, f i • w i = 0) : f = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := (Matrix.of w)ᵀ) (by rwa [det_transpose]) (by rw [mulVec_w, hf])

theorem eq_sum_mulVec_smul_of_sub_mulVec_eq {A1 A2 : Matrix (Fin R) (Fin R) (PowerSeries CC)} (h1 : T = (Matrix.of w)ᵀ * A1)
    (h2 : (X : PowerSeries CC) • (1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) = (Matrix.of w)ᵀ * A2)
    {v v' : Fin R → PowerSeries CC} (hv : v - T.mulVec v = (X : PowerSeries CC) • v') :
    v = ∑ i, (A1 *ᵥ v + A2 *ᵥ v') i • w i := by
  rw [← mulVec_w, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← h1, ← h2, smul_mulVec, one_mulVec, ← hv]
  abel

theorem mulVec_apply_mem_of_mem (O : Subring (PowerSeries CC)) {A : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {v : Fin R → PowerSeries CC} (hA : ∀ i j, A i j ∈ O) (hv : ∀ i, v i ∈ O) (i : Fin R) : (A *ᵥ v) i ∈ O :=
  show ∑ j, A i j * v j ∈ O from O.sum_mem fun j _ => O.mul_mem (hA i j) (hv j)

theorem derivative_coeff_of_formal_eigenvector (hd : (Matrix.of w).det ≠ 0) (hw : ∀ i r, ThetaConnection T (w i) r = (1 + C (x i) * X) * w i r) {y : CC}
    {f : Fin R → PowerSeries CC}
    (hv : ∀ r, ThetaConnection T (∑ i, f i • w i) r = (1 + C y * X) * (∑ i, f i • w i) r) (i : Fin R) :
    derivative (R := CC) (f i) = C (y - x i) * f i := by
  have h1 : ∑ i, (X * (derivative (R := CC) (f i) - C (y - x i) * f i)) • w i = 0 := by
    funext r
    have h2 := hv r
    rw [thetaOperator_sum] at h2
    simp only [Finset.sum_apply, thetaOperator_smul₂, hw, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sub]; ring
  have h3 := congrFun (eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd h1) i
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left X_ne_zero)

theorem series_eq_of_derivative_equation {f : PowerSeries CC} {y : CC} (hf : derivative (R := CC) f = C y * f) : f = C (constantCoeff f) * es y := by
  have h1 : derivative (R := CC) (es (-y) * f) = 0 := by
    rw [Derivation.leibniz, hf, eigensection_derivative_es]
    simp only [smul_eq_mul, map_neg]
    ring
  have h2 : es (-y) * f = C (constantCoeff f) := by
    refine derivative.ext (by rw [h1, derivative_C]) ?_
    simp [eigensection_constantCoeff_es]
  rw [← h2, mul_right_comm, ← expSeries_add₅, neg_add_cancel, expSeries_zero₅, one_mul]

theorem splittingProperty_of_discFunctionProperties (hF : FunAuxiliaryStatement p) : SplittingProperty p := by
  intro CC _ _ _ _ _ io h R β T x w hio hβ hs
  obtain ⟨hops, hval, -, -, -, -, hL3, -, -, -⟩ := hF CC io h β hio hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hd := det_ne_zero_of_split hs
  obtain ⟨hT, hC, hw, A1, A2, hA, h1, h2⟩ := id hs
  have hw' : ∀ i r, derivative (R := CC) (w i r) - C (x i) * w i r ∈ holomorphicSubring hc := fun i r =>
    (holomorphicSubring hc).sub_mem (hol_deriv hc ((hw i).1 r)) ((holomorphicSubring hc).mul_mem (hol_C₂ l0 _) ((hw i).1 r))
  refine ⟨hs, hd, fun r hr v v' hv hv' he => ⟨_, fun i => ?_, eq_sum_mulVec_smul_of_sub_mulVec_eq h1 h2 he⟩, ?_, fun y => ?_⟩
  · exact (holomorphicOnRadiusSubring hc r hr).add_mem (mulVec_apply_mem_of_mem (holomorphicOnRadiusSubring hc r hr) (fun i j => (hA i j).1 r hr) hv i)
      (mulVec_apply_mem_of_mem (holomorphicOnRadiusSubring hc r hr) (fun i j => (hA i j).2 r hr) hv' i)
  · intro ψ hψ la e1 e2
    obtain ⟨-, -, hv2, hv3, -⟩ := hval ψ hψ
    let ev : holomorphicSubring hc →+* CC :=
      { toFun := fun f => val β ψ f
        map_one' := by simpa using hv3 1
        map_zero' := by simpa using hv3 0
        map_mul' := fun a b => (hv2 a b a.2 b.2).2
        map_add' := fun a b => (hv2 a b a.2 b.2).1 }
    have key : ∀ i j, (if j = i then (1 : CC) else 0) = ∑ r, val β ψ (A1 j r) * val β ψ (w i r) +
        ∑ r, val β ψ (A2 j r) * val β ψ (derivative (R := CC) (w i r) - C (x i) * w i r) := by
      intro i j
      have h3 := eq_sum_mulVec_smul_of_sub_mulVec_eq h1 h2 (isEig_sub_mulVec_eq (hw i))
      have h4 : ∑ l, ((Pi.single i 1 : Fin R → PowerSeries CC) - (A1 *ᵥ w i + A2 *ᵥ fun r =>
          derivative (R := CC) (w i r) - C (x i) * w i r)) l • w l = 0 := by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [← h3]
        simp [Pi.single_apply]
      have h5 := sub_eq_zero.mp (congrFun (eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd h4) j)
      have h6 : (if j = i then (1 : holomorphicSubring hc) else 0) = ∑ r, (⟨A1 j r, (hA j r).1⟩ : holomorphicSubring hc) * ⟨w i r, (hw i).1 r⟩ +
          ∑ r, (⟨A2 j r, (hA j r).2⟩ : holomorphicSubring hc) * ⟨_, hw' i r⟩ := by
        apply Subtype.ext
        push_cast
        rw [Pi.single_apply] at h5
        refine Eq.trans ?_ h5
        split_ifs <;> rfl
      have h7 := congrArg ev h6
      rw [map_add, map_sum, map_sum] at h7
      simp only [map_mul] at h7
      refine Eq.trans ?_ h7
      split_ifs <;> simp
    funext j
    have h8 : la j = ∑ i, la i * (if j = i then (1 : CC) else 0) := by simp
    rw [h8]
    simp only [key, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i r => la i * (val β ψ (A2 j r) * _))]
    have a1 : ∀ r, ∑ i, la i * (val β ψ (A1 j r) * val β ψ (w i r)) = 0 := fun r => by
      rw [← mul_zero (val β ψ (A1 j r)), ← e1 r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have a2 : ∀ r, ∑ i, la i * (val β ψ (A2 j r) * val β ψ (derivative (R := CC) (w i r) - C (x i) * w i r)) = 0 :=
      fun r => by
      rw [← mul_zero (val β ψ (A2 j r)), ← e2 r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp [a1, a2]
  · classical
    have hsp : Eig β T y = Submodule.span CC {v | ∃ i, Eqv β (x i) y ∧ v = es (y - x i) • w i} := by
      refine le_antisymm (fun v hv => ?_) (Submodule.span_mono ?_)
      · have hv := (mem_Eig hc T y v).mp hv
        have h3 := eq_sum_mulVec_smul_of_sub_mulVec_eq h1 h2 (isEig_sub_mulVec_eq hv)
        set f := A1 *ᵥ v + A2 *ᵥ fun r => derivative (R := CC) (v r) - C y * v r with hf
        have hfh : ∀ i, Hol β (f i) := fun i => (holomorphicSubring hc).add_mem
          (mulVec_apply_mem_of_mem (holomorphicSubring hc) (fun i j => (hA i j).1) hv.1 i)
          (mulVec_apply_mem_of_mem (holomorphicSubring hc) (fun i j => (hA i j).2) (fun r => (holomorphicSubring hc).sub_mem (hol_deriv hc (hv.1 r))
            ((holomorphicSubring hc).mul_mem (hol_C₂ l0 _) (hv.1 r))) i)
        have h4 := fun i => series_eq_of_derivative_equation (derivative_coeff_of_formal_eigenvector hd (fun i => (hw i).2) (y := y) (f := f) (by rw [← h3]; exact hv.2) i)
        rw [h3]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases h0 : constantCoeff (f i) = 0
        · rw [h4 i, h0]
          simp
        · have h5 : Eqv β 0 (y - x i) := hL3 _ (C (constantCoeff (f i))) (by simpa using h0) (hol_C₂ l0 _)
            (by rw [mul_comm, ← h4 i]; exact hfh i)
          obtain ⟨a, ha⟩ := h5
          rw [h4 i, mul_smul]
          have e : ∀ (c : CC) (u : Fin R → PowerSeries CC), (C c : PowerSeries CC) • u = c • u := fun c u => by
            funext r
            simp [smul_eq_C_mul]
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨a, by rw [← zero_add (β a), ← ha]; ring⟩, rfl⟩)
      · rintro v ⟨i, ⟨a, rfl⟩, rfl⟩
        rw [add_sub_cancel_left]
        exact isEig_es_smul hc (hw i) a
    let g : {i // Eqv β (x i) y} → Fin R → PowerSeries CC := fun i => es (y - x i) • w i
    have hr : {v | ∃ i, Eqv β (x i) y ∧ v = es (y - x i) • w i} = Set.range g := by
      ext v
      exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e.symm⟩, fun ⟨i, e⟩ => ⟨i, i.2, e.symm⟩⟩
    have hli : LinearIndependent CC g := by
      rw [Fintype.linearIndependent_iff]
      intro c hcg i
      have h3 : ∑ l, (if hl : Eqv β (x l) y then C (c ⟨l, hl⟩) * es (y - x l) else 0) • w l = 0 := by
        rw [← hcg, ← Fintype.sum_subtype_add_sum_subtype (fun l => Eqv β (x l) y)]
        have z0 : ∑ l : {l // ¬ Eqv β (x l) y},
            (if hl : Eqv β (x l) y then C (c ⟨l, hl⟩) * es (y - x l) else 0) • w l = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [dif_neg l.2, zero_smul]
        rw [z0, add_zero]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dif_pos l.2]
        funext r
        simp [g, smul_eq_C_mul, mul_assoc]
      have h4 := congrFun (eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd h3) i
      simp only [dif_pos i.2, Pi.zero_apply] at h4
      simpa using (mul_eq_zero.mp h4).resolve_right (eigensection_es_ne_zero _)
    refine ⟨hsp, mem_Eig hc T y, ?_, ?_⟩
    · rw [hsp, hr]
      exact FiniteDimensional.span_of_finite CC (Set.finite_range g)
    · rw [hsp, hr, finrank_span_eq_card hli, Fintype.card_subtype]

end
end AbsoluteGrothendieck.W71.Ch
