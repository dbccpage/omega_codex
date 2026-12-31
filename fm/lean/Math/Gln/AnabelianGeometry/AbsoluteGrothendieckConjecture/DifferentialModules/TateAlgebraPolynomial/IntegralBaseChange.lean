import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.PolynomialFromRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.ChangeOfBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Integrality

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem norm_le_one_of_integral_change_basis (y : Point CC μ0 r) (x l : CC) (h0 : 0 ≤ μ0) (hl : μ0 < ‖l‖) {m : ℕ}
    (b : Fin m → Fin r → y.Ψ) (U P Z : Matrix (Fin m) (Fin m) y.Ψ)
    (hU : ∀ j, y.sh x (b j) = l • ∑ i, U i j • b i) (hUn : ∀ i j, ‖U i j‖ ≤ 1)
    (hPn : ∀ i j, ‖P i j‖ ≤ 1) (hPd : ‖P.det‖ = 1) (v : Fin m → Fin r → y.Ψ)
    (hv : ∀ j, v j = ∑ i, P i j • b i) (hli : LinearIndependent y.Ψ v)
    (hZ : ∀ j, y.sh x (v j) = l • ∑ i, Z i j • v i) : ∀ i j, ‖Z i j‖ ≤ 1 := by
  have hl0 : 0 < ‖l‖ := lt_of_le_of_lt h0 hl
  have hl1 : l ≠ 0 := norm_pos_iff.1 hl0
  let δ : y.Ψ →+ y.Ψ := AddMonoidHom.mk' (fun f => l⁻¹ • y.D f) (fun a c => by rw [map_add, smul_add])
  let Ut : (Fin r → y.Ψ) →+ (Fin r → y.Ψ) :=
    AddMonoidHom.mk' (fun w => l⁻¹ • y.sh x w) (fun a c => by rw [map_add, smul_add])
  have hδ : ∀ f : y.Ψ, ‖f‖ ≤ 1 → ‖δ f‖ ≤ 1 := by
    intro f hf
    show ‖l⁻¹ • y.D f‖ ≤ 1
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ hl0, mul_one]
    exact (y.D_le f).trans ((mul_le_of_le_one_right h0 hf).trans hl.le)
  have hUl : ∀ (f : y.Ψ) w, w ∈ (⊤ : Submodule y.Ψ (Fin r → y.Ψ)) → Ut (f • w) = δ f • w + f • Ut w := by
    intro f w _
    show l⁻¹ • y.sh x (f • w) = (l⁻¹ • y.D f) • w + f • l⁻¹ • y.sh x w
    rw [point_sh_smul, smul_add, smul_assoc, smul_comm f l⁻¹]
  let A0 : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring y.Ψ) := fun i j => ⟨U i j, hUn i j⟩
  let P0 : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring y.Ψ) := fun i j => ⟨P i j, hPn i j⟩
  have hP0 : P0.map (AbsoluteGrothendieck.ultrametricUnitBallSubring y.Ψ).subtype = P := rfl
  obtain ⟨Q, hPQ, -⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.integralMatrixInvertibleOfDetNormOne_thm y.Ψ m P0 (by rw [hP0]; exact hPd)
  obtain ⟨A', hA'⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.exists_integral_matrix_changeOfBasis δ hδ Ut ⊤ hUl b (fun _ => trivial) A0 (fun j => by
    show l⁻¹ • y.sh x (b j) = ∑ i, U i j • b i
    rw [hU, inv_smul_smul₀ hl1]) P0 Q hPQ
  intro i j
  have h1 : ∑ k, Z k j • v k = ∑ k, (A' k j : y.Ψ) • v k := by
    have h2 : l⁻¹ • y.sh x (∑ i, P i j • b i) = ∑ k, (A' k j : y.Ψ) • ∑ i, P i k • b i := hA' j
    simp_rw [← hv] at h2
    rw [← h2, hZ, inv_smul_smul₀ hl1]
  have h3 : Z i j - (A' i j : y.Ψ) = 0 :=
    Fintype.linearIndependent_iff.1 hli (fun k => Z k j - (A' k j : y.Ψ)) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) i
  rw [sub_eq_zero.1 h3]
  exact (A' i j).2

theorem card_eq_of_span_range_eq {S : Type} [Field S] {m m' : ℕ} (v : Fin m → Fin r → S) (b : Fin m' → Fin r → S)
    (hv : LinearIndependent S v) (hb : LinearIndependent S b)
    (h : Submodule.span S (Set.range v) = Submodule.span S (Set.range b)) : m' = m := by
  have h1 := finrank_span_eq_card hv
  have h2 := finrank_span_eq_card hb
  rw [h, h2] at h1
  simpa using h1

theorem exists_det_ne_zero_of_span_range_eq {S : Type} [Field S] {m : ℕ} (v b : Fin m → Fin r → S)
    (hb : LinearIndependent S b)
    (h : Submodule.span S (Set.range v) = Submodule.span S (Set.range b)) :
    ∃ g : Matrix (Fin m) (Fin m) S, g.det ≠ 0 ∧ ∀ j, b j = ∑ i, g i j • v i := by
  have h1 : ∀ j, ∃ c : Fin m → S, ∑ i, c i • v i = b j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun S).1 (h ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using h1
  refine ⟨Matrix.of fun i j => c j i, fun hd => ?_, fun j => (hc j).symm⟩
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ha0 (funext (Fintype.linearIndependent_iff.1 hb a ?_))
  simp_rw [← hc]
  rw [sum_smul_sum_smul_eq a (Matrix.of fun i j => c j i) v |>.symm.symm |> fun e => (by simpa using e :
    ∑ i, a i • ∑ k, c i k • v k = ∑ k, (∑ i, c i k * a i) • v k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∑ i, c i k * a i = 0 := congrFun ha k
  rw [this, zero_smul]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
