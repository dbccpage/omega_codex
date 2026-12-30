import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.CyclesToEigenbasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.KernelModuloSaturation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n : ℕ}

theorem exists_line_basis_with_dual_rows {L : LeafModule₂ p CC 0 h R f} (H : leafCompatibility L) (hR : R = n + f + 1) :
    ∃ (z φ : Fin n → Fin R → PS 0 CC) (c : PS 0 CC), c ≠ 0 ∧
      cycleRowDuality L z fun i => (ik c : LeafSeriesFractionField 0 CC)⁻¹ • fun r => ik (φ i r) := by
  classical
  have := isPrincipalIdealRing_mvPowerSeries_fin_one CC
  obtain ⟨r0, hr0⟩ := H.d_ne
  have hind : LinearIndependent (PS 0 CC) L.ρ := Fintype.linearIndependent_iff.mpr fun g hg k => by
    obtain ⟨u, hu⟩ := H.uni r0 k
    have h2 := congrArg (integralRowFunctional u) hg
    simp only [map_sum, map_smul, integralRowFunctional_apply u (L.ρ _), hu, map_zero] at h2
    simpa [hr0] using h2
  obtain ⟨z, φ, h1, h2, h3, h4⟩ := exists_kernel_generators_modulo_saturation (O := PS 0 CC) hR L.d r0 hr0 L.ρ hind fun k => by
    rw [← H.d_ρ k, dotProduct_comm]; rfl
  have hc := toFraction_ne_zero hr0
  refine ⟨z, φ, L.d r0, hr0, h1, fun i => (k2_W1_iff L _).mpr fun k => ?_, fun i j => ?_, fun x hx => ?_⟩
  · rw [rowFunctional_smul, rowFunctional_integral, show integralRowFunctional (φ i) (L.ρ k) = 0 from h2 i k, map_zero, mul_zero]
  · rw [rowFunctional_smul, rowFunctional_integral, show integralRowFunctional (φ i) (z j) = _ from h3 i j]
    split_ifs
    · exact inv_mul_cancel₀ hc
    · simp
  · obtain ⟨t, c, hc0, ht⟩ := h4 x hx
    refine ⟨t, fun ψ hψ => ?_⟩
    have := k2_N_ker L (rowFunctional ψ) ((k2_W1_iff L ψ).mp hψ) ht
    rw [map_smul, Algebra.smul_def, mul_eq_zero_iff_left (toFraction_ne_zero hc0), map_sub, sub_eq_zero, map_sum] at this
    simp only [map_smul] at this
    simpa only [Algebra.smul_def] using this

theorem dt_Th_eq_Eu_dt {L : LeafModule₂ p CC m h R f} (H : leafCompatibility L) (x : Fin R → PS m CC) :
    integralRowFunctional L.d (k2_Th L x) = WeightedEulerOperator L.w (integralRowFunctional L.d x) := by
  simp only [integralRowFunctional_apply, k2_Th_apply, seriesEuler_sum, seriesEuler_mul, ← H.d_th, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [add_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def rankOneCorrectedLeaf (L : LeafModule₂ p CC m h R f) (y : Fin R → PS m CC) : LeafModule₂ p CC m h R f :=
  { L with T := Matrix.of fun r l => L.T r l - y r * L.d l }

theorem L_A (L : LeafModule₂ p CC m h R f) (y x : Fin R → PS m CC) :
    k1_A (rankOneCorrectedLeaf L y) x = k2_Th L x - integralRowFunctional L.d x • y := by
  funext r
  simp only [k1_A_apply, rankOneCorrectedLeaf, Matrix.of_apply, Pi.sub_apply, k2_Th_apply, integralRowFunctional_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem exists_localEigenbasis_weights [CharZero CC] {L : LeafModule₂ p CC 0 h R f} (H : leafCompatibility L) (hR : R = n + f + 1) (y : Fin R → PS 0 CC)
    (hρ : k1_St (rankOneCorrectedLeaf L y))
    (he : ∀ j r, Pi.single r 1 ∈ k1_Kl (k1_A (rankOneCorrectedLeaf L y)) (k1_S (rankOneCorrectedLeaf L y) j) (k1_A_S _ hρ j)) :
    ∃ wt : Fin n → ℤ, L.Loc wt := by
  classical
  obtain ⟨z, φ, c, hc, B⟩ := exists_line_basis_with_dual_rows H hR
  obtain ⟨a, ha⟩ := k1_J_cancel hc
  set ψ : Fin n → Fin R → LeafSeriesFractionField 0 CC := fun i => (ik c : LeafSeriesFractionField 0 CC)⁻¹ • fun r => ik (φ i r) with hψ
  have hφ : ∀ i x, ik (integralRowFunctional (φ i) x) = rowFunctional (ψ i) x * ik c := fun i x => by
    rw [hψ, rowFunctional_smul, rowFunctional_integral, mul_right_comm, inv_mul_cancel₀ (toFraction_ne_zero hc), one_mul]
  clear_value ψ
  have hTh : ∀ x, integralRowFunctional L.d x = 0 → integralRowFunctional L.d (k2_Th L x) = 0 := fun x hx => by rw [dt_Th_eq_Eu_dt H, hx, seriesEuler_zero]
  have co : ∀ x, integralRowFunctional L.d x = 0 → ∃ t : Fin n → PS 0 CC, ∀ i, rowFunctional (ψ i) x = ik (t i) := fun x hx => by
    obtain ⟨t, ht⟩ := B.val x hx
    exact ⟨t, fun i => by simp [ht _ (B.w1 i), B.dual]⟩
  choose TQ hTQ using fun j => co _ (hTh _ (B.zd j))
  let LQ : LeafModule₂ p CC 0 h n 0 := ⟨L.β, L.w, Matrix.of fun i j => TQ j i, 0, Fin.elim0⟩
  have rel : ∀ x (t : Fin n → PS 0 CC), integralRowFunctional L.d x = 0 → (∀ i, rowFunctional (ψ i) x = ik (t i)) →
      ∀ i, rowFunctional (ψ i) (k2_Th L x) = ik (k1_A LQ t i) := fun x t hx ht i => by
    obtain ⟨t', ht'⟩ := B.val x hx
    have e : t' = t := funext fun j => toFraction_injective₂ (by rw [← ht, ht' _ (B.w1 j)]; simp [B.dual])
    have h1 := ht' _ (theta_mem_leafCocycles H _ (B.w1 i))
    have h2 : ∀ j, EulerDerivationFractionField L.w (rowFunctional (ψ i) (z j)) = 0 := fun j => by
      rw [B.dual]; split_ifs; exacts [fractionEuler_one _, fractionEuler_zero _]
    simp only [rowFunctional_sen, h2, hTQ, ht, fractionEuler_toFraction, e, zero_sub, mul_neg, Finset.sum_neg_distrib] at h1
    simp only [k1_A_apply, LQ, Matrix.of_apply, map_add, map_sum, map_mul, mul_comm (ik (TQ _ _) : LeafSeriesFractionField 0 CC)]
    linear_combination -h1
  have zz : ∀ t : Fin n → PS 0 CC, integralRowFunctional L.d (∑ j, t j • z j) = 0 ∧ ∀ i, rowFunctional (ψ i) (∑ j, t j • z j) = ik (t i) :=
    fun t => ⟨by simp [B.zd], fun i => by
      simp only [map_sum, map_smul, B.dual]
      simp [Algebra.smul_def]⟩
  have hQ : k1_St LQ := fun k => k.elim0
  obtain ⟨G, ε, wa, hG, hε, hs⟩ := exists_eigenbasis_with_dual_rows LQ hQ fun j r => by
    obtain ⟨s, hs⟩ := k1_Kl_top _ hρ (j + a) (he _) (∑ i, (Pi.single r 1 : Fin n → PS 0 CC) i • z i)
    have h0 := zz (Pi.single r 1)
    generalize (∑ i, (Pi.single r 1 : Fin n → PS 0 CC) i • z i) = x at hs h0
    have key : ∀ s : Finset ℤ, integralRowFunctional L.d (Polynomial.aeval (k1_A (rankOneCorrectedLeaf L y)) (integerRootPolynomial CC s) x) = 0 ∧
        ∀ i, rowFunctional (ψ i) (Polynomial.aeval (k1_A (rankOneCorrectedLeaf L y)) (integerRootPolynomial CC s) x) =
          ik (Polynomial.aeval (k1_A LQ) (integerRootPolynomial CC s) (Pi.single r 1) i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa only [integerRootPolynomial, Finset.prod_empty, map_one, Module.End.one_apply] using h0
      | insert u s hu ih =>
        have e : ∀ {k : ℕ} (v : Fin k → PS 0 CC), (u : CC) • v = (C (u : CC) : PS 0 CC) • v :=
          fun v => funext fun _ => smul_eq_C_mul _ _
        rw [aeval_integerRootPolynomial_insert _ _ _ hu, aeval_integerRootPolynomial_insert _ _ _ hu, L_A, ih.1, zero_smul, sub_zero, e, e]
        refine ⟨by rw [map_sub, map_smul, hTh _ ih.1, ih.1, smul_zero, sub_zero], fun i => ?_⟩
        rw [map_sub, map_smul, rel _ _ ih.1 ih.2, ih.2, Algebra.smul_def, Pi.sub_apply, map_sub, Pi.smul_apply,
          smul_eq_mul, map_mul]
    refine ⟨s, k1_S_J _ fun i => ha _ _ ?_⟩
    obtain ⟨q, hq⟩ := hs
    have h1 := hφ i (Polynomial.aeval (k1_A (rankOneCorrectedLeaf L y)) (integerRootPolynomial CC s) x - ∑ k, q k • L.ρ k)
    rw [map_sub (rowFunctional (ψ i)), (key s).2, map_sum] at h1
    simp only [map_smul, (k2_W1_iff L _).mp (B.w1 i), smul_zero, Finset.sum_const_zero, sub_zero] at h1
    rw [← map_mul] at h1
    rw [← toFraction_injective₂ h1, integralRowFunctional_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_left _ _ (hq l)
  have pr : ∀ a x (t : Fin n → PS 0 CC), (∀ i, rowFunctional (ψ i) x = ik (t i)) →
      rowFunctional (∑ i, (ik (ε a i) : LeafSeriesFractionField 0 CC) • ψ i) x = ik (integralRowFunctional (ε a) t) := fun a x t ht => by
    simp only [rowFunctional_sum, ht, integralRowFunctional_apply, map_sum, map_mul]
  refine ⟨_, localEigenbasis_of_cycleRowDuality H (z := fun a => ∑ j, G a j • z j) (ψ := fun a => ∑ i, (ik (ε a i) : LeafSeriesFractionField 0 CC) • ψ i)
    ⟨fun a => (zz _).1, fun a => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (B.w1 i), fun a b => ?_,
      fun x hx => ?_⟩ wa fun a b => ?_⟩
  · rw [pr _ _ _ (zz _).2, hε, apply_ite ik, map_one, map_zero]
  · obtain ⟨t, ht⟩ := B.val x hx
    refine ⟨fun a => integralRowFunctional (ε a) t, fun χ hχ => ?_⟩
    rw [ht χ hχ]
    conv_lhs => rw [hs t]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_smul, Finset.sum_mul,
      Finset.mul_sum]
    simp only [Algebra.smul_def, mul_assoc]
    exact Finset.sum_comm
  · rw [pr _ _ _ (rel _ _ (zz _).1 (zz _).2), hG, show (wa b : CC) • G b = (C (wa b : CC) : PS 0 CC) • G b from
      funext fun _ => smul_eq_C_mul _ _, map_smul, hε]
    split_ifs <;> simp

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
