import Mathlib

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open MvPowerSeries

noncomputable section

theorem pderiv_subst_mvPolynomial_chain_rule {K : Type*} [CommRing K] {h g : ℕ} {a : Fin h → MvPowerSeries (Fin g) K}
    (ha : HasSubst a) (P : MvPolynomial (Fin h) K) (k : Fin g) :
    pderiv (R := K) k (subst a (P : MvPowerSeries (Fin h) K)) =
      ∑ i, subst a (pderiv (R := K) i (P : MvPowerSeries (Fin h) K)) * pderiv (R := K) k (a i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    have h0 : ∀ i, pderiv (R := K) i (C r : MvPowerSeries (Fin h) K) = 0 := fun i => pderiv_C
    simp only [h0]
    have hz : subst a (0 : MvPowerSeries (Fin h) K) = 0 := by
      rw [← substAlgHom_apply ha, map_zero]
    rw [show subst a (C r : MvPowerSeries (Fin h) K) = (C r : MvPowerSeries (Fin g) K) from subst_C r,
      pderiv_C, hz]
    simp only [zero_mul, Finset.sum_const_zero]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, subst_add ha, add_mul]
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hP]
    have e1 : ∀ i, pderiv (R := K) i ((P : MvPowerSeries (Fin h) K) * X j) =
        (P : MvPowerSeries (Fin h) K) * Pi.single (M := fun _ => MvPowerSeries (Fin h) K) i 1 j +
          X j * pderiv (R := K) i (P : MvPowerSeries (Fin h) K) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [e1, subst_add ha, subst_mul ha, subst_X ha, smul_eq_mul]
    have e2 : ∀ i, subst a (Pi.single (M := fun _ => MvPowerSeries (Fin h) K) i 1 j) =
        Pi.single (M := fun _ => MvPowerSeries (Fin g) K) i 1 j := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same]
        rw [← substAlgHom_apply ha, map_one]
      · simp only [Pi.single_eq_of_ne' hij]
        rw [← substAlgHom_apply ha, map_zero]
    simp only [e2, add_mul, Finset.sum_add_distrib, mul_assoc]
    have e3 : ∑ i, subst a (P : MvPowerSeries (Fin h) K) *
        (Pi.single (M := fun _ => MvPowerSeries (Fin g) K) i 1 j * pderiv (R := K) k (a i)) =
        subst a (P : MvPowerSeries (Fin h) K) * pderiv (R := K) k (a j) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne' hb, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [e3, Finset.mul_sum]

theorem pderiv_subst_mvPowerSeries_chain_rule {K : Type*} [CommRing K] {h g : ℕ} {a : Fin h → MvPowerSeries (Fin g) K}
    (ha : HasSubst a) (f : MvPowerSeries (Fin h) K) (k : Fin g) :
    pderiv (R := K) k (subst a f) = ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i) := by
  let _ : UniformSpace K := ⊥
  have _ : DiscreteUniformity K := ⟨rfl⟩
  have _ : DiscreteTopology K := ⟨rfl⟩
  have _ : IsTopologicalRing K := inferInstance
  open MvPowerSeries.WithPiTopology in
  have hD : ∀ {m : ℕ} (i : Fin m), Continuous (fun f : MvPowerSeries (Fin m) K => pderiv (R := K) i f) := by
    intro m i
    apply continuous_pi
    intro n
    have : (fun f : MvPowerSeries (Fin m) K => (pderiv (R := K) i f) n) =
        (fun x : K => x * ((n i : K) + 1)) ∘ (fun f => coeff (n + Finsupp.single i 1) f) := by
      funext f
      exact coeff_pderiv f n
    rw [this]
    exact continuous_of_discreteTopology.comp (continuous_coeff K _)
  open MvPowerSeries.WithPiTopology in
  have hL : Continuous (fun f : MvPowerSeries (Fin h) K => pderiv (R := K) k (subst a f)) :=
    (hD k).comp (continuous_subst ha)
  open MvPowerSeries.WithPiTopology in
  have hR : Continuous (fun f : MvPowerSeries (Fin h) K =>
      ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i)) :=
    continuous_finsetSum _ fun i _ => ((continuous_subst ha).comp (hD i)).mul continuous_const
  open MvPowerSeries.WithPiTopology in
  have hEq := (denseRange_toMvPowerSeries (R := K) (σ := Fin h)).equalizer hL hR
    (funext fun P => pderiv_subst_mvPolynomial_chain_rule ha P k)
  exact congrFun hEq f

theorem eq_zero_of_pderiv {K : Type*} [Field K] [CharZero K] {g : ℕ}
    {f : MvPowerSeries (Fin g) K} (h0 : constantCoeff f = 0) (hd : ∀ k, pderiv (R := K) k f = 0) : f = 0 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [hd i, map_zero]
  · rw [h0, map_zero]

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
