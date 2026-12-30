import Mathlib

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule

open MvPowerSeries

noncomputable section

theorem pderiv_subst_mvPolynomial {K σ τ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (P : MvPolynomial σ K) (k : τ) :
    pderiv (R := K) k (subst a (P : MvPowerSeries σ K)) =
      ∑ i, subst a (pderiv (R := K) i (P : MvPowerSeries σ K)) * pderiv (R := K) k (a i) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    have h0 : ∀ i, pderiv (R := K) i (C r : MvPowerSeries σ K) = 0 := fun i => pderiv_C
    simp only [h0]
    have hz : subst a (0 : MvPowerSeries σ K) = 0 := by
      rw [← substAlgHom_apply ha, map_zero]
    rw [show subst a (C r : MvPowerSeries σ K) = (C r : MvPowerSeries τ K) from subst_C r,
      pderiv_C, hz]
    simp only [zero_mul, Finset.sum_const_zero]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, subst_add ha, add_mul]
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hP]
    have e1 : ∀ i, pderiv (R := K) i ((P : MvPowerSeries σ K) * X j) =
        (P : MvPowerSeries σ K) * Pi.single (M := fun _ => MvPowerSeries σ K) i 1 j +
          X j * pderiv (R := K) i (P : MvPowerSeries σ K) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [e1, subst_add ha, subst_mul ha, subst_X ha, smul_eq_mul]
    have e2 : ∀ i, subst a (Pi.single (M := fun _ => MvPowerSeries σ K) i 1 j) =
        Pi.single (M := fun _ => MvPowerSeries τ K) i 1 j := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same]
        rw [← substAlgHom_apply ha, map_one]
      · simp only [Pi.single_eq_of_ne' hij]
        rw [← substAlgHom_apply ha, map_zero]
    simp only [e2, add_mul, Finset.sum_add_distrib, mul_assoc]
    have e3 : ∑ i, subst a (P : MvPowerSeries σ K) *
        (Pi.single (M := fun _ => MvPowerSeries τ K) i 1 j * pderiv (R := K) k (a i)) =
        subst a (P : MvPowerSeries σ K) * pderiv (R := K) k (a j) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne' hb, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [e3, Finset.mul_sum]

theorem pderiv_subst_eq_sum {K σ τ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (f : MvPowerSeries σ K) (k : τ) :
    pderiv (R := K) k (subst a f) = ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i) := by
  let _ : UniformSpace K := ⊥
  have _ : DiscreteUniformity K := ⟨rfl⟩
  have _ : DiscreteTopology K := ⟨rfl⟩
  have _ : IsTopologicalRing K := inferInstance
  open MvPowerSeries.WithPiTopology in
  have hDs : ∀ i : σ, Continuous (fun f : MvPowerSeries σ K => pderiv (R := K) i f) := by
    intro i
    apply continuous_pi
    intro n
    have : (fun f : MvPowerSeries σ K => (pderiv (R := K) i f) n) =
        (fun x : K => x * ((n i : K) + 1)) ∘ (fun f => coeff (n + Finsupp.single i 1) f) := by
      funext f
      exact coeff_pderiv f n
    rw [this]
    exact continuous_of_discreteTopology.comp (continuous_coeff K _)
  open MvPowerSeries.WithPiTopology in
  have hDt : Continuous (fun f : MvPowerSeries τ K => pderiv (R := K) k f) := by
    apply continuous_pi
    intro n
    have : (fun f : MvPowerSeries τ K => (pderiv (R := K) k f) n) =
        (fun x : K => x * ((n k : K) + 1)) ∘ (fun f => coeff (n + Finsupp.single k 1) f) := by
      funext f
      exact coeff_pderiv f n
    rw [this]
    exact continuous_of_discreteTopology.comp (continuous_coeff K _)
  open MvPowerSeries.WithPiTopology in
  have hL : Continuous (fun f : MvPowerSeries σ K => pderiv (R := K) k (subst a f)) :=
    hDt.comp (continuous_subst ha)
  open MvPowerSeries.WithPiTopology in
  have hR : Continuous (fun f : MvPowerSeries σ K =>
      ∑ i, subst a (pderiv (R := K) i f) * pderiv (R := K) k (a i)) :=
    continuous_finsetSum _ fun i _ => ((continuous_subst ha).comp (hDs i)).mul continuous_const
  open MvPowerSeries.WithPiTopology in
  have hEq := (denseRange_toMvPowerSeries (R := K) (σ := σ)).equalizer hL hR
    (funext fun P => pderiv_subst_mvPolynomial ha P k)
  exact congrFun hEq f

theorem renameEquiv_pderiv {K σ τ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (i : σ) (φ : MvPowerSeries σ K) :
    renameEquiv K e (pderiv (R := K) i φ) = pderiv (R := K) (e i) (renameEquiv K e φ) := by
  have hX : HasSubst (X ∘ e : σ → MvPowerSeries τ K) := HasSubst.X_comp _
  show rename e (pderiv (R := K) i φ) = pderiv (R := K) (e i) (rename e φ)
  rw [rename_eq_subst, rename_eq_subst,
    pderiv_subst_eq_sum hX, Finset.sum_eq_single i]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp only [Function.comp_apply, pderiv_X]
    rw [Pi.single_eq_of_ne' (fun h => hj (e.injective h).symm), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule
