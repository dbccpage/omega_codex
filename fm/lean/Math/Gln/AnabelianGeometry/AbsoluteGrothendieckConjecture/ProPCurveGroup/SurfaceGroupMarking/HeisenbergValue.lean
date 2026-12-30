import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.HeisenbergCupPairing

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P] {p : ℕ} (K K' : P →* Multiplicative (ZMod p)) (μ : P → ZMod p)
  (hμ : ∀ v w, μ (v * w) = μ v + μ w + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' w))
include hμ

theorem mk_heis {m n' : ℕ} (f : Fin m → P) (x : Fin (n' + 1) → P) (A : Fin m → Fin m → ℤ)
    (hA : ((List.ofFn x).prod : P ⧸ mk_L P 2) = ((∏ i, ∏ k, mk_lam (Abelianization.of (f i))
      (Abelianization.of (f k)) ^ A i k : Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2))
    (hK'x : ∀ c, K' (x c) = 1) (hμx : ∀ c : Fin n', μ (x c.castSucc) = 0) :
    ∑ i, ∑ k, (A i k : ZMod p) * (Multiplicative.toAdd (K (f i)) * Multiplicative.toAdd (K' (f k)) -
      Multiplicative.toAdd (K (f k)) * Multiplicative.toAdd (K' (f i))) = μ (x (Fin.last n')) := by
  have hc1 : ∀ i k, ⁅f i, f k⁆ ^ A i k ∈ mk_L P 1 := fun i k =>
    Subgroup.zpow_mem _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top (f i)) (Subgroup.mem_top (f k))) _
  have hin : ∀ i, (List.ofFn fun k => ⁅f i, f k⁆ ^ A i k).prod ∈ mk_L P 1 := fun i =>
    Subgroup.list_prod_mem _ fun y hy => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
      exact hc1 i k
  let ζ : P := (List.ofFn fun i => (List.ofFn fun k => ⁅f i, f k⁆ ^ A i k).prod).prod
  have e1 : ∀ i, ((List.ofFn fun k => ⁅f i, f k⁆ ^ A i k).prod : P ⧸ mk_L P 2) =
      ((∏ k, mk_lam (Abelianization.of (f i)) (Abelianization.of (f k)) ^ A i k :
        Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) := by
    intro i
    rw [mk_cen_prod]
    refine (mk_map_prod (QuotientGroup.mk' (mk_L P 2)) _).trans (congrArg List.prod (congrArg List.ofFn
      (funext fun k => ?_)))
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk_zpow, Subgroup.coe_zpow, mk_lam_of]
  have hζ : (ζ : P ⧸ mk_L P 2) = ((∏ i, ∏ k, mk_lam (Abelianization.of (f i))
      (Abelianization.of (f k)) ^ A i k : Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) := by
    rw [mk_cen_prod]
    exact (mk_map_prod (QuotientGroup.mk' (mk_L P 2)) _).trans (congrArg List.prod (congrArg List.ofFn
      (funext fun i => e1 i)))
  have hmod : ζ⁻¹ * (List.ofFn x).prod ∈ mk_L P 2 := QuotientGroup.eq.1 (hζ.trans hA.symm)
  have h1 : μ (List.ofFn x).prod = μ ζ := by
    rw [← mk_mu_mod K K' μ hμ ζ hmod, mul_inv_cancel_left]
  rw [mk_mu_prod K K' μ hμ x hK'x, Fin.sum_univ_castSucc] at h1
  simp only [hμx, Finset.sum_const_zero, zero_add] at h1
  rw [h1, mk_mu_prod K K' μ hμ _ (fun i => character_eq_one_of_mem_lowerCentralSeries_one K' (hin i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mk_mu_prod K K' μ hμ _ (fun k => character_eq_one_of_mem_lowerCentralSeries_one K' (hc1 i k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mk_mu_zpow K K' μ hμ (Subgroup.commutator_mem_commutator (Subgroup.mem_top (f i)) (Subgroup.mem_top (f k))),
    mk_mu_comm K K' μ hμ]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
