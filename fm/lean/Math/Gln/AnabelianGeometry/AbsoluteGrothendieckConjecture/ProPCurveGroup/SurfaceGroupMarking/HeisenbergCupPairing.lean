import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.SecondTermExpansion

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P] {p : ℕ} (K K' : P →* Multiplicative (ZMod p)) (μ : P → ZMod p)
  (hμ : ∀ v w, μ (v * w) = μ v + μ w + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' w))
include hμ

theorem mk_mu_one : μ 1 = 0 := by
  have := hμ 1 1
  rw [mul_one, map_one, toAdd_one, zero_mul, add_zero] at this
  linear_combination -this

theorem mk_mu_inv (v : P) : μ v⁻¹ = -μ v + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' v) := by
  have := hμ v v⁻¹
  rw [mul_inv_cancel, mk_mu_one K K' μ hμ, map_inv, toAdd_inv] at this
  linear_combination -this

theorem mk_mu_comm (a b : P) : μ ⁅a, b⁆ = Multiplicative.toAdd (K a) * Multiplicative.toAdd (K' b) -
    Multiplicative.toAdd (K b) * Multiplicative.toAdd (K' a) := by
  rw [commutatorElement_def, hμ, hμ, hμ, mk_mu_inv K K' μ hμ, mk_mu_inv K K' μ hμ]
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  ring

omit hμ in
theorem character_eq_one_of_mem_lowerCentralSeries_one (K : P →* Multiplicative (ZMod p)) {z : P} (hz : z ∈ mk_L P 1) : K z = 1 := by
  have hz' : z ∈ commutator P := by rw [← Subgroup.top_lowerCentralSeries_one]; exact hz
  exact Abelianization.commutator_subset_ker K hz'

theorem mk_mu_L2 {z : P} (hz : z ∈ mk_L P 2) : μ z = 0 := by
  let T : Subgroup P :=
    { carrier := {z | z ∈ mk_L P 1 ∧ μ z = 0}
      one_mem' := ⟨Subgroup.one_mem _, mk_mu_one K K' μ hμ⟩
      mul_mem' := fun {v w} hv hw => ⟨Subgroup.mul_mem _ hv.1 hw.1, by
        rw [hμ, hv.2, hw.2, character_eq_one_of_mem_lowerCentralSeries_one K hv.1, toAdd_one]; ring⟩
      inv_mem' := fun {v} hv => ⟨inv_mem hv.1, by rw [mk_mu_inv K K' μ hμ, hv.2, character_eq_one_of_mem_lowerCentralSeries_one K hv.1, toAdd_one]; ring⟩ }
  have key : ⁅mk_L P 1, ⊤⁆ ≤ T := by
    rw [Subgroup.commutator_le]
    intro c hc b _
    refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top b), ?_⟩
    rw [mk_mu_comm K K' μ hμ, character_eq_one_of_mem_lowerCentralSeries_one K hc, character_eq_one_of_mem_lowerCentralSeries_one K' hc, toAdd_one]
    ring
  exact (key hz).2

theorem mk_mu_mod (z : P) {t : P} (ht : t ∈ mk_L P 2) : μ (z * t) = μ z := by
  have ht1 : t ∈ mk_L P 1 := (⊤ : Subgroup P).lowerCentralSeries_antitone (by norm_num : 1 ≤ 2) ht
  rw [hμ, mk_mu_L2 K K' μ hμ ht, character_eq_one_of_mem_lowerCentralSeries_one K' ht1, toAdd_one]
  ring

theorem mk_mu_prod : ∀ {r : ℕ} (z : Fin r → P), (∀ c, K' (z c) = 1) →
    μ (List.ofFn z).prod = ∑ c, μ (z c)
  | 0, z, _ => by simp [mk_mu_one K K' μ hμ]
  | r + 1, z, h => by
    rw [List.ofFn_succ, List.prod_cons, hμ, mk_mu_prod (fun c => z c.succ) (fun c => h _), Fin.sum_univ_succ,
      mk_map_prod K', List.prod_eq_one (fun a ha => by
        obtain ⟨c, rfl⟩ := List.mem_ofFn.1 ha
        exact h _), toAdd_one]
    ring

theorem mk_mu_zpow {z : P} (hz : z ∈ mk_L P 1) (a : ℤ) : μ (z ^ a) = a * μ z := by
  let φ : mk_L P 1 →* Multiplicative (ZMod p) :=
    { toFun := fun w => Multiplicative.ofAdd (μ w)
      map_one' := by simp [mk_mu_one K K' μ hμ]
      map_mul' := fun v w => by
        show Multiplicative.ofAdd (μ (v * w)) = Multiplicative.ofAdd (μ v) * Multiplicative.ofAdd (μ w)
        rw [hμ, character_eq_one_of_mem_lowerCentralSeries_one K v.2, toAdd_one, zero_mul, add_zero, ofAdd_add] }
  have e := congrArg Multiplicative.toAdd (map_zpow φ ⟨z, hz⟩ a)
  rw [toAdd_zpow] at e
  exact e.trans (zsmul_eq_mul _ _)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
