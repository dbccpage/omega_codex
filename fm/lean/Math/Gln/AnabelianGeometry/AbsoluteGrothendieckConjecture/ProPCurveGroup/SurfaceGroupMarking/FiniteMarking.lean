import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.RelationModuloThirdTerm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights
variable (p : ℕ) [Fact p.Prime]

theorem mk_fin {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {n' d : ℕ} (x : Fin (n' + 1) → P)
    (y : Fin d → P) (hf : ∀ χ : P →* Multiplicative (ZMod p), (∀ c, χ (x c) = 1) → (∀ j, χ (y j) = 1) → χ = 1)
    (hx : (List.ofFn x).prod ∈ commutator P)
    (hH : ∀ κ : Fin d → ZMod p, κ ≠ 0 → ∃ (K K' : P →* Multiplicative (ZMod p)) (μ : P → ZMod p),
      (∀ v w, μ (v * w) = μ v + μ w + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' w)) ∧
      (∀ c, K (x c) = 1) ∧ (∀ c, K' (x c) = 1) ∧ (∀ j, Multiplicative.toAdd (K (y j)) = κ j) ∧
      μ (x (Fin.last n')) ≠ 0 ∧ ∀ c : Fin n', μ (x c.castSucc) = 0) :
    ∃ (g : ℕ) (α β : Fin g → P) (u : Fin (n' + 1) → P), d = 2 * g ∧
      rel α β (fun c => u c * x c * (u c)⁻¹) = 1 ∧
      ∀ χ : P →* Multiplicative (ZMod p), (∀ i, χ (α i) = 1) → (∀ i, χ (β i) = 1) → (∀ c, χ (x c) = 1) → χ = 1 := by
  have hgen : Subgroup.closure (Set.range x ∪ Set.range y) = ⊤ := by
    by_contra hne
    obtain ⟨χ, h1, h2⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p P hP _ hne
    exact h1 (hf χ (fun c => h2 _ (Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)))
      (fun c => h2 _ (Subgroup.subset_closure (Or.inr ⟨c, rfl⟩))))
  obtain ⟨N, hN⟩ := IsPGroup.iff_card.1 hP
  have hq : ∀ z : P, z ^ p ^ (N + 1) = 1 := fun z => by
    rw [pow_succ, pow_mul, ← hN, pow_card_eq_one', one_pow]
  obtain ⟨u, A, hA⟩ := mk_step1 x y hgen hx
  obtain ⟨g, a, b, hd, hW, hs⟩ := mk_lin p N (fun i j => A j i - A i j) (fun i => sub_self _)
    (fun i j => by ring) (fun κ hκ => by
      by_contra hne
      obtain ⟨K, K', μ, hμ, h1, h2, h3, h4, h5⟩ := hH κ hne
      exact h4 (heisenberg_apply_last_eq_zero x u y A hA K K' μ hμ h1 h2 h5 fun j => by simp only [h3]; exact hκ j))
  have hr := rel_prod_pow_mem_lowerCentralSeries_two hq _ y A hA a b hW
  have hw : ∀ (χ : P →* Multiplicative (ZMod p)) (v : Fin d → ℤ), χ (List.ofFn fun i => y i ^ v i).prod = 1 →
      ∑ i, Multiplicative.toAdd (χ (y i)) * (v i : ZMod p) = 0 := fun χ v h => by
    have := congrArg Multiplicative.toAdd h
    rw [mk_word, toAdd_prod, toAdd_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [toAdd_zpow, zsmul_eq_mul, mul_comm]
  have hG : ∀ χ : P →* Multiplicative (ZMod p), (∀ l, χ (List.ofFn fun i => y i ^ a l i).prod = 1) →
      (∀ l, χ (List.ofFn fun i => y i ^ b l i).prod = 1) → (∀ c, χ (x c) = 1) → χ = 1 := fun χ h1 h2 h3 =>
    hf χ h3 fun j => congrFun (hs (fun i => Multiplicative.toAdd (χ (y i))) (fun l => hw χ _ (h1 l))
      (fun l => hw χ _ (h2 l))) j
  obtain ⟨α, β, u', ha, hb, hr'⟩ := mk_core p hP _ _ _ (by
    by_contra hne
    obtain ⟨χ, h1, h2⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p P hP _ hne
    have h3 := fun i => h2 _ (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_range_self i)))
    refine h1 (hG χ (fun l => ?_) (fun l => ?_) (fun c => ?_))
    · simpa only [Fin.append_left] using h3 (Fin.castAdd _ (Fin.castAdd _ l))
    · simpa only [Fin.append_left, Fin.append_right] using h3 (Fin.castAdd _ (Fin.natAdd _ l))
    · have := h3 (Fin.natAdd _ c)
      simp only [Fin.append_right, map_mul, map_inv] at this
      rwa [mul_inv_cancel_comm] at this) hr
  refine ⟨g, α, β, fun c => u' c * u c, hd, ?_, fun χ h1 h2 h3 => hG χ (fun l => ?_) (fun l => ?_) h3⟩
  · rw [← hr']
    congr 1
    funext c
    group
  · have := character_eq_one_of_mem_lowerCentralSeries_one χ (ha l)
    rwa [map_mul, map_inv, h1, mul_one, inv_eq_one] at this
  · have := character_eq_one_of_mem_lowerCentralSeries_one χ (hb l)
    rwa [map_mul, map_inv, h2, mul_one, inv_eq_one] at this

end AbsoluteGrothendieck.CurveSurfaceGroup
