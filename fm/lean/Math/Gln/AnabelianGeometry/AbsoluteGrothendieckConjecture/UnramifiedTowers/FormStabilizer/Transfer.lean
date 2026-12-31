import Mathlib

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
noncomputable section

theorem exists_transfer_of_normal {G K : Type} [Group G] [AddCommGroup K] (N : Subgroup G) [hN : N.Normal] [Fintype (G ⧸ N)]
    (w : G → K) (hw : ∀ v ∈ N, ∀ v' ∈ N, w (v * v') = w v + w v') :
    ∃ W : G → K, (∀ a b, W (a * b) = W a + W b) ∧
      ∀ v ∈ N, W v = ∑ q : G ⧸ N, w (q.out⁻¹ * v * q.out) := by
  have hm : ∀ (a : G) (q : G ⧸ N), (a • q).out⁻¹ * a * q.out ∈ N := by
    intro a q
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  refine ⟨fun a => ∑ q : G ⧸ N, w ((a • q).out⁻¹ * a * q.out), fun a b => ?_, fun v hv => ?_⟩
  · have e : ∑ q : G ⧸ N, w ((a • q).out⁻¹ * a * q.out) =
        ∑ q : G ⧸ N, w ((a • b • q).out⁻¹ * a * (b • q).out) :=
      (Equiv.sum_comp (MulAction.toPerm b) fun q : G ⧸ N => w ((a • q).out⁻¹ * a * q.out)).symm
    show _ = (∑ q : G ⧸ N, w ((a • q).out⁻¹ * a * q.out)) + _
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hw _ (hm a (b • q)) _ (hm b q), mul_smul]
    congr 1
    group
  · refine Finset.sum_congr rfl fun q _ => ?_
    have : v • q = q := by
      rw [← MulAction.Quotient.coe_smul_out, smul_eq_mul, eq_comm]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [QuotientGroup.eq, ← mul_assoc]
      simpa using hN.conj_mem v hv q.out⁻¹
    rw [this]

theorem exists_transfer_of_normal_of_le {G K : Type} [Group G] [AddCommGroup K] (V H : Subgroup G) [hN : V.Normal] [V.FiniteIndex]
    (hle : V ≤ H) (w : G → K) (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') :
    ∃ (n : ℕ) (t : Fin (n + 1) → G) (W : G → K), (∀ i, t i ∈ H) ∧ (∀ a ∈ H, ∀ b ∈ H, W (a * b) = W a + W b) ∧
      ∀ v ∈ V, W v = ∑ i, w ((t i)⁻¹ * v * t i) := by
  classical
  have : Fintype (H ⧸ V.subgroupOf H) := Fintype.ofFinite _
  obtain ⟨W, h1, h2⟩ := exists_transfer_of_normal (V.subgroupOf H) (fun a : H => w a) fun v hv v' hv' => hw v hv v' hv'
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (H ⧸ V.subgroupOf H) = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨n, fun i => ((e i).out : H), fun a => if h : a ∈ H then W ⟨a, h⟩ else 0, fun i => (e i).out.2,
    fun a ha b hb => ?_, fun v hv => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (H.mul_mem ha hb)]
    exact h1 ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos (hle hv)]
    rw [h2 ⟨v, hle hv⟩ hv, ← Equiv.sum_comp e]
    rfl

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
