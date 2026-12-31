import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.T0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ}
  {L : LeafModule₂ p CC 1 h R f}

theorem W1_kill {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.W1) :
    ∀ k, ∑ r, ψ r * ik (L.ρ k r) = 0 := by
  unfold LeafModule₂.W1 at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro k; simp
  | add x y _ _ hx hy =>
    intro k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx k, hy k, add_zero]
  | smul a x _ hx =>
    intro k; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx k, mul_zero]

theorem mem_HH_of_entries_mem {H' : Subring (PS 1 CC)} {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.W1)
    (he : ∀ i, ∃ a ∈ H', ψ i = ik a) : ψ ∈ L.KernelPreservingRows (H' : Set (PS 1 CC)) := by
  refine ⟨hψ, fun z hz _ => ?_⟩
  choose a ha hae using he
  refine ⟨∑ r, a r * z r, H'.sum_mem fun r _ => H'.mul_mem (ha r) (hz r), ?_⟩
  simp only [hae, map_sum, map_mul]

theorem exists_ik_eq_sub_smul_dK_mul {H' : Subring (PS 1 CC)} (hd : ∀ i, L.d i ∈ H') {ψ : Fin R → LeafSeriesFractionField 1 CC}
    (hψ : ψ ∈ L.KernelPreservingRows (H' : Set (PS 1 CC))) (j0 i : Fin R) (h0 : L.dK j0 ≠ 0) :
    ∃ a ∈ H', (ψ - (ψ j0 / L.dK j0) • L.dK) i * L.dK j0 = ik a := by
  obtain ⟨a, ha, he⟩ := hψ.2 (fun r => (if r = i then L.d j0 else 0) - (if r = j0 then L.d i else 0))
    (fun r => H'.sub_mem (by split_ifs; exacts [hd _, H'.zero_mem])
      (by split_ifs; exacts [hd _, H'.zero_mem]))
    (by simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]; ring)
  refine ⟨a, ha, ?_⟩
  rw [← he]
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, apply_ite ik, map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold LeafModule₂.dK at h0 ⊢
  field_simp

theorem exists_s_smul_sub_smul_dK_eq_ik {H' : Subring (PS 1 CC)} (hd : ∀ i, L.d i ∈ H') {z0 : Fin R → PS 1 CC}
    (hz : ∀ r, z0 r ∈ H') (hX : MvPowerSeries.X 0 ∈ H')
    (hs : ∑ i, z0 i * L.d i = MvPowerSeries.X 0) {ψ : Fin R → LeafSeriesFractionField 1 CC}
    (hψ : ψ ∈ L.KernelPreservingRows (H' : Set (PS 1 CC))) (i : Fin R) :
    ∃ a ∈ H', (sK 1 CC • ψ - (∑ r, ψ r * ik (z0 r)) • L.dK) i = ik a := by
  obtain ⟨a, ha, he⟩ := hψ.2 (fun r => (if r = i then MvPowerSeries.X 0 else 0) - L.d i * z0 r)
    (fun r => H'.sub_mem (by split_ifs; exacts [hX, H'.zero_mem]) (H'.mul_mem (hd _) (hz _)))
    (by simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum, hs]; ring)
  refine ⟨a, ha, ?_⟩
  rw [← he]
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, apply_ite ik, map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  unfold LeafModule₂.dK sK
  have e : ∀ x, ψ x * ik (z0 x) * ik (L.d i) = ψ x * (ik (L.d i) * ik (z0 x)) := fun x => by ring
  rw [Finset.sum_mul]
  simp only [e]
  ring

def relationAnnihilatorRow (L : LeafModule₂ p CC 1 h R f) (t : PS 1 CC) (u : Fin f → Fin R → PS 1 CC) (j : Fin R) :
    Fin R → PS 1 CC :=
  fun i => (if i = j then t else 0) - ∑ k, L.ρ k j * u k i

theorem relationAnnihilatorRow_mul_relation_eq_zero {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC}
    (hu : ∀ k l, ∑ i, u k i * L.ρ l i = if l = k then t else 0) (j : Fin R) (l : Fin f) :
    ∑ i, relationAnnihilatorRow L t u j i * L.ρ l i = 0 := by
  simp only [relationAnnihilatorRow, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hu, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

theorem ik_relationAnnihilatorRow_mem_W1 {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC}
    (hu : ∀ k l, ∑ i, u k i * L.ρ l i = if l = k then t else 0) (j : Fin R) :
    (fun i => (ik (relationAnnihilatorRow L t u j i) : LeafSeriesFractionField 1 CC)) ∈ L.W1 := by
  apply Submodule.subset_span
  intro l
  simp only [← map_mul, ← map_sum, relationAnnihilatorRow_mul_relation_eq_zero hu, map_zero]

theorem sum_smul_relationAnnihilatorRow {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} {ψ : Fin R → LeafSeriesFractionField 1 CC}
    (hψ : ψ ∈ L.W1) :
    ∑ j, ψ j • (fun i => (ik (relationAnnihilatorRow L t u j i) : LeafSeriesFractionField 1 CC)) = (ik t : LeafSeriesFractionField 1 CC) • ψ := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, relationAnnihilatorRow, map_sub, map_sum, map_mul,
    apply_ite ik, map_zero, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  have hk := W1_kill hψ
  have : ∑ j, ∑ k, ψ j * (ik (L.ρ k j) * ik (u k i)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, hk k, zero_mul]
  rw [this, sub_zero, mul_comm]

end
end AbsoluteGrothendieck.HolonomyTower.Int
