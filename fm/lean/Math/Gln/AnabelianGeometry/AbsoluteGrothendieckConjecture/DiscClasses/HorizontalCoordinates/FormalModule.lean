import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.Orders

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n : ℕ}

structure isHorizontalCoordinates (L : LeafModule₂ p CC m h R f) (A : ℕ) (co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC))
    (u : Fin n → Fin R → LeafSeriesFractionField m CC) : Prop where
  d : co L.dK = 0
  e : ∀ k, co (u k) = Pi.single k 1
  w1 : ∀ k, u k ∈ L.W1
  th : ∀ k, L.LeafThetaConnection (u k) ∈ L.W0
  mn : ∀ k i j, memZPowMulSeries (mn L (u k) i j) (-A)
  rep : ∀ y ∈ L.W1, ∀ a, (∀ j, memZPowMulSeries (y j) a) → y - ∑ k, co y k • u k ∈ L.W0 ∧ ∀ k, memZPowMulSeries (co y k) (a - A)

variable {L : LeafModule₂ p CC m h R f}

theorem mn_smul_apply (c : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : mn L (c • ψ) i j = c * mn L ψ i j := by
  simp only [mn, Pi.smul_apply, smul_eq_mul]; ring

theorem In_mn_zero_of_mem_HH (ψ : Fin R → LeafSeriesFractionField m CC) (hψ : ψ ∈ L.KernelPreservingRows Set.univ) (i j : Fin R) : memZPowMulSeries (mn L ψ i j) 0 := by
  let z : Fin R → PS m CC := fun l => (if l = i then L.d j else 0) - (if l = j then L.d i else 0)
  have hz0 : ∑ l, z l * L.d l = 0 := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  obtain ⟨g, -, e⟩ := hψ.2 z (fun _ => trivial) hz0
  refine ⟨g, ?_⟩
  rw [zpow_zero, one_mul, ← e]
  simp only [z, map_sub, apply_ite (ik : PS m CC →+* LeafSeriesFractionField m CC), map_zero, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mn, LeafModule₂.dK]

theorem exists_isHorizontalCoordinates (hw : L.w 0 = 1) {wt : Fin n → ℤ} (hL : L.Loc wt) (A : ℕ) (hA : ∀ k, (wt k).natAbs ≤ A) :
    ∃ (co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC)) (u : Fin n → Fin R → LeafSeriesFractionField m CC), isHorizontalCoordinates L A co u := by
  obtain ⟨v, hv, hli, hH⟩ := hL
  have hs := sK_ne (m := m) (CC := CC)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination (LeafSeriesFractionField m CC) (Fin.cons L.dK v : Fin (n + 1) → Fin R → LeafSeriesFractionField m CC))
    (LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 hli c hc))
  have key : ∀ (c0 : LeafSeriesFractionField m CC) (c : Fin n → LeafSeriesFractionField m CC) (k : Fin n), g (c0 • L.dK + ∑ k, c k • v k) k.succ = c k :=
    fun c0 c k => by
      have := congrFun (LinearMap.congr_fun hg (Fin.cons c0 c : Fin (n + 1) → LeafSeriesFractionField m CC)) k.succ
      simpa [Fintype.linearCombination_apply, Fin.sum_univ_succ] using this
  let co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC) :=
    LinearMap.pi fun k => (sK m CC ^ wt k) • ((LinearMap.proj k.succ) ∘ₗ g)
  have hco : ∀ y k, co y k = sK m CC ^ wt k * g y k.succ := fun _ _ => rfl
  refine ⟨co, fun k => (sK m CC ^ (-wt k)) • v k, ?_, fun k => ?_, fun k => L.W1.smul_mem _ (hv k).1,
    fun k => ?_, fun k i j => ?_, fun y hy a ha => ?_⟩
  · funext k
    have := key 1 0 k
    simp only [one_smul, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at this
    rw [hco, this, mul_zero, Pi.zero_apply]
  · funext l
    have := key 0 (Pi.single k (sK m CC ^ (-wt k))) l
    rw [zero_smul, zero_add, Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same] at this
    rw [hco, this]
    by_cases hl : l = k
    · subst hl
      simp [zpow_ne_zero _ hs]
    · simp [Pi.single_eq_of_ne hl]
  · have := L.W0.smul_mem (sK m CC ^ (-wt k)) (hv k).2
    convert this using 1
    rw [rowTheta_smul, EK_sK_zpow _ hw, smul_sub, smul_smul, Int.cast_neg, neg_mul, neg_smul, mul_comm]
    abel
  · rw [mn_smul_apply]
    refine memZPowMulSeries_mul (In_zpow _) (In_mn_zero_of_mem_HH _ ((hH _).2 ⟨Pi.single k 1, ?_⟩) i j) (by have := hA k; omega)
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  · choose z hz using ha
    have h1 : (sK m CC ^ (-a)) • y ∈ L.KernelPreservingRows Set.univ := ⟨L.W1.smul_mem _ hy, fun x _ _ => ⟨∑ j, z j * x j, trivial, by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, hz j, smul_eq_mul, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hs), map_mul]⟩⟩
    obtain ⟨F, hF⟩ := (hH _).1 h1
    obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff L _).1 (L.W0.smul_mem (sK m CC ^ a) hF)
    rw [smul_sub, smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs), one_smul, Finset.smul_sum] at hc
    simp only [smul_smul] at hc
    have e : ∀ k, co y k = sK m CC ^ wt k * (sK m CC ^ a * ik (F k)) := fun k => by
      rw [hco, ← key c (fun k => sK m CC ^ a * ik (F k)) k, hc, sub_add_cancel]
    refine ⟨(mem_leafCoboundaries_iff L _).2 ⟨c, ?_⟩, fun k => ?_⟩
    · rw [hc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e, smul_smul, zpow_neg, mul_comm (sK m CC ^ wt k), mul_inv_cancel_right₀ (zpow_ne_zero _ hs)]
    · rw [e]
      exact memZPowMulSeries_mul (In_zpow _) ⟨_, rfl⟩ (by have := hA k; omega)

variable {A : ℕ} {co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC)} {u : Fin n → Fin R → LeafSeriesFractionField m CC}

theorem Co_W0 (hC : isHorizontalCoordinates L A co u) {y : Fin R → LeafSeriesFractionField m CC} (hy : y ∈ L.W0) : co y = 0 := by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L y).1 hy
  rw [map_smul, hC.d, smul_zero]

theorem co_na_eq_sK_inv_mul_EK (hC : isHorizontalCoordinates L A co u) (hL : leafCompatibility L) {y : Fin R → LeafSeriesFractionField m CC} (hy : y ∈ L.W1) {a : ℤ}
    (ha : ∀ j, memZPowMulSeries (y j) a) (k : Fin n) : co (L.na y) k = (sK m CC)⁻¹ * EulerDerivationFractionField L.w (co y k) := by
  have h1 := Co_W0 hC (Th_W0 hL _ (hC.rep y hy a ha).1)
  rw [rowTheta_sub, rowTheta_sum, map_sub, map_sum, sub_eq_zero] at h1
  rw [LeafModule₂.na, map_smul, h1]
  simp only [rowTheta_smul, map_add, map_smul, hC.e, Co_W0 hC (hC.th _), smul_zero, add_zero]
  simp [Pi.single_apply]

theorem mn_eq_sum_co_mul_mn (hC : isHorizontalCoordinates L A co u) {y : Fin R → LeafSeriesFractionField m CC} (hy : y ∈ L.W1) {a : ℤ}
    (ha : ∀ j, memZPowMulSeries (y j) a) (i j : Fin R) : mn L y i j = ∑ k, co y k * mn L (u k) i j := by
  obtain ⟨c, hc⟩ := (mem_leafCoboundaries_iff L _).1 (hC.rep y hy a ha).1
  have h1 := congrFun hc i
  have h2 := congrFun hc j
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at h1 h2
  simp only [mn, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination L.dK i * h2 - L.dK j * h1

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
