import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.PoleExpansion

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ}

def MemFormalLattice (L : LeafModule₂ p CC 0 h R f) (wt : Fin n → ℤ) (v : Fin n → Fin R → LeafSeriesFractionField 0 CC) (η : Fin R → LeafSeriesFractionField 0 CC) : Prop :=
  ∃ g : Fin n → PS 0 CC, η - ∑ k, ((ik (g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • v k ∈ L.W0

theorem euler_sK_zpow (w : Fin 1 → ℤ) (hw : w 0 = 1) (z : ℤ) :
    EulerDerivationFractionField w (sK 0 CC ^ z) = (z : LeafSeriesFractionField 0 CC) * sK 0 CC ^ z := by
  obtain ⟨b, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast, fractionEuler_sK_pow w hw, Int.cast_natCast]
  · have := pow_ne_zero b (fractionCoord_ne_zero (m := 0) (CC := CC))
    rw [zpow_neg, zpow_natCast, fractionEuler_inv, fractionEuler_sK_pow w hw, Int.cast_neg, Int.cast_natCast]
    field_simp

theorem X_zero_dvd_euler (w : Fin 1 → ℤ) (g : PS 0 CC) : ∃ g', WeightedEulerOperator w g = X 0 * g' := by
  refine (X_dvd_iff.2 fun I hI => ?_ : (X 0 : PS 0 CC) ∣ WeightedEulerOperator w g)
  change ((∑ i, w i * (I i : ℤ) : ℤ) : CC) * coeff I g = 0
  simp [hI]

theorem nn_pow_zpow {c : ℕ} {z : ℤ} (hz : 0 ≤ c + z) :
    (ik (X 0 ^ (c + z).toNat : PS 0 CC) : LeafSeriesFractionField 0 CC) = sK 0 CC ^ c * sK 0 CC ^ z := by
  rw [ik_X_zero_pow₂, ← zpow_natCast, Int.toNat_of_nonneg hz, zpow_add₀ fractionCoord_ne_zero, zpow_natCast]

variable {L : LeafModule₂ p CC 0 h R f} {wt : Fin n → ℤ} {v : Fin n → Fin R → LeafSeriesFractionField 0 CC}

theorem memFormalLattice_add {η η' : Fin R → LeafSeriesFractionField 0 CC} (h1 : MemFormalLattice L wt v η) (h2 : MemFormalLattice L wt v η') : MemFormalLattice L wt v (η + η') := by
  obtain ⟨g, hg⟩ := h1
  obtain ⟨g', hg'⟩ := h2
  refine ⟨fun k => g k + g' k, ?_⟩
  simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib]
  rw [← sub_add_sub_comm]
  exact L.W0.add_mem hg hg'

theorem memFormalLattice_smul (u : PS 0 CC) {η : Fin R → LeafSeriesFractionField 0 CC} (h1 : MemFormalLattice L wt v η) :
    MemFormalLattice L wt v ((ik u : LeafSeriesFractionField 0 CC) • η) := by
  obtain ⟨g, hg⟩ := h1
  refine ⟨fun k => u * g k, ?_⟩
  have := L.W0.smul_mem (ik u : LeafSeriesFractionField 0 CC) hg
  rw [smul_sub, Finset.smul_sum] at this
  simpa only [map_mul, smul_smul, mul_assoc] using this

theorem memFormalLattice_sub_smul {η : Fin R → LeafSeriesFractionField 0 CC} (h1 : MemFormalLattice L wt v η) (c : LeafSeriesFractionField 0 CC) : MemFormalLattice L wt v (η - c • L.dK) := by
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, by rw [sub_right_comm]; exact L.W0.sub_mem hg (L.W0.smul_mem _ (dK_mem_W0 L))⟩

theorem memFormalLattice_nabla (hL : leafCompatibility L) (hv : ∀ k, L.LeafThetaConnection (v k) - (wt k : LeafSeriesFractionField 0 CC) • v k ∈ L.W0) {η : Fin R → LeafSeriesFractionField 0 CC}
    (h1 : MemFormalLattice L wt v η) : MemFormalLattice L wt v (L.na η) := by
  obtain ⟨g, hg⟩ := h1
  choose g' hg' using fun k => X_zero_dvd_euler L.w (g k)
  refine ⟨g', ?_⟩
  have hs := fractionCoord_ne_zero (m := 0) (CC := CC)
  rw [← L.W0.smul_mem_iff hs, smul_sub, sK_smul_nabla_eq_theta, Finset.smul_sum]
  have h2 := Th_W0 hL _ hg
  rw [rowTheta_sub, rowTheta_sum] at h2
  have h3 := L.W0.sum_mem (t := Finset.univ) fun k _ =>
    L.W0.smul_mem ((ik (g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) (hv k)
  have h4 := L.W0.add_mem h2 h3
  rw [sub_add, ← Finset.sum_sub_distrib] at h4
  have e : ∀ k, L.LeafThetaConnection (((ik (g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • v k) -
      ((ik (g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • (L.LeafThetaConnection (v k) - (wt k : LeafSeriesFractionField 0 CC) • v k) =
      sK 0 CC • ((ik (g' k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • v k := fun k => by
    rw [rowTheta_smul, fractionEuler_mul, fractionEuler_toFraction, euler_sK_zpow _ hL.w0, hg', map_mul, ← fractionCoord_eq_algebraMap_X, Int.cast_neg]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [e] using h4

theorem memFormalLattice_pow_smul_of_integral
    (hv : ∀ ψ, ψ ∈ L.KernelPreservingRows Set.univ ↔ ∃ g : Fin n → PS 0 CC, ψ - ∑ k, (ik (g k) : LeafSeriesFractionField 0 CC) • v k ∈ L.W0)
    {c : ℕ} (hc : ∀ k, 0 ≤ c + wt k) (u : Fin R → PS 0 CC) (hu : (fun i => (ik (u i) : LeafSeriesFractionField 0 CC)) ∈ L.W1) :
    MemFormalLattice L wt v (sK 0 CC ^ c • fun i => (ik (u i) : LeafSeriesFractionField 0 CC)) := by
  obtain ⟨g, hg⟩ := (hv _).1 ⟨hu, fun z _ _ => ⟨∑ r, u r * z r, trivial, by simp only [map_sum, map_mul]⟩⟩
  refine ⟨fun k => X 0 ^ (c + wt k).toNat * g k, ?_⟩
  have := L.W0.smul_mem (sK 0 CC ^ c) hg
  rw [smul_sub, Finset.smul_sum] at this
  have e : ∀ k, ((ik (X 0 ^ (c + wt k).toNat * g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • v k =
      sK 0 CC ^ c • (ik (g k) : LeafSeriesFractionField 0 CC) • v k := fun k => by
    have := zpow_ne_zero (wt k) (fractionCoord_ne_zero (m := 0) (CC := CC))
    rw [map_mul, nn_pow_zpow (hc k), smul_smul, zpow_neg]
    congr 1
    field_simp
  simpa only [e] using this

theorem exists_wedge_eq_ik_of_mem_HH {ψ : Fin R → LeafSeriesFractionField 0 CC} (hψ : ψ ∈ L.KernelPreservingRows Set.univ) (i j : Fin R) :
    ∃ u, ψ i * L.dK j - ψ j * L.dK i = ik u := by
  classical
  obtain ⟨u, -, hu⟩ := hψ.2 (fun r => (if r = i then L.d j else 0) - if r = j then L.d i else 0)
    (fun _ => trivial) (by simp [sub_mul, mul_comm])
  refine ⟨u, ?_⟩
  rw [← hu]
  simp [mul_sub, apply_ite (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC), LeafModule₂.dK]

theorem exists_pow_mul_wedge_eq_ik_of_memFormalLattice
    (hv : ∀ ψ, ψ ∈ L.KernelPreservingRows Set.univ ↔ ∃ g : Fin n → PS 0 CC, ψ - ∑ k, (ik (g k) : LeafSeriesFractionField 0 CC) • v k ∈ L.W0)
    {c : ℕ} (hc : ∀ k, 0 ≤ c + -wt k) {η : Fin R → LeafSeriesFractionField 0 CC} (h1 : MemFormalLattice L wt v η) (i j : Fin R) :
    ∃ u, sK 0 CC ^ c * (η i * L.dK j - η j * L.dK i) = ik u := by
  obtain ⟨g, hg⟩ := h1
  have := L.W0.smul_mem (sK 0 CC ^ c) hg
  rw [smul_sub, Finset.smul_sum] at this
  have h2 : sK 0 CC ^ c • η ∈ L.KernelPreservingRows Set.univ := (hv _).2 ⟨fun k => X 0 ^ (c + -wt k).toNat * g k, by
    have e : ∀ k, (ik (X 0 ^ (c + -wt k).toNat * g k) : LeafSeriesFractionField 0 CC) • v k =
        sK 0 CC ^ c • ((ik (g k) : LeafSeriesFractionField 0 CC) * sK 0 CC ^ (-wt k)) • v k := fun k => by
      rw [map_mul, nn_pow_zpow (hc k), smul_smul]
      congr 1
      ring
    simpa only [e] using this⟩
  obtain ⟨u, hu⟩ := exists_wedge_eq_ik_of_mem_HH h2 i j
  refine ⟨u, ?_⟩
  rw [← hu]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
