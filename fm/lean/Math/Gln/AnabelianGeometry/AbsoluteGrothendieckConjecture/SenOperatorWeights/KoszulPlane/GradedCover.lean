import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.RowsAndColumns

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}

structure k2_Cov (L : LeafModule₂ p CC m h R f) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Fin R → PS m CC)
    (wa : ι → ℤ) (ε : ι → Fin R → PS m CC) (c : ι → PS m CC) : Prop where
  eig : ∀ a, k2_Th L (v a) - (wa a : PS m CC) • v a ∈ k2_N L
  dual : ∀ a b, integralRowFunctional (ε a) (v b) = if a = b then 1 else 0
  line : ∀ k, ∃ e, ∀ a, integralRowFunctional (ε a) (L.ρ k) = e * c a
  span : ∀ x, x - ∑ a, integralRowFunctional (ε a) x • v a ∈ k2_N L
  rel : ∑ a, c a • v a ∈ k2_N L

theorem linearIndependent_fractionField_of_series {ι J : Type} [Fintype J] {B : J → ι → PS m CC}
    (hB : ∀ t : J → PS m CC, (∀ a, ∑ j, t j * B j a = 0) → ∀ j, t j = 0) :
    LinearIndependent (LeafSeriesFractionField m CC) (fun j a => (ik (B j a) : LeafSeriesFractionField m CC)) := by
  rw [← LinearIndependent.iff_fractionRing (PS m CC) (LeafSeriesFractionField m CC), Fintype.linearIndependent_iff]
  intro t ht
  refine hB t fun a => toFraction_injective₂ ?_
  have := congrFun ht a
  simpa [Algebra.smul_def] using this

theorem k2_ext {K ι J : Type} [Field K] [Fintype ι] [Fintype J] {B : J → ι → K} (hB : LinearIndependent K B)
    (y : J → K) : ∃ φ : ι → K, ∀ j, ∑ a, B j a * φ a = y j := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨fun a => ∑ i, y i * g (fun b => if a = b then 1 else 0) i, fun j => ?_⟩
  have h1 : g (B j) = Pi.single j 1 := by
    have := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [Fintype.linearCombination_apply_single] using this
  have h2 : ∀ i, ∑ a, B j a * g (fun b => if a = b then 1 else 0) i = (Pi.single j (1 : K) : J → K) i := fun i => by
    rw [← h1, LinearMap.pi_apply_eq_sum_univ g (B j)]; simp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (y _), ← Finset.mul_sum, h2]
  simp [Pi.single_apply]

theorem k2_bridge {L : LeafModule₂ p CC m h R f} (H : torsionPointLeafProperties L) (hd : ∃ r, L.d r ≠ 0) {ι J I : Type} [Fintype ι]
    [DecidableEq ι] [Fintype J] [Fintype I] {v ε : ι → Fin R → PS m CC} {wa : ι → ℤ} {c : ι → PS m CC}
    (Cv : k2_Cov L v wa ε c) {wj : J → ℤ} {B : J → ι → PS m CC}
    (K1 : isGradedKernelBasis L.w wa (fun a => integralRowFunctional L.d (v a)) wj B) {σ : J → PS m CC} (hσ : ∀ a, c a = ∑ j, σ j * B j a)
    {wi : I → ℤ} {B2 : I → J → PS m CC} (K2 : isGradedKernelBasis L.w (fun j => -wj j) σ wi B2) {n : ℕ} (e : Fin n ≃ I) :
    L.Loc (fun k => wi (e k)) := by
  let z : J → Fin R → PS m CC := fun j => ∑ a, B j a • v a
  have hzz : ∀ t : J → PS m CC, ∑ j, t j • z j = ∑ a, (∑ j, t j * B j a) • v a := fun t => by
    simp only [z, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  have zd : ∀ j, integralRowFunctional L.d (z j) = 0 := fun j => by
    rw [← K1.ker j]; simp [z]
  have zε : ∀ j a, integralRowFunctional (ε a) (z j) = B j a := fun j a => by simp [z, Cv.dual]
  have zeig : ∀ j, k2_Th L (z j) - (wj j : PS m CC) • z j ∈ k2_N L := fun j => by
    have : k2_Th L (z j) - (wj j : PS m CC) • z j = ∑ a, B j a • (k2_Th L (v a) - (wa a : PS m CC) • v a) := by
      simp only [z, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [k2_Th_smul, K1.hm j a]
      ext1 r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Cv.eig a)
  have zgen : ∀ x, integralRowFunctional L.d x = 0 → ∃ t : J → PS m CC, x - ∑ j, t j • z j ∈ k2_N L := fun x hx => by
    have h1 := k2_d_N H (Cv.span x)
    rw [map_sub, hx, zero_sub, neg_eq_zero, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    obtain ⟨t, ht⟩ := K1.gen _ h1
    exact ⟨t, by rw [hzz]; simpa only [← ht] using Cv.span x⟩
  have val : ∀ ψ ∈ L.W1, ∀ (x) (t : J → PS m CC), x - ∑ j, t j • z j ∈ k2_N L →
      rowFunctional ψ x = ∑ j, ik (t j) * rowFunctional ψ (z j) := fun ψ hψ x t ht => by
    have := k2_N_ker L (rowFunctional ψ) ((k2_W1_iff L ψ).mp hψ) ht
    rw [map_sub, sub_eq_zero, map_sum] at this
    simp only [map_smul] at this
    simpa only [Algebra.smul_def] using this
  have w0 : ∀ ψ ∈ L.W1, (∀ j, rowFunctional ψ (z j) = 0) → ψ ∈ L.W0 := fun ψ hψ h0 => mem_span_d_of_rowFunctional_eq_zero hd ψ fun x hx => by
    obtain ⟨t, ht⟩ := zgen x hx
    simp [val ψ hψ x t ht, h0]
  have ex : ∀ i, ∃ ψ ∈ L.W1, ∀ j, rowFunctional ψ (z j) = ik (B2 i j) := fun i => by
    obtain ⟨φ, hφ⟩ := k2_ext (linearIndependent_fractionField_of_series K1.ind) fun j => (ik (B2 i j) : LeafSeriesFractionField m CC)
    refine ⟨∑ a, φ a • fun r => ik (ε a r), (k2_W1_iff L _).mpr fun k => ?_, fun j => ?_⟩
    · obtain ⟨u, hu⟩ := Cv.line k
      have h2 := congrArg (fun x => (ik u : LeafSeriesFractionField m CC) * ik x) (K2.ker i)
      simp only [map_sum, map_mul, map_zero, mul_zero, ← hφ, Finset.sum_mul, Finset.mul_sum] at h2
      simp only [rowFunctional_sum, rowFunctional_integral, hu, hσ, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← h2]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [rowFunctional_sum, rowFunctional_integral, zε, ← hφ, mul_comm]
  choose ψ hψ1 hψ using ex
  have dz : ∀ x, integralRowFunctional L.d x = 0 → rowFunctional L.dK x = 0 := fun x hx => by
    rw [show L.dK = fun r => ik (L.d r) from rfl, rowFunctional_integral, hx, map_zero]
  have d1 : L.dK ∈ L.W1 := (k2_W1_iff L _).mpr fun k => dz _ (k2_d_N H (k2_rho_mem L k))
  refine ⟨fun k => ψ (e k), fun k => ⟨hψ1 _, w0 _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (hψ1 _)))
    fun j => ?_⟩, ?_, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · refine (k2_W1_iff L _).mpr fun l => ?_
    rw [rowFunctional_sen, (k2_W1_iff L _).mp (hψ1 _), fractionEuler_zero,
      k2_N_ker L _ ((k2_W1_iff L _).mp (hψ1 _)) (k2_Th_N H (k2_rho_mem L l)), sub_zero]
  · have h1 := k2_N_ker L _ ((k2_W1_iff L _).mp (hψ1 (e k))) (zeig j)
    rw [map_sub, map_smul, sub_eq_zero] at h1
    rw [rowFunctional_sub, rowFunctional_smul, rowFunctional_sen, h1, hψ, fractionEuler_toFraction, K2.hm, Algebra.smul_def]
    simp only [map_mul, map_intCast]
    push_cast
    ring
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ] at hg
    have h1 : ∀ k : Fin n, g k.succ = 0 := fun k => by
      have := Fintype.linearIndependent_iff.mp (linearIndependent_fractionField_of_series K2.ind) (fun i => g (e.symm i).succ) (funext fun j => by
        have h2 := congrArg (fun x => rowFunctional x (z j)) hg
        simp only [rowFunctional_add, rowFunctional_smul, rowFunctional_sum, dz _ (zd j), hψ] at h2
        rw [Finset.sum_apply, ← e.sum_comp]
        simpa [rowFunctional_apply] using h2) (e k)
      simpa using this
    obtain ⟨r, hr⟩ := hd
    have h2 := congrFun hg r
    simp [h1, LeafModule₂.dK, toFraction_ne_zero hr] at h2
    exact Fin.cases h2 h1
  · have h1 : ∀ j, ∃ g, rowFunctional φ (z j) = ik g := fun j => by
      obtain ⟨g, -, hg⟩ := hφ.2 (z j) (fun _ => trivial) (by rw [← zd j, integralRowFunctional_apply]; simp only [mul_comm])
      exact ⟨g, hg⟩
    choose g hg using h1
    have h2 := k2_N_ker L _ ((k2_W1_iff L _).mp hφ.1) Cv.rel
    simp only [hσ, ← hzz, map_sum, map_smul, hg] at h2
    simp only [Algebra.smul_def] at h2
    obtain ⟨t, ht⟩ := K2.gen g (toFraction_injective₂ (by rw [map_zero, ← h2]; simp [mul_comm]))
    refine ⟨fun k => t (e k), w0 _ (Submodule.sub_mem _ hφ.1
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hψ1 _))) fun j => ?_⟩
    rw [rowFunctional_sub, rowFunctional_sum, hg, ht, ← e.sum_comp]
    simp [hψ]
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hg
    have h1 : φ = a • L.dK + ∑ k, (ik (g k) : LeafSeriesFractionField m CC) • ψ (e k) := by rw [ha, sub_add_cancel]
    have h2 : φ ∈ L.W1 := h1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ d1)
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hψ1 _))
    refine ⟨h2, fun x _ hx => ?_⟩
    obtain ⟨t, ht⟩ := zgen x (by rw [← hx, integralRowFunctional_apply]; simp only [mul_comm])
    refine ⟨∑ j, t j * ∑ k, g k * B2 (e k) j, trivial, ?_⟩
    rw [← rowFunctional_apply, val φ h2 x t ht, h1]
    simp only [rowFunctional_add, rowFunctional_smul, rowFunctional_sum, dz _ (zd _), hψ, map_sum, map_mul, mul_zero, zero_add]

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
