import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.UnimodularPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.HomogeneousGenerator

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} {L : LeafModule₂ p CC m h R f}

theorem k2_cov_one [CharZero CC] (H : torsionPointLeafProperties L) {ι : Type} [Fintype ι] [DecidableEq ι] (wa : ι → ℤ)
    (x : ι → Fin R → CC) (k0 : Fin f) (hc : Fintype.card ι + f = R + 1)
    (hx : ∀ a, ∃ q : Fin f → CC, ∀ r, ∑ l, constantCoeff (L.T r l) * x a l - (wa a : CC) * x a r =
      ∑ j, q j * constantCoeff (L.ρ j r))
    (hs : ∀ s, ∃ (t : ι → CC) (u : {k // k ≠ k0} → CC), ∀ r,
      ∑ a, t a * x a r + ∑ k, u k * constantCoeff (L.ρ k r) = if r = s then 1 else 0)
    (hk : ∃ u : {k // k ≠ k0} → CC, ∀ r, constantCoeff (L.ρ k0 r) = ∑ k, u k * constantCoeff (L.ρ k r)) :
    ∃ (v ε : ι → Fin R → PS m CC) (c : ι → PS m CC), k2_Cov L v wa ε c ∧ (∀ a, constantCoeff (c a) = 0) ∧
      (∀ a, isWeightHomogeneous L.w (c a) (1 - wa a)) ∧ ∀ r, ∃ u : ι → PS m CC, L.d r = ∑ a, u a * c a := by
  have hv : ∀ a, ∃ v : Fin R → PS m CC, (∀ r, constantCoeff (v r) = x a r) ∧
      k2_Th L v - (wa a : PS m CC) • v ∈ k2_N L := fun a => by
    obtain ⟨q, hq⟩ := hx a
    exact k2_lift H (x a) (wa a) q hq
  choose v hv0 hv using hv
  have hf : 0 < f := k0.pos
  obtain ⟨ε, hε1, hε2⟩ := k2_inv (Sum.elim v fun k : {k // k ≠ k0} => L.ρ k) (by simp; omega) fun s => by
    obtain ⟨t, u, ht⟩ := hs s
    refine ⟨Sum.elim t u, fun r => ?_⟩
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hv0] using ht r
  have e1 : ∀ a b, integralRowFunctional (ε (Sum.inl a)) (v b) = if a = b then 1 else 0 := fun a b => by
    simpa using hε1 (Sum.inl a) (Sum.inl b)
  have e2 : ∀ a k, k ≠ k0 → integralRowFunctional (ε (Sum.inl a)) (L.ρ k) = 0 := fun a k hk => by
    simpa using hε1 (Sum.inl a) (Sum.inr ⟨k, hk⟩)
  have e3 : ∀ y, y = ∑ a, integralRowFunctional (ε (Sum.inl a)) y • v a + ∑ k : {k // k ≠ k0}, integralRowFunctional (ε (Sum.inr k)) y • L.ρ k :=
    fun y => by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hε2 y
  obtain ⟨c, hcd⟩ : ∃ c : ι → PS m CC, ∀ a, integralRowFunctional (ε (Sum.inl a)) (L.ρ k0) = c a := ⟨_, fun _ => rfl⟩
  have c0 : ∀ a, constantCoeff (c a) = 0 := fun a => by
    obtain ⟨u, hu⟩ := hk
    have h1 : ∀ k : {k // k ≠ k0}, ∑ r, constantCoeff (ε (Sum.inl a) r) * constantCoeff (L.ρ k r) = 0 := fun k => by
      simpa [integralRowFunctional_apply] using congrArg constantCoeff (e2 a k k.2)
    simp only [← hcd, integralRowFunctional_apply, map_sum, map_mul, hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [mul_left_comm _ (u k), ← Finset.mul_sum, h1, mul_zero]
  have hN : ∀ y ∈ k2_N L, ∃ e, ∀ a, integralRowFunctional (ε (Sum.inl a)) y = e * c a := fun y hy => by
    obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
    refine ⟨q k0, fun a => ?_⟩
    rw [map_sum, Finset.sum_eq_single k0 (fun k _ hk => by rw [map_smul, e2 a k hk, smul_zero]) (by simp),
      map_smul, hcd, smul_eq_mul]
  choose q hq using fun a => hN _ (hv a)
  choose μ hμ0 hμ using H.ρth
  have hμ2 : ∀ k, k2_Th L (L.ρ k) = μ k • L.ρ k := fun k => funext (hμ k)
  obtain ⟨g, hg0, hg⟩ := k2_homog (w := L.w) c wa (μ k0 - ∑ a, c a * q a) (by simp [hμ0, c0]) fun b => by
    have h1 := congrArg (fun y => integralRowFunctional (ε (Sum.inl b)) (k2_Th L y)) (e3 (L.ρ k0))
    have h2 : ∀ a, integralRowFunctional (ε (Sum.inl b)) (k2_Th L (v a)) = q a * c b + if b = a then (wa a : PS m CC) else 0 :=
      fun a => by
        have := hq a b
        rw [map_sub, map_smul, e1] at this
        rw [← this]
        simp
    have h3 : ∀ k : {k // k ≠ k0}, integralRowFunctional (ε (Sum.inl b)) (L.ρ k) = 0 := fun k => e2 b k k.2
    simp only [hμ2, map_add, map_sum, k2_Th_smul, map_smul, hcd, h2, h3, e1, smul_eq_mul, mul_zero, add_zero,
      Finset.sum_const_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, ← mul_assoc, ← Finset.sum_mul] at h1
    linear_combination -h1
  obtain ⟨gi, hgi⟩ := (isUnit_iff_constantCoeff.mpr (hg0 ▸ isUnit_one : IsUnit (constantCoeff g))).exists_left_inv
  have e4 : ∀ y, y - ∑ a, integralRowFunctional (ε (Sum.inl a)) y • v a ∈ k2_N L := fun y => by
    rw [sub_eq_of_eq_add' (e3 y)]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (k2_rho_mem L k)
  refine ⟨v, fun a => ε (Sum.inl a), fun a => g * c a, ⟨hv, e1, fun k => ?_, e4, ?_⟩, fun a => by simp [c0], hg,
    fun r => ?_⟩
  · obtain ⟨e, he⟩ := hN _ (k2_rho_mem L k)
    exact ⟨e * gi, fun a => by rw [he]; linear_combination (-(e * c a)) * hgi⟩
  · have := Submodule.smul_mem _ g (Submodule.sub_mem _ (k2_rho_mem L k0) (e4 (L.ρ k0)))
    simpa only [sub_sub_cancel, hcd, Finset.smul_sum, smul_smul] using this
  · obtain ⟨u, hu⟩ := H.uni r k0
    have h1 := congrArg (integralRowFunctional u) (e3 (L.ρ k0))
    have h3 : ∀ k : {k // k ≠ k0}, integralRowFunctional u (L.ρ k) = 0 := fun k => by rw [integralRowFunctional_apply, hu, if_neg k.2]
    rw [integralRowFunctional_apply u (L.ρ k0), hu, if_pos rfl] at h1
    simp only [map_add, map_sum, map_smul, hcd, h3, smul_eq_mul, mul_zero, add_zero, Finset.sum_const_zero] at h1
    refine ⟨fun a => integralRowFunctional u (v a) * gi, h1.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
    linear_combination (-(c a * integralRowFunctional u (v a))) * hgi

theorem k2_coeff_lin (a x : PS m CC) (hx : constantCoeff x = 0) (i : Fin (m + 1)) :
    coeff (Finsupp.single i 1) (a * x) = constantCoeff a * coeff (Finsupp.single i 1) x := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp [hx]

theorem k2_lin_ex {ι : Type} [Fintype ι] {y : PS m CC} {u x : ι → PS m CC} (hx : ∀ a, constantCoeff (x a) = 0)
    (hy : y = ∑ a, u a * x a) {i : Fin (m + 1)} (h0 : coeff (Finsupp.single i 1) y ≠ 0) :
    ∃ a, coeff (Finsupp.single i 1) (x a) ≠ 0 := by
  by_contra hc
  rw [not_exists] at hc
  exact h0 (by
    rw [hy, map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [k2_coeff_lin _ _ (hx a), not_not.mp (hc a), mul_zero])

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
