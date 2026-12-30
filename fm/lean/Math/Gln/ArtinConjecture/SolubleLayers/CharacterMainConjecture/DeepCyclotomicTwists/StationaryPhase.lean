import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
namespace ArtinSoluble.C.Deep.GaussIntegralPhase₂
open Rec Filter Topology Metric IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]
  {z : P.Roots p} {F : K → ℂ_[p]} {r ε : ℝ} {κ y : K} {η θ : K →*₀ ℂ_[p]}

theorem lc_psi (y : K) : IsLocallyConstant fun x => psi z (-(x * y)) :=
  IsLocallyConstant.comp_continuous (g := psi z) ((IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_norm_sub_lt x one_pos).mono
    fun a h => by rw [← sub_add_cancel a x, psi_add, psi_eq_one h.le, one_mul]) (by fun_prop)

theorem haar_zero (h : IsSchwartz F) (r0 : 0 < r)
    (H : ∀ u, F u ≠ 0 → ∃ w x : K, ‖x‖ ≤ r ∧ psi z (w * x) ≠ 1 ∧ ∀ t, ‖t‖ ≤ r → F (u + t) = F u * psi z (w * t)) : haar p K F = 0 := by
  classical
  have (s : Finset K) : ∀ G : K → ℂ_[p], (∀ u, G u ≠ 0 → (∃ b ∈ s, u ∈ closedBall b r) ∧ Set.EqOn G F (closedBall u r)) → haar p K G = 0 := by
    induction s using Finset.eraseInduction with | H s ih =>
    intro G k
    obtain rfl | ne := eq_or_ne G 0
    · exact map_zero _
    obtain ⟨u, ne⟩ := Function.ne_iff.1 ne
    obtain ⟨⟨b, m, ub⟩, eq⟩ := k u ne
    obtain ⟨w, x, xr, n1, e⟩ := H u (eq (mem_closedBall_self r0.le) ▸ ne)
    have := ih b m (G - (closedBall u r).indicator F) fun a n => by
      have out : a ∉ closedBall u r := fun m => n (sub_eq_zero.2 ((eq m).trans (Set.indicator_of_mem m _).symm))
      obtain ⟨⟨c, m, ac⟩, eq⟩ := k a (by simpa [Set.indicator_of_notMem out] using n)
      refine ⟨⟨c, Finset.mem_erase.2 ⟨fun e => out (closedBall_eq_of_mem ub ▸ e ▸ ac), m⟩, ac⟩, fun t m => ?_⟩
      rw [Pi.sub_apply, eq m, Set.indicator_of_notMem fun q : t ∈ closedBall u r => out (closedBall_eq_of_mem q ▸ mem_closedBall_comm.1 m), sub_zero]
    rw [map_sub, sub_eq_zero] at this
    have sw : IsSchwartz ((closedBall u r).indicator F) :=
      ⟨(LocallyConstant.indicator ⟨F, h.1⟩ (isClopen_closedBall u r0.ne')).2, h.2.mono (by simp)⟩
    have tr := sw.haar_affine (Classical.arbitrary _) (c := 1) (j := 0) (by simp) x
    rw [zpow_zero, one_mul] at tr
    refine this.trans (eq_zero_of_mul_eq_self_left n1 (((haar p K).map_smul _ _).symm.trans ((congrArg _ ?_).trans tr)))
    refine funext ((add_left_surjective u).forall.2 fun t => ?_)
    have : ‖t + x‖ ≤ r ↔ ‖t‖ ≤ r := ⟨fun l => by simpa using (norm_add_le_max (t + x) (-x)).trans (max_le l (by simpa)),
      fun l => (norm_add_le_max _ _).trans (max_le l xr)⟩
    by_cases l : ‖t‖ ≤ r <;> simp [add_assoc, this, l]
    rw [e _ l, e _ (this.2 l), mul_add, psi_add]; ring
  obtain ⟨s, -, c⟩ := h.2.elim_nhds_subcover (closedBall · r) fun x _ => closedBall_mem_nhds x r0
  exact this s F fun u n => ⟨by simpa only [Set.mem_iUnion, exists_prop] using c (subset_tsupport _ n), fun _ _ => rfl⟩

theorem norm_haar_inv (h : IsSchwartz F) {n : ℕ} (e : ∀ a, F a ≠ 0 → F a ^ p ^ n = 1) : ‖haar p K F⁻¹‖ = ‖haar p K F‖ := by
  classical
  have U : Unif p K := Classical.arbitrary _
  obtain ⟨j, s, sep, q⟩ := ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (norm_pos_iff.2 U.ne) U.lt).eventually h.exists_sum).exists
  rw [← zpow_natCast] at sep q
  have : F⁻¹ = ∑ b ∈ s, (F b)⁻¹ • Set.indicator {a | ‖a - b‖ ≤ ‖U.π‖ ^ (j : ℤ)} 1 := funext fun a => by
    rw [Pi.inv_apply, congrFun q a]
    simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, smul_eq_mul, mul_boole, ← Finset.sum_filter]
    obtain ⟨b, l⟩ := (Finset.card_le_one_iff_subset_singleton (s := s.filter (‖a - ·‖ ≤ ‖U.π‖ ^ (j : ℤ)))).1 <| Finset.card_le_one.2 fun b m c k => by
      rw [Finset.mem_filter] at m k
      exact sep.eq m.1 k.1 (sub_add_sub_cancel b a c ▸ (norm_add_le_max (b - a) (a - c)).trans (max_le (norm_sub_rev a b ▸ m.2) k.2)).not_gt
    obtain e | e := Finset.subset_singleton_iff.1 l <;> rw [e] <;> simp
  rw [this, congrArg (haar p K) q]
  simp only [map_sum, map_smul, haar_ball, ← Finset.sum_smul, norm_smul]
  have := GaussSum.norm_sum_inv (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
    (fun b : s.filter (F · ≠ 0) => F b) fun b => e _ (Finset.mem_filter.1 b.2).2
  rw [Finset.sum_coe_sort _ F, Finset.sum_coe_sort _ fun b => (F b)⁻¹, Finset.sum_filter_ne_zero, Finset.sum_filter_of_ne (by simp)] at this
  rw [this]

noncomputable def un (η : K →*₀ ℂ_[p]) (a : K) : ℂ_[p] := if ‖a‖ = 1 then η a else 0

variable (z r ε κ η) in
structure Has : Prop where
  pos : 0 < r
  lt : r < 1
  le : ε ≤ 1
  osc : ∀ w : K, ε * ‖κ‖ ≤ ‖w‖ → ∃ x, ‖x‖ ≤ r ∧ psi z (w * x) ≠ 1
  eq : ∀ x, ‖x‖ ≤ r → η (1 + x) = psi z (κ * x)

variable (h : Has z r ε κ η)
include h

theorem Has.add (u t) (l : ‖t‖ ≤ r) : un η (u + t) = un η u * psi z (κ / u * t) := by
  have a {u t : K} (l : ‖t‖ ≤ r) (e : ‖u‖ = 1) : ‖u + t‖ = 1 := by
    rw [norm_add_eq_max_of_norm_ne_norm (e.trans_ne (l.trans_lt h.lt).ne'), e, max_eq_left (l.trans h.lt.le)]
  by_cases e : ‖u‖ = 1
  · rw [un, un, if_pos e, if_pos (a l e), ← mul_div_right_comm, mul_div_assoc, ← h.eq _ (by simpa [e]), ← map_mul, mul_one_add,
      mul_div_cancel₀ _ (by rintro rfl; simp at e)]
  · rw [un, un, if_neg e, zero_mul, if_neg fun k => e (by simpa using a (t := -t) (by simpa) k)]

theorem Has.isSchwartz_characterFunction : IsSchwartz (un η) := by
  have := FiniteDimensional.proper ℚ_[p] K
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, .intro (isCompact_sphere 0 1) fun x n => if_neg (by simpa using n)⟩
  rw [← map_add_left_nhds_zero, eventually_map]
  filter_upwards [closedBall_mem_nhds 0 h.pos, (lc_psi (z := z) (-(κ / u))).eventually_eq 0] with t a b
  rw [h.add u t (by simpa using a), mul_comm _ t, show psi z (t * (κ / u)) = 1 by simpa [psi_eq_one] using b, mul_one]

theorem Has.vanish (sw : IsSchwartz F) (e : ∀ u t, ‖t‖ ≤ r → F (u + t) = F u * psi z (κ / u * t))
    (far : ∀ u, F u ≠ 0 → ε * ‖κ‖ ≤ ‖κ / u - y‖) : Rec.fourier z F y = 0 :=
  haar_zero ⟨sw.1.mul (lc_psi y), sw.2.mul_right⟩ h.pos fun u n => ⟨κ / u - y, (h.osc _ (far u (left_ne_zero_of_mul n))).imp fun x k =>
    ⟨k.1, k.2, fun t l => by simp only [e u t l, mul_assoc, ← psi_add]; congr 2; ring⟩⟩

theorem Has.fourier (k0 : κ ≠ 0) (a) : Rec.fourier z (un η) (κ * a) = Rec.fourier z (un η) κ / un η a := by
  rw [un]; split_ifs with e
  · have := IsSchwartz.haar_affine ⟨h.isSchwartz_characterFunction.1.mul (lc_psi (z := z) κ), h.isSchwartz_characterFunction.2.mul_right⟩ (Classical.arbitrary _) (c := a) (j := 0) (by simpa) 0
    rw [zpow_zero, one_mul] at this
    rw [eq_div_iff ((map_ne_zero η).2 (by rintro rfl; simp at e)), mul_comm]
    refine ((haar p K).map_smul _ _).symm.trans ((congrArg _ (funext fun x => ?_)).trans this)
    simp [un, e]; ring_nf
  · rw [div_zero]
    refine h.vanish h.isSchwartz_characterFunction h.add fun u n => ?_
    have u1 := (ite_ne_right_iff.1 n).1
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm (by simpa [u1, k0]), norm_div, u1, div_one]
    exact le_max_of_le_left (mul_le_of_le_one_left (norm_nonneg _) h.le)

theorem Has.congr (k : Has z r ε κ θ) (e : ∀ u, ‖u - 1‖ < ε → η u = θ u) : Rec.fourier z (un η) κ = Rec.fourier z (un θ) κ := by
  rw [← sub_eq_zero, ← h.vanish (F := un η - un θ) (y := κ) ⟨h.isSchwartz_characterFunction.1.sub k.isSchwartz_characterFunction.1, h.isSchwartz_characterFunction.2.sub k.isSchwartz_characterFunction.2⟩
    (fun u t l => by simp [h.add u t l, k.add u t l, sub_mul]) fun u n => ?_]
  · simp only [Rec.fourier, ← map_sub, Pi.sub_def, sub_mul]
  have u1 : ‖u‖ = 1 := by by_contra c; simp [un, c] at n
  rw [div_sub' (by rintro rfl; simp at u1), ← one_sub_mul, norm_div, norm_mul, u1, div_one, norm_sub_rev]
  gcongr; exact not_lt.1 fun l => by simp [un, e u l] at n

theorem Has.invGamma (k1 : 1 < ‖κ‖) (U : Unif p K) : invGamma z U η = η κ * Rec.fourier z (un η) κ := by
  have k0 := norm_pos_iff.1 (one_pos.trans k1)
  have p0 := norm_pos_iff.2 U.ne
  obtain ⟨j, e⟩ := U.exists_zpow k0
  have neg : j < 0 := (one_lt_zpow_iff_right_of_lt_one₀ p0 U.lt).1 (e ▸ k1)
  have (i : ℤ) : shell z U η i = if i = j then η κ * Rec.fourier z (un η) κ else 0 := by
    rw [shell, show onUnits (⇑η)⁻¹ = un η by ext; simp [onUnits, un], ← mul_div_cancel₀ (U.π ^ i) k0, h.fourier k0]
    simp only [un, norm_div, norm_zpow, e, div_eq_one_iff_eq (zpow_ne_zero j p0.ne'), zpow_right_inj₀ p0 U.lt.ne]
    have := zpow_ne_zero i ((map_ne_zero η).2 U.ne)
    split_ifs <;> simp; field_simp
  simp only [Rec.invGamma, this]
  rw [finsum_eq_single _ (-j - 1).toNat fun _ _ => if_neg (by omega), if_pos (by omega), if_neg neg.ne']; simp

theorem Has.norm (k0 : κ ≠ 0) {n : ℕ} (ord : ∀ a ≠ 0, η a ^ p ^ n = 1) (le : ‖(p : K) ^ n * κ‖ ≤ 1) :
    ‖Rec.fourier z (un η) κ‖ ^ 2 = ‖κ‖ ^ Module.finrank ℚ_[p] K * rootDisc p K ^ 2 := by
  have U : Unif p K := Classical.arbitrary _
  obtain ⟨j, e⟩ := U.exists_zpow k0
  obtain ⟨c, nc, inv⟩ := exists_fourier_fourier K z
  let ψ : AddChar K ℂ_[p] := ⟨psi z, psi_eq_one (by simp), psi_add⟩
  have iso := norm_haar_inv (F := fun x => un η x * psi z (-(x * κ))) ⟨h.isSchwartz_characterFunction.1.mul (lc_psi κ), h.isSchwartz_characterFunction.2.mul_right⟩ (n := n) fun a ne => by
    obtain ⟨a1, a0⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul ne)
    rw [mul_pow, un, if_pos a1, ord a (by simpa using a0), one_mul]
    exact (ψ.map_nsmul_eq_pow _ _).symm.trans (psi_eq_one (by simpa [a1] using le))
  have sw := h.isSchwartz_characterFunction.fourier (z := z)
  have : Rec.fourier z (un η) κ * haar p K (fun x => un η x * psi z (-(x * κ)))⁻¹ =
      ((p : ℂ_[p]) ^ U.f) ^ j * Rec.fourier z (Rec.fourier z (un η)) (-1) := by
    refine ((haar p K).map_smul _ _).symm.trans ((congrArg _ (funext fun x => ?_)).trans
      (IsSchwartz.haar_affine ⟨sw.1.mul (lc_psi (z := z) (-1)), sw.2.mul_right⟩ U e 0))
    simp [h.fourier k0, show ∀ a : K, psi z (-a) = (psi z a)⁻¹ from ψ.map_neg_eq_inv]; ring_nf
  rw [sq]; nth_rw 2 [Rec.fourier]
  rw [← iso, ← norm_mul, this, inv _ h.isSchwartz_characterFunction, e, ← zpow_natCast (_ ^ j), zpow_comm, zpow_natCast, eq_inv_of_mul_eq_one_left U.norm_pow,
    norm_mul, norm_zpow, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  simp [un, nc]

end ArtinSoluble.C.Deep.GaussIntegralPhase₂
