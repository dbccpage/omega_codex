import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MaximalUnramifiedNorm.Norm

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable (p) in
def levelRootsIntegralSpan (M : ℕ) : AddSubgroup (PadicAlgCl p) :=
  AddSubgroup.closure {x | ∃ c : ℚ_[p], ‖c‖ ≤ 1 ∧ ∃ u : PadicAlgCl p, u ^ M = 1 ∧ x = c • u}

theorem levelRootsIntegralSpan_mono {M N : ℕ} (h : M ∣ N) : levelRootsIntegralSpan p M ≤ levelRootsIntegralSpan p N := by
  refine AddSubgroup.closure_mono (fun x hx => ?_)
  obtain ⟨c, hc, u, hu, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := h
  exact ⟨c, hc, u, by rw [pow_mul, hu, one_pow], rfl⟩

theorem levelRootsIntegralSpan_le {M : ℕ} (hM : 0 < M) (hpM : ¬ p ∣ M) : levelRootsIntegralSpan p M ≤ rootsOfUnityIntegralSpan p := by
  refine (AddSubgroup.closure_le _).2 (fun x hx => ?_)
  obtain ⟨c, hc, u, hu, rfl⟩ := hx
  exact AddSubgroup.subset_closure ⟨c, hc, u, ⟨M, hM, hpM, hu⟩, rfl⟩

theorem exists_mem_levelRootsIntegralSpan {b : PadicAlgCl p} (hb : b ∈ rootsOfUnityIntegralSpan p) :
    ∃ M : ℕ, 0 < M ∧ ¬ p ∣ M ∧ b ∈ levelRootsIntegralSpan p M := by
  refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hb
  · obtain ⟨c, hc, u, ⟨m, hm, hpm, hu⟩, rfl⟩ := hx
    exact ⟨m, hm, hpm, AddSubgroup.subset_closure ⟨c, hc, u, hu, rfl⟩⟩
  · exact ⟨1, one_pos, hp.out.not_dvd_one, zero_mem _⟩
  · obtain ⟨m, hm, hpm, hxm⟩ := hx
    obtain ⟨n, hn, hpn, hyn⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, fun h => (hp.out.dvd_mul.1 h).elim hpm hpn, ?_⟩
    exact add_mem (levelRootsIntegralSpan_mono (dvd_mul_right m n) hxm) (levelRootsIntegralSpan_mono (dvd_mul_left n m) hyn)
  · obtain ⟨m, hm, hpm, hxm⟩ := hx
    exact ⟨m, hm, hpm, neg_mem hxm⟩

variable (p) in
def levelSpanReduction : Prop :=
  ∀ M : ℕ, 0 < M → ¬ p ∣ M → ∀ b ∈ levelRootsIntegralSpan p M, ‖b‖ < 1 → (p : ℚ_[p])⁻¹ • b ∈ levelRootsIntegralSpan p M

theorem Red_of_RedM (h : levelSpanReduction p) : integralSpanReduction p := by
  intro b hb hb1
  obtain ⟨M, hM, hpM, hbM⟩ := exists_mem_levelRootsIntegralSpan hb
  exact levelRootsIntegralSpan_le hM hpM (h M hM hpM b hbM hb1)

theorem K0_discrete_of_RedM (h : levelSpanReduction p) :
    ∀ a ∈ maxUnramified p, a ≠ 0 → ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ n :=
  discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (Red_of_RedM h)

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red
