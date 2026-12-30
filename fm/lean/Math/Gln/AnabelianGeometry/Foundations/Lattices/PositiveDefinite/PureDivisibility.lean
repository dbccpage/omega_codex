import Mathlib

namespace PadicSections.G.PureSubgroupDivisibility

variable {H : Type} [AddCommGroup H]

theorem q_eq_zero {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {x : H} (h : q x = 0) : x = 0 := by
  by_contra hx
  have := hq x hx
  omega

theorem tf {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {n : ℤ} (hn : n ≠ 0) {x : H}
    (h : n • x = 0) : x = 0 := by
  apply q_eq_zero hq
  have h1 : q (n • x) = (n * n) • q x := QuadraticMap.map_smul q n x
  rw [h, QuadraticMap.map_zero, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hn hn)

theorem dvd_iff_toZMod {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) :
    (l : ℤ_[l]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem dvd_sub_val {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) :
    (l : ℤ_[l]) ∣ x - ((PadicInt.toZMod x).val : ℤ_[l]) := by
  rw [dvd_iff_toZMod, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

theorem r_sum {l N k : ℕ} [Fact l.Prime] (r : H →+ (Fin N → ℤ_[l])) (u : Fin k → H) (a : Fin k → ℤ) (i : Fin N) :
    r (∑ j, a j • u j) i = ∑ j, (a j : ℤ_[l]) * r (u j) i := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]

theorem pure_dvd {l N m : ℕ} [Fact l.Prime] (r : H →+ (Fin N → ℤ_[l]))
    (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u')
    (v : Fin m → H) (hv : LinearIndependent ℤ v)
    (hp : ∀ w : H, (l : ℤ) • w ∈ Submodule.span ℤ (Set.range v) → w ∈ Submodule.span ℤ (Set.range v))
    (a : Fin m → ℤ) (ha : ∀ i, (l : ℤ_[l]) ∣ r (∑ j, a j • v j) i) : ∀ j, (l : ℤ) ∣ a j := by
  obtain ⟨w, hw⟩ := hr _ ha
  have hws : w ∈ Submodule.span ℤ (Set.range v) := by
    apply hp
    rw [natCast_zsmul, ← hw]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hws
  have key : ∑ j, (a j - (l : ℤ) * e j) • v j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [hw, ← he, ← Finset.smul_sum, natCast_zsmul, sub_self]
  intro j
  have := Fintype.linearIndependent_iff.mp hv _ key j
  exact ⟨e j, by linarith⟩

end PadicSections.G.PureSubgroupDivisibility
