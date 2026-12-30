import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem dvd_of_pow_mem_of_minimal {W : Subgroup F} {x : F} {n : ℕ} (hn : 0 < n)
    (hmin : ∀ m : ℕ, 0 < m → m < n → x ^ m ∉ W) {e : ℕ} (he : x ^ e ∈ W) (hxn : x ^ n ∈ W) :
    n ∣ e := by
  have h1 : x ^ (e % n) ∈ W := by
    have e1 : x ^ (e % n) = x ^ e * ((x ^ n) ^ (e / n))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e1]
    exact W.mul_mem he (W.inv_mem (W.pow_mem hxn _))
  by_contra hd
  have hpos : 0 < e % n := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  exact hmin _ hpos (Nat.mod_lt _ hn) h1

theorem zpow_mem_zpowers_pow_of_minimal {W : Subgroup F} {x : F} {n : ℕ} (hn : 0 < n)
    (hmin : ∀ m : ℕ, 0 < m → m < n → x ^ m ∉ W) (hxn : x ^ n ∈ W) {k : ℤ} (hk : x ^ k ∈ W) :
    x ^ k ∈ Subgroup.zpowers (x ^ n) := by
  have hk' : x ^ k.natAbs ∈ W := by
    rcases Int.natAbs_eq k with h | h
    · rw [h, zpow_natCast] at hk; exact hk
    · rw [h, zpow_neg, zpow_natCast, inv_mem_iff] at hk; exact hk
  obtain ⟨q, hq⟩ := dvd_of_pow_mem_of_minimal hn hmin hk' hxn
  refine ⟨if 0 ≤ k then (q : ℤ) else -(q : ℤ), ?_⟩
  rcases Int.natAbs_eq k with h | h
  · rw [h]
    split_ifs with h0
    · dsimp only; rw [zpow_natCast, ← pow_mul, ← hq, zpow_natCast]
    · omega
  · rw [h]
    split_ifs with h0
    · have : k.natAbs = 0 := by omega
      rw [this] at hq
      have hq0 : q = 0 := by
        rcases Nat.mul_eq_zero.mp hq.symm with h1 | h1
        · omega
        · exact h1
      simp [this, hq0]
    · dsimp only; rw [zpow_neg, zpow_natCast, ← pow_mul, ← hq, zpow_neg, zpow_natCast]

theorem cyc_pow_eq_cyc_inf {W : Subgroup F} (hW : IsOpen (W : Set F)) {x : F} {n : ℕ} (hn : 0 < n)
    (hxn : x ^ n ∈ W) (hmin : ∀ m : ℕ, 0 < m → m < n → x ^ m ∉ W) :
    Cyc (x ^ n) = Cyc x ⊓ W := by
  have hWc : IsClosed (W : Set F) := W.isClosed_of_isOpen hW
  apply le_antisymm
  · refine le_inf ?_ ?_
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
      rw [Subgroup.zpowers_le]
      exact Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) n)
    · exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr hxn) hWc
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Subgroup.mem_inf.mp hy
    have hcl : y ∈ closure ((W : Set F) ∩ (Subgroup.zpowers x : Set F)) := by
      have := hW.inter_closure (s := (W : Set F)) (t := (Subgroup.zpowers x : Set F))
      apply this
      refine ⟨hy2, ?_⟩
      rw [← Subgroup.topologicalClosure_coe]
      exact hy1
    have hsub : (W : Set F) ∩ (Subgroup.zpowers x : Set F) ⊆ (Subgroup.zpowers (x ^ n) : Set F) := by
      rintro z ⟨hzW, k, rfl⟩
      exact zpow_mem_zpowers_pow_of_minimal hn hmin hxn hzW
    have := closure_mono hsub hcl
    rw [← Subgroup.topologicalClosure_coe] at this
    exact this

theorem padicHom_eq_zero_on_cyc {V : Subgroup F} {ℓ : F → ℤ_[p]} (hℓ : IsHom p V ℓ) {x : F}
    (hxV : Cyc x ≤ V) (hx : ℓ x = 0) : ∀ y ∈ Cyc x, ℓ y = 0 := by
  have hxv : x ∈ V := hxV (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x))
  have hpow : ∀ y ∈ Subgroup.zpowers x, ℓ y = 0 := by
    rintro y ⟨k, rfl⟩
    have hn : ∀ m : ℕ, ℓ (x ^ m) = 0 := by
      intro m
      induction m with
      | zero => simpa using padicHom_map_one p hℓ
      | succ m ih => rw [pow_succ, hℓ.2 _ (V.pow_mem hxv m) _ hxv, ih, hx, add_zero]
    rcases Int.natAbs_eq k with h | h
    · simp only at h ⊢; rw [h, zpow_natCast]; exact hn _
    · simp only at h ⊢; rw [h, zpow_neg, zpow_natCast, padicHom_map_inv p hℓ (V.pow_mem hxv _), hn, neg_zero]
  intro y hy
  have hcont : ContinuousOn ℓ (Cyc x : Set F) := hℓ.1.mono hxV
  have := Set.EqOn.of_subset_closure (f := ℓ) (g := fun _ => (0 : ℤ_[p]))
    (s := (Subgroup.zpowers x : Set F)) (t := (Cyc x : Set F)) hpow hcont continuousOn_const
    (Subgroup.le_topologicalClosure _) (by rw [Cyc, Subgroup.topologicalClosure_coe])
  exact this hy
end

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
