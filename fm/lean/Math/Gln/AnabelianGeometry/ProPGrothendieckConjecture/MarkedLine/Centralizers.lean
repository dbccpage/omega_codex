import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
theorem toAdd_map_eq_mul_of_padicPow {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {y w : Q} {u : ℤ_[p]} (h : IsPadicPower₅ p y u w) {l : Q →* Multiplicative ℤ_[p]} (c : Continuous l) :
    (l w).toAdd = u * (l y).toAdd := by
  obtain ⟨e, ec, rfl, rfl⟩ := h
  refine PadicInt.denseRange_natCast.induction_on u (isClosed_eq (continuous_toAdd.comp (c.comp (ec.comp continuous_ofAdd))) (by fun_prop)) fun m => ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, toAdd_pow]; simp
theorem markCentralizersAndCentre_of_magnusEmbeddingsExist : PW → CommutatorWithGenerator → MagnusEmbeddingsExist → MarkCentralizersAndCentre := by
  intro pw cm ma p _ Q _ _ _ _ _ _ n x mk pp
  obtain ⟨μ, hμ⟩ := ma p Q n x mk pp
  have n3 := mk.1
  have A : ∀ i la w z, la ≠ 0 → IsPadicPower₅ p (x i) la w → z * w = w * z → ∃ t, IsPadicPower₅ p (x i) t z := by
    intro i la w z h0 hw hz
    obtain ⟨o, ho⟩ : ∃ o, i ≠ o := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
      exact (exists_ne i).imp fun _ h => h.symm
    obtain ⟨-, inj, h1, hx, -, hl, hS, -⟩ := hμ o
    obtain ⟨l, ⟨lc, lv⟩, -⟩ := hl i
    have B : μ o w - 1 - la • X i ∈ J p n 2 := fun v hv => by
      match v, hv with
      | [], _ => simp [h1]
      | [k], _ =>
        obtain ⟨l, ⟨lc, lv⟩, h⟩ := hl k
        simp [h, toAdd_map_eq_mul_of_padicPow hw lc, lv, X_apply, ho, eq_comm]
    obtain ⟨e, ec, e1, rfl⟩ := hw
    obtain ⟨S, -, s1, s2⟩ := hS o (e.comp l) (ec.comp lc)
    have li : l (x i) = .ofAdd 1 := Multiplicative.toAdd.injective (by simp [lv, ho])
    have le : ∀ u, l (e u) = u := fun u => Multiplicative.toAdd.injective (by simpa [li] using toAdd_map_eq_mul_of_padicPow (u := u.toAdd) ⟨e, ec, e1, rfl⟩ lc)
    have sx : S (X i) = X i := by simpa [hx i ho, li, e1] using s1 (x i)
    refine ⟨(l z).toAdd, e, ec, e1, (mul_inv_eq_one.1 (inj ?_)).symm⟩
    set y := z * (e (.ofAdd (l z).toAdd))⁻¹ with hy
    have cy : y * e (.ofAdd la) = e (.ofAdd la) * y := by
      rw [hy, ← mul_assoc, ← hz, mul_assoc, mul_assoc, ← map_inv, ← map_mul, ← map_mul, mul_comm]
    have sy : S (μ o y - 1) = 0 := by rw [map_sub, s1, show (e.comp l) y = 1 by simp [hy, le]]; simp
    rw [map_one, ← sub_eq_zero]
    refine J_inf fun j => ?_
    induction j with
    | zero => exact J_zero _
    | succ j ih =>
      obtain ⟨c, hc⟩ := (cm p n i j).1 _ ih (J_smul h0 (by
        have := (J p n (j + 2)).sub_mem (add_comm 2 j ▸ J_mul B ih) (J_mul ih B)
        convert this using 1
        have := congrArg (μ o) cy
        simp only [map_mul] at this
        simp only [mul_sub, sub_mul, smul_sub, this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel))
      have := s2 _ _ hc
      rw [map_sub, sy, map_smul, map_pow, sx] at this
      simpa using (J p n (j + 1)).sub_mem hc this
  refine ⟨A, fun z hz => ?_⟩
  obtain ⟨f, -, hf, h⟩ := pw p Q pp
  have x1 : ∀ i, IsPadicPower₅ p (x i) 1 (x i) := fun i => (hf _ _ _).2 (by simpa using ((h (x i)).2.1 1).symm)
  obtain ⟨s, hs⟩ := A ⟨0, by omega⟩ 1 _ z one_ne_zero (x1 _) (hz _)
  obtain ⟨t, ht⟩ := A ⟨1, by omega⟩ 1 _ z one_ne_zero (x1 _) (hz _)
  obtain ⟨l, ⟨lc, lv⟩, -⟩ := (hμ ⟨2, by omega⟩).2.2.2.2.2.1 ⟨0, by omega⟩
  have := (toAdd_map_eq_mul_of_padicPow hs lc).symm.trans (toAdd_map_eq_mul_of_padicPow ht lc)
  obtain rfl : s = 0 := by simpa [lv] using this
  obtain ⟨e, -, -, rfl⟩ := hs
  simp
end ProPGrothendieck.MarkedLine
