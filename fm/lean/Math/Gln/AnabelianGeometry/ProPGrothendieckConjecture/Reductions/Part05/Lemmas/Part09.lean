import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {l : ℕ} [hl : Fact l.Prime]
theorem dk_mem_tk_of_mem {z : V} (h : z ∈ Λ) : dk Λ l z ∈ Tk (V ⧸ Λ) l := by
  have l0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  refine ⟨by simpa [dk] using h, fun n => ?_⟩
  rw [dk, dk, ← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
  congr 2
  rw [pow_succ]; field_simp
theorem exists_lattice_lift_of_torsion (k : ℕ) (y : V ⧸ Λ) (h : l ^ k • y = 0) : ∃ z ∈ Λ, dk Λ l z k = y := by
  have l0 : (l : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨l ^ k • z, (QuotientAddGroup.eq_zero_iff _).1 ((QuotientAddGroup.mk_nsmul _ _ _).trans h), ?_⟩
  rw [dk, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, inv_smul_smul₀ l0]
end
theorem pow_smul_shift_eq_of_mem_tk {Q : Type} [AddCommGroup Q] {l : ℕ} {x : ℕ → Q} (h : x ∈ Tk Q l) (m s : ℕ) : l ^ s • x (m + s) = x m := by
  induction s with
  | zero => simp
  | succ s i => rw [pow_succ, mul_smul, ← add_assoc, h.2, i]
theorem pow_dvd_of_norm_intCast_le {l : ℕ} [Fact l.Prime] (k : ℤ) (m : ℕ) (h : ‖(k : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ ^ m) : (l : ℤ) ^ m ∣ k := by
  rw [← Padic.norm_int_le_pow_iff_dvd, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← PadicAlgCl.norm_extends, ← PadicComplex.norm_extends]
  convert h using 2
  exact (congrArg (algebraMap (PadicAlgCl l) ℂ_[l]) (map_intCast (algebraMap ℚ_[l] (PadicAlgCl l)) k)).trans (map_intCast _ k)
theorem fifthReduction_of_hypothesis : SH → LS := by
  intro sh V _ _ Λ n B e l hl
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  refine ⟨fun k y h => let ⟨z, a, b⟩ := exists_lattice_lift_of_torsion k y h; ⟨_, dk_mem_tk_of_mem a, b⟩, fun x hx h => funext fun m => ?_⟩
  have mem : ∀ z, z ∈ Λ ↔ ∀ i, ∃ k : ℤ, (k : ℝ) = B.repr z i := fun z => by
    rw [← e]; exact B.mem_span_iff_repr_mem ℤ z
  choose a ha using fun z : Λ => (mem z).1 z.2
  let u : Fin n → Λ →+ ℤ := fun i => .mk' (a · i) fun y z => Int.cast_injective (α := ℝ) (by simp [ha])
  choose c c1 c2 c3 using fun i => h (u i)
  choose C hC using fun i => sh _ l _ (c1 i)
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt D l1
  obtain ⟨z, z1, z2⟩ := exists_lattice_lift_of_torsion (l := l) (m + s) (x (m + s)) (by simpa [hx.1] using pow_smul_shift_eq_of_mem_tk hx 0 (m + s))
  rw [← pow_smul_shift_eq_of_mem_tk hx m s, ← z2, pow_smul_shift_eq_of_mem_tk (dk_mem_tk_of_mem z1), dk, Pi.zero_apply, QuotientAddGroup.eq_zero_iff, mem]
  intro i
  have t := (hC i (m + s) _ (dk_mem_tk_of_mem z1) x hx).2.2 z2
  rw [c3, sub_zero, c2 i ⟨z, z1⟩] at t
  obtain ⟨k, hk⟩ := pow_dvd_of_norm_intCast_le _ m (t.trans ((mul_le_mul_of_nonneg_right ((hD ⟨i, rfl⟩).trans hs.le) (by positivity)).trans_eq (by
    rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one])))
  refine ⟨k, ?_⟩
  rw [map_smul, Finsupp.smul_apply, ← ha ⟨z, z1⟩, show a ⟨z, z1⟩ i = _ from hk]
  push_cast
  rw [smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
end ProPGrothendieck.GrothendieckReductions.S
