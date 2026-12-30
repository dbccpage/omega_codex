import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.RelativeIndexInequalities
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
theorem torsionFiltrationRankBound_of_indexBound_of_powerMap (fl1 : HilbertianFields.TorsionFiltrationIndexBound) (fl2 : HilbertianFields.TorsionFiltrationPowerMap) : HilbertianFields.TorsionFiltrationRankBound := by
  intro n
  refine ⟨n * n * (n * (n * n + 1) + n * n + 1), fun G A _ _ _ p m H V _ hp hc h2 hV hm => ?_⟩
  by_cases z : V.relIndex H = 0
  · exact z.le.trans (Nat.zero_le _)
  have an : ∀ i k, torsionFixingSubgroup₃ G A (p ^ (i + k)) ≤ torsionFixingSubgroup₃ G A (p ^ i) := fun i k => fixingSubgroup_antitone G A fun P (e : p ^ i • P = 0) =>
    show p ^ (i + k) • P = 0 by rw [pow_add, mul_comm, mul_smul, e, smul_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Subgroup G, ∀ i, K i = H ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 2)) := ⟨_, fun _ => rfl⟩
  have k0 : ∀ i, K i ≤ H := fun i => (hK i).le.trans inf_le_left
  have k1 : ∀ i, K i ≤ torsionFixingSubgroup₃ G A (p ^ (i + 2)) := fun i => (hK i).le.trans inf_le_right
  have k2 : ∀ i, K i ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 2 + 1)) = K (i + 1) := fun i => by rw [hK, hK, inf_assoc, inf_eq_right.2 (an (i + 2) 1)]
  have nz : ∀ i, V.relIndex (K i) ≠ 0 := fun i e => z (Subgroup.relIndex_eq_zero_of_le_right (k0 i) e)
  choose d0 d1 j hj using fun i => fl1 G A p n (i + 2) (K i) hp hc (Nat.succ_pos _) (k1 i)
  have j1 : ∀ i, j i ≤ n * n := fun i => (Nat.pow_le_pow_iff_right hp.one_lt).1 ((hj i).ge.trans (d1 i))
  have st : ∀ i, V.relIndex (K i) ≤ V.relIndex (K (i + 1)) * p ^ (n * n) := fun i => by
    have := RelativeIndexInequalities.relIndex_le_relIndex_inf_mul (V := V) (K := K i) (F := torsionFixingSubgroup₃ G A (p ^ (i + 2 + 1))) (by rw [k2]; exact nz _) (d0 i).ne'
    rw [k2] at this
    exact this.trans (Nat.mul_le_mul_left _ (d1 i))
  obtain ⟨t, ht⟩ := RelativeIndexInequalities.exists_torsion_divisibility_sequence A hp hc
  have key := RelativeIndexInequalities.le_pow_of_decreasing_potential (a := fun i => V.relIndex (K (i + 1))) (Φ := fun i => t (i + 2) * (n * n + 1) + (n * n - j i)) (pow_pos hp.pos (n * n)) (fun i => by
    have a := j1 i
    have b := j1 (i + 1)
    rcases (ht (i + 2)).2 with l | ⟨e, c⟩
    · refine .inl ⟨?_, st _⟩
      have := Nat.mul_le_mul_right (n * n + 1) (Nat.succ_le_of_lt l)
      rw [Nat.succ_mul] at this
      show t (i + 2 + 1) * (n * n + 1) + _ < _
      omega
    have f := fl2 G A p (i + 2) (K i) (by omega) (k1 i) c
    rw [k2] at f
    obtain ⟨f1, f2⟩ := f (d0 (i + 1))
    have e' : t (i + 1 + 2) = t (i + 2) := e
    rcases ((Nat.pow_le_pow_iff_right hp.one_lt).1 ((hj i).ge.trans (f1.trans (hj (i + 1)).le))).lt_or_eq with l | l
    · exact .inl ⟨by simp only [e']; omega, st _⟩
    refine .inr ⟨by simp only [e', l]; rfl, RelativeIndexInequalities.relIndex_le_of_cosets_meet (nz _) fun g x => ?_⟩
    obtain ⟨h, y, w⟩ := f2 ((hj i).trans ((congrArg _ l).trans (hj (i + 1)).symm)) g x
    exact ⟨h ^ p, hV h (k0 i y), (hK _).ge ⟨H.mul_mem (H.inv_mem (H.pow_mem (k0 i y) p)) (k0 _ x), w⟩⟩) m 0
    (Subgroup.relIndex_eq_one.2 (by
      rw [hK, zero_add]
      exact (inf_le_inf_left H (an m 3)).trans hm)).le
  have := st 0
  rw [hK 0, inf_eq_left.2 h2] at this
  refine this.trans ((Nat.mul_le_mul_right _ key).trans ?_)
  rw [← pow_succ, pow_mul p (n * n)]
  exact Nat.pow_le_pow_right (pow_pos hp.pos _) (Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_right _ (ht _).1) (Nat.sub_le _ _)))
end HilbertianFields.HilbertianProofs
