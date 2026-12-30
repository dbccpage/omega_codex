import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaloisAverage

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]

section setting

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) {m0 : ℕ}
  {s : Fin S.g → isometricAutFixing S.FF} (hs : isKummerDualGenerators S κ m0 s)

include h in
theorem eps_mem_FF (k : ℕ) : ε k ∈ S.FF :=
  constants_mem_FF S _ (eps_mem_C' S h.1 k)

include h hs in
theorem galoisMultiPower_r {N : ℕ} (k : ℕ) (b : Fin S.g → Fin N) (i : Fin S.g) :
    (galoisMultiPower s b).1 (r i (m0 + k)) = ε k ^ (b i : ℕ) * r i (m0 + k) := by
  classical
  rw [galoisMultiPower_gen s b _ (fun j => if i = j then ε k else 1)
    (fun j => by split_ifs; exact eps_mem_FF S h k; exact S.FF.one_mem)
    (fun j => (dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs j).2 i k)]
  simp [ite_pow]

include h hs in
theorem galoisMultiPower_fix_m0 {N : ℕ} (b : Fin S.g → Fin N) :
    ∀ a ∈ rootTowerLevel S r m0, (galoisMultiPower s b).1 a = a := by
  apply isometricAut_fix_closure_subfield
  rintro a (ha | ⟨i, rfl⟩)
  · exact isometricAutFixing_fix _ ha
  · have e := galoisMultiPower_r S h hs 0 b i
    simp only [Nat.add_zero] at e
    rw [e, h.1.1, one_pow, one_mul]

theorem baseRootTowerLevel_sub (r : Fin S.g → ℕ → CC) (m : ℕ) : baseRootTowerLevel S r m ⊆ rootTowerLevel S r m :=
  closure_mono (Subfield.closure_mono
    (Set.union_subset_union_left _ (fun a ha => constants_mem_FF S a ha)))

include h hs in
theorem galoisMultiPowerMean_mono (k : ℕ) (b' : Fin S.g → ℕ) (hb' : ∀ i, b' i < p ^ k) {v : CC}
    (hv : v ∈ rootTowerLevel S r m0) :
    galoisMultiPowerMean p k s (rootMonomial r (m0 + k) b' * v) = if (∀ i, b' i = 0) then v else 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  unfold galoisMultiPowerMean
  have e1 : ∀ b : Fin S.g → Fin (p ^ k), (galoisMultiPower s b).1 (rootMonomial r (m0 + k) b' * v) =
      (∏ i, ε k ^ ((b i : ℕ) * b' i)) * (rootMonomial r (m0 + k) b' * v) := by
    intro b
    rw [map_mul, galoisMultiPower_fix_m0 S h hs b v hv]
    unfold rootMonomial
    rw [map_prod]
    simp only [map_pow, galoisMultiPower_r S h hs]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_pow, ← pow_mul]
  rw [Finset.sum_congr rfl (fun b _ => e1 b), ← Finset.sum_mul]
  have e2 : ∑ b : Fin S.g → Fin (p ^ k), ∏ i, ε k ^ ((b i : ℕ) * b' i) =
      ∏ i, ∑ t : Fin (p ^ k), ε k ^ ((t : ℕ) * b' i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e2]
  simp only [sum_primitiveRoot_pow_mul_eq_ite (isCompatibleRootsOfUnity_isPrimitiveRoot h.1 k) (hb' _)]
  by_cases hall : ∀ i, b' i = 0
  · rw [if_pos hall]
    have hm : rootMonomial r (m0 + k) b' = 1 := by
      unfold rootMonomial
      simp [hall]
    simp only [hall, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm, one_mul]
    have h0 : ((p ^ (k * S.g) : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
    rw [← mul_assoc, show ((p ^ k : ℕ) : CC) ^ S.g = ((p ^ (k * S.g) : ℕ) : CC) by
      push_cast; rw [pow_mul], inv_mul_cancel₀ h0, one_mul]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul, mul_zero]

include h hs in
theorem galoisMultiPowerMean_mono2 (k : ℕ) (b : Fin S.g → Fin (p ^ k)) {v : CC} (hv : v ∈ rootTowerLevel S r m0) :
    galoisMultiPowerMean p k s (rootMonomial r (m0 + k) (fun i => (b i : ℕ)) * v) =
        (if b = 0 then v else 0) ∧
      galoisMultiPowerMean p (k + 1) s (rootMonomial r (m0 + k) (fun i => (b i : ℕ)) * v) =
        (if b = 0 then v else 0) := by
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hb0 : (∀ i, (b i : ℕ) = 0) ↔ b = 0 :=
    ⟨fun hh => funext fun i => Fin.ext (hh i), fun hh i => by simp [hh]⟩
  have hr : ∀ i, isCompatiblePowRoots p (S.y i) (r i) := fun i => (h.2 i).1
  constructor
  · rw [galoisMultiPowerMean_mono S h hs k _ (fun i => (b i).2) hv]
    simp only [hb0]
  · have em : rootMonomial r (m0 + k) (fun i => (b i : ℕ)) =
        rootMonomial r (m0 + (k + 1)) (fun i => p * (b i : ℕ)) := by
      unfold rootMonomial
      apply Finset.prod_congr rfl
      intro i _
      rw [pow_mul, show m0 + (k + 1) = m0 + k + 1 from rfl, (hr i).2 (m0 + k)]
    have hb' : ∀ i, p * (b i : ℕ) < p ^ (k + 1) := fun i => by
      rw [pow_succ, mul_comm (p ^ k)]
      exact Nat.mul_lt_mul_of_pos_left (b i).2 hp.pos
    rw [em, galoisMultiPowerMean_mono S h hs (k + 1) _ hb' hv]
    have hb1 : (∀ i, p * (b i : ℕ) = 0) ↔ b = 0 := by
      rw [← hb0]
      exact forall_congr' fun i => by simp [hp.ne_zero]
    simp only [hb1]

end setting

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
