import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.HoweMirabolicSupport
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem ex (g h : Matrix (Fin k) (Fin k) K) : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
private theorem pr {X Y : Matrix (Fin k) (Fin k) K} {s t c : ℤ} (h : ∀ a b : Fin k, IsDivisibleByUniformizerPow O π (X a b) (s + c * ((a : ℤ) - b)))
    (h' : ∀ a b : Fin k, IsDivisibleByUniformizerPow O π (Y a b) (t + c * ((a : ℤ) - b))) (a b : Fin k) : IsDivisibleByUniformizerPow O π ((X * Y) a b) (s + t + c * ((a : ℤ) - b)) := by
  rw [mul_apply]; exact isDivisibleByUniformizerPow_sum _ _ fun l _ => isDivisibleByUniformizerPow_mul (h a l) (h' l b) (by ring)
private theorem hmul (F : Fr O π ψ) {m : ℕ} (h h' : GL (Fin k) K) (a : InHoweSubgroup O π m h) (b : InHoweSubgroup O π m h') : InHoweSubgroup O π m (h * h') := by
  intro i j
  rw [Units.val_mul, ex]
  exact isDivisibleByUniformizerPow_add (isDivisibleByUniformizerPow_add (a i j) (b i j)) (isDivisibleByUniformizerPow_mono F (pr a b i j) (by omega))
private theorem hinv (F : Fr O π ψ) {m : ℕ} (hm : 1 ≤ m) (h : GL (Fin k) K) (a : InHoweSubgroup O π m h) : InHoweSubgroup O π m h⁻¹ := by
  choose n hn using fun x : Fin k × Fin k => exists_isDivisibleByUniformizerPow F ((h⁻¹.val - 1) x.1 x.2)
  obtain ⟨t, ht⟩ := Finite.bddBelow_range fun x : Fin k × Fin k => n x - 2 * m * ((x.1 : ℤ) - x.2)
  have e : h⁻¹.val - 1 = -((h.val - 1) + (h.val - 1) * (h⁻¹.val - 1)) := by
    have := ex h.val h⁻¹.val
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self] at this
    rw [eq_neg_iff_add_eq_zero, this]; abel
  have : ∀ s, min t m ≤ s → s ≤ m → ∀ i j : Fin k, IsDivisibleByUniformizerPow O π ((h⁻¹.val - 1) i j) (s + 2 * m * ((i : ℤ) - j)) := by
    refine Int.le_induction (fun _ i j => isDivisibleByUniformizerPow_mono F (hn (i, j)) ?_) fun s _ ih l i j => ?_
    · have : t ≤ n (i, j) - 2 * m * ((i : ℤ) - j) := ht ⟨(i, j), rfl⟩
      omega
    · rw [e]
      exact isDivisibleByUniformizerPow_neg (isDivisibleByUniformizerPow_add (isDivisibleByUniformizerPow_mono F (a i j) (by omega)) (isDivisibleByUniformizerPow_mono F (pr a (ih (by omega)) i j) (by omega)))
  exact this m (min_le_right _ _) le_rfl
private theorem sd1 (h : GL (Fin (k + 1)) K) : sd h = ∑ i : Fin k, (h.val - 1) i.castSucc i.succ := by
  simp [sd, Fin.castSucc_lt_succ.ne]
private theorem hsd (F : Fr O π ψ) {m : ℕ} (h h' : GL (Fin (k + 1)) K) (a : InHoweSubgroup O π m h) (b : InHoweSubgroup O π m h') :
    ψ (sd (h * h')) = ψ (sd h) * ψ (sd h') := by
  simp only [sd1, Units.val_mul, ex h.val, Matrix.add_apply, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  rw [F.2.2.2.2.1 (∑ i : Fin k, ((h.val - 1) * (h'.val - 1)) i.castSucc i.succ), mul_one]
  refine sum_mem fun i _ => isDivisibleByUniformizerPow_zero_iff_mem.1 (isDivisibleByUniformizerPow_mono F (pr a b _ _) ?_)
  simp; omega
private theorem ul (F : Fr O π ψ) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : ∀ h : GL (Fin k) K, InHoweSubgroup O π m h →
    (∀ a b : Fin k, r ≤ b → a < b → h.val a b = 0) → ∃ n, Up n ∧ InHoweSubgroup O π m n ∧ ∀ a b, a < b → (n * h).val a b = 0 := by
  induction r with
  | zero => exact fun g _ h => ⟨1, unipotentUpper_one, fun a b => by simpa using isDivisibleByUniformizerPow_zero_left _,
      fun a b l => by rw [one_mul]; exact h a b (Nat.zero_le _) l⟩
  | succ r ih =>
    intro g hg h
    by_cases hr : r < k
    swap
    · exact ih g hg fun a b l => by omega
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Fin k, ρ.val = r := ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨u0, u1⟩ := inv_mem_of_isDivisibleByUniformizerPow_sub_one F (x := g.val ρ ρ) (by simpa using isDivisibleByUniformizerPow_mono F (m := 1) (hg ρ ρ) (by simpa using hm))
    let n := oneAddSqZeroUnit (vecMulVec (fun a => if a < ρ then -g.val a ρ * (g.val ρ ρ)⁻¹ else 0) (Pi.single ρ 1)) (vecMulVec_mul_self_eq_zero (by simp))
    have n1 : Up n := unipotentUpper_oneAddSqZeroUnit _ _ fun a d q => by
      simp only [vecMulVec_apply, Pi.single_apply]
      split_ifs with q1 q2 <;> first | omega | simp
    have n2 : InHoweSubgroup O π m n := fun a d => by
      simp only [n, oneAddSqZeroUnit_val, add_sub_cancel_left, vecMulVec_apply, Pi.single_apply]
      split_ifs with q1 q2
      · subst q2
        rw [mul_one]
        exact isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_neg (by simpa [q1.ne] using hg a d)) (isDivisibleByUniformizerPow_zero_iff_mem.2 u1) (add_zero _).symm
      all_goals simpa using isDivisibleByUniformizerPow_zero_left _
    obtain ⟨n', a1, a2, a3⟩ := ih (n * g) (hmul F _ _ n2 hg) fun a b l l' => by
      rw [Units.val_mul, oneAddSqZeroUnit_val, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply]
      rcases (show ρ ≤ b from l).eq_or_lt with rfl | l
      · simp [l', u0]
      · simp [h a b l l', h ρ b l l]
    exact ⟨n' * n, unipotentUpper_mul a1 n1, hmul F _ _ a2 n2, by rwa [mul_assoc]⟩
theorem howe_vectors_holds : HoweSubgroupProperties := by
  intro K _ O π Om _ ψ k F m hm
  refine ⟨fun h h' a b => ⟨hmul F _ _ a (hinv F hm _ b), hsd F _ _ a b⟩, fun h a => ?_, fun W L R => ?_⟩
  · obtain ⟨n, a1, a2, a3⟩ := ul F hm (k + 1) h a fun a b l => by omega
    have b := hmul F _ _ a2 a
    have e : h = n⁻¹ * (n * h) := by group
    refine ⟨n⁻¹, n * h, upperTriangular_inv₄ a1, hinv F hm _ a2, e, ?_, fun i j => ?_⟩
    · conv_lhs => rw [e]
      rw [hsd F _ _ (hinv F hm _ a2) b, show sd (n * h) = 0 from
        Finset.sum_eq_zero fun i _ => a3 _ _ Fin.castSucc_lt_succ, AddChar.map_zero_eq_one, mul_one]
    · rcases lt_or_ge i j with l | l
      · rw [Matrix.sub_apply, a3 i j l, one_apply_ne l.ne, sub_zero]; exact isDivisibleByUniformizerPow_zero_left _
      · refine isDivisibleByUniformizerPow_mono F (b i j) (le_add_of_nonneg_right (mul_nonneg (by omega) (by omega)))
  · refine exists_Up_mul_of_Mir_of_ne_zero ψ (fun a b x => IsDivisibleByUniformizerPow O π x (m + 2 * m * ((a : ℤ) - b))) (InHoweSubgroup O π m) (fun _ => Iff.rfl)
      (fun _ _ => isDivisibleByUniformizerPow_zero_left _) (hmul F) (fun i b x _ h => isDivisibleByUniformizerPow_of_character_eq_one F fun c hc => h c ?_)
      (fun a x h => (inv_mem_of_isDivisibleByUniformizerPow_sub_one F (isDivisibleByUniformizerPow_mono F h (by simpa using hm))).1) W L R
    convert hc using 1
    simp; ring
end PadicSections.G.FunctionFieldLanglands.Lo
