import Gln.Functoriality.Statements.ArchimedeanParameters.DiscreteSeriesFourier
open Complex Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArchimedeanWeilGroup.StandardModuleNonzero
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc SymplecticTransfer ArchimedeanWeilGroup.DiscreteSeriesFourierRotation ArchimedeanWeilGroup.DiscreteSeriesTriangularConj ArchimedeanWeilGroup.DiscreteSeriesPolynomialVectors ArchimedeanWeilGroup.DiscreteSeriesWeightForm
variable {n : ℕ}
theorem realCharacter_sign {s : ℝ} (h : s = 1 ∨ s = -1) (E : ℕ) (u : ℂ) : chR E u s = (s : ℂ) ^ E := by
  rcases h with rfl | rfl <;> simp [chR]
theorem realCharacter_mul_norm_cpow {x : ℝ} (h : x ≠ 0) (e : ℕ) (u r : ℂ) : chR e u x * (‖x‖ : ℂ) ^ r = chR e (u + r) x := by
  have : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h
  simp only [chR, Real.norm_eq_abs, mul_assoc, Complex.cpow_add _ _ this]
theorem realCharacter_one₄ (e : ℕ) (u : ℂ) : chR e u 1 = 1 := by simp [chR]
variable (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
theorem std_one (a : Fin n) : realInducingCharacter β φ ε a 1 = 1 := by
  unfold realInducingCharacter
  generalize φ (β.blk a) = y
  rcases y with ⟨c | c, x⟩
  · exact realCharacter_one₄ _ _
  · dsimp only; split_ifs <;> exact realCharacter_one₄ _ _
theorem std_qc (a : Fin n) : IsQuasiCharacter₂ (realInducingCharacter β φ ε a) := by
  unfold realInducingCharacter
  generalize φ (β.blk a) = y
  rcases y with ⟨c | c, x⟩
  · exact LocalHarmonicAnalysis.Lr.C.qcR _ _
  · dsimp only; split_ifs <;> exact LocalHarmonicAnalysis.Lr.C.qcR _ _
variable {β}
abbrev fb (β : SymplecticTransfer.Blocks n) (i : Fin β.r) : Finset (Fin n) := Finset.univ.filter fun a => β.blk a = i
theorem card_fb_eq_card_block (i : Fin β.r) : (fb β i).card = Fintype.card (β.B i) := (Fintype.card_subtype _).symm
theorem fiber_eq_pair_of_card_two {i : Fin β.r} (h : (fb β i).card = 2) : ∃ a b : Fin n, a.val + 1 = b.val ∧ fb β i = {a, b} := by
  obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.1 h
  have main : ∀ x y : Fin n, x < y → fb β i = {x, y} → ∃ a b : Fin n, a.val + 1 = b.val ∧ fb β i = {a, b} := fun x y l e => by
    refine ⟨x, y, ?_, e⟩
    by_contra c
    have l' : x.val < y.val := l
    let m : Fin n := ⟨x.val + 1, by have := y.2; omega⟩
    have mx : x ≤ m := by simp [Fin.le_def, m]
    have my : m ≤ y := by simp only [Fin.le_def, m]; omega
    have bx : β.blk x = i := by
      have : x ∈ fb β i := by simp [e]
      simpa using this
    have by' : β.blk y = i := by
      have : y ∈ fb β i := by simp [e]
      simpa using this
    have : m ∈ fb β i := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_antisymm (by simpa [by'] using β.mono my) (by simpa [bx] using β.mono mx)
    rw [e] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m] at this
    omega
  rcases lt_or_gt_of_ne hxy with l | l
  · exact main x y l e
  · exact main y x l (by rw [e, Finset.pair_comm])
theorem pm_one {t : RealGL₂ n} (h : t.val.BlockTriangular id) (h' : t ∈ MaximalCompactGL ℝ n) (a) : t.val a a = 1 ∨ t.val a a = -1 := by
  have := LocalHarmonicAnalysis.Lr.B.norm_diag_eq_one_of_triangular_compact h h' a
  rw [Real.norm_eq_abs] at this
  rcases abs_eq (zero_le_one) |>.1 this with e | e <;> simp [e]
theorem blkE (hc : ∀ i, Fintype.card (β.B i) = (φ i).1.dim) (i : Fin β.r) : ∃ Φ : RealGL₂ n → ℂ, Pol Φ ∧ Φ 1 ≠ 0 ∧
    (∀ t ∈ MaximalCompactGL ℝ n, t.val.BlockTriangular id → ∀ k : RealGL₂ n, Φ (t * k) = (∏ a ∈ fb β i, realInducingCharacter β φ ε a (t.val a a)) * Φ k) ∧
    (∀ g g' : RealGL₂ n, (∀ a, β.blk a = i → ∀ c, g.val a c = g'.val a c) → Φ g = Φ g') ∧
    ∀ (a b : Fin n) (κ : ℕ) (h : a ≠ b), a < b → Qb β φ a b κ → β.blk a = i → ∃ P Q : RealGL₂ n → ℂ, ∀ (g : RealGL₂ n) (θ : ℝ),
      Φ (em h (rG θ) * g) = P g * exp (((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I) + Q g * exp (-(((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I)) := by
  have hcard := (card_fb_eq_card_block (β := β) i).trans (hc i)
  rcases hφ : φ i with ⟨c | c, x⟩
  · rw [hφ] at hcard
    obtain ⟨a, e⟩ := Finset.card_eq_one.1 (by simpa [SymmetricPowerDeduction.RI.dim] using hcard)
    have ba : β.blk a = i := by
      have : a ∈ fb β i := by simp [e]
      simpa using this
    have sa : realInducingCharacter β φ ε a = chR c.1.toNat (x + c.2 * I) := by
      simp only [realInducingCharacter, ba, hφ]
    refine ⟨fun g => (g.val a a : ℂ) ^ c.1.toNat, (pol_e a a).pow _, by simp, fun t ht tt k => ?_, fun g g' h => ?_, ?_⟩
    · rw [e, Finset.prod_singleton, sa, realCharacter_sign (pm_one tt ht a)]
      show (((t * k).val a a : ℝ) : ℂ) ^ _ = _ * ((k.val a a : ℂ) ^ _)
      rw [mul_diag tt ht]
      push_cast; rw [mul_pow]
    · simp only [h a ba a]
    · rintro a' b' κ h - ⟨-, c', x', e', -⟩ rfl
      rw [hφ] at e'
      cases e'
  · rw [hφ] at hcard
    obtain ⟨a, b, hab, e⟩ := fiber_eq_pair_of_card_two (β := β) (i := i) (by simpa [SymmetricPowerDeduction.RI.dim] using hcard)
    have ne : a ≠ b := fun e => by rw [e] at hab; omega
    have lt : a < b := by rw [Fin.lt_def]; omega
    have ma : a ∈ fb β i := by simp [e]
    have mb : b ∈ fb β i := by simp [e]
    have ba : β.blk a = i := by simpa using ma
    have bb : β.blk b = i := by simpa using mb
    have sa : realInducingCharacter β φ ε a = chR ((c.1 : ℕ) + 1 + ε i) (x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) := by
      simp only [realInducingCharacter, ba, hφ]
      rw [if_pos ⟨b, lt, bb⟩]
    have sb : realInducingCharacter β φ ε b = chR (ε i) (x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) := by
      simp only [realInducingCharacter, bb, hφ]
      rw [if_neg]
      rintro ⟨d, l, hd⟩
      have : d ∈ fb β i := by simp [hd]
      rw [e] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact lt_asymm l lt
      · exact lt_irrefl _ l
    refine ⟨powerCombination a b c.1 ((-1) ^ ε i), pol_b _ _ _ _, b_one ne _ (neg_one_pow_eq_or _ _), fun t ht tt k => ?_, fun g g' h => ?_, ?_⟩
    · rw [e, Finset.prod_pair ne, sa, sb, realCharacter_sign (pm_one tt ht a), realCharacter_sign (pm_one tt ht b)]
      exact b_t ⟨(c.1 : ℕ) + 1 + ε i, by ring⟩ _ _ (pm_one tt ht a) (pm_one tt ht b) (mul_diag tt ht k a) (mul_diag tt ht k b)
    · simp only [powerCombination, pP, pQ, wc, vc, h a ba, h b bb]
    · rintro a' b' κ h l ⟨q1, c', x', e', rfl⟩ rfl
      have m1 : a' ∈ ({a, b} : Finset (Fin n)) := e ▸ (by simp)
      have m2 : b' ∈ ({a, b} : Finset (Fin n)) := e ▸ (by simp [← q1])
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      have f1 : a' = a ∧ b' = b := by
        rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
        · exact absurd rfl h
        · exact ⟨rfl, rfl⟩
        · exact absurd l (lt_asymm lt)
        · exact absurd rfl h
      obtain ⟨rfl, rfl⟩ := f1
      rw [hφ] at e'
      cases e'
      exact ⟨pP a' b' c.1, fun g => (-1) ^ ε (β.blk a') * pQ a' b' c.1 g, fun g θ => by rw [b_rot]⟩
open AutomorphicRepresentationsGL.Loc (stdS) in
theorem exists_ne_zero_mem_standard_generators (hc : ∀ i, Fintype.card (β.B i) = (φ i).1.dim) : ∃ f ∈ stdS (realInducingCharacter β φ ε) (Qb β φ), f ≠ 0 := by
  choose Φ p1 p2 p3 p4 p5 using blkE φ ε hc
  have hT : ∀ t ∈ MaximalCompactGL ℝ n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL ℝ n, (fun g => ∏ i, Φ i g) (t * k) =
      (∏ a, realInducingCharacter β φ ε a (t.val a a)) * (fun g => ∏ i, Φ i g) k := fun t ht tt k _ => by
    simp only [p3 _ t ht tt k, Finset.prod_mul_distrib]
    rw [Finset.prod_fiberwise]
  obtain ⟨f, ev, ek, ep⟩ := exP (fun a => std_qc β φ ε a) (Pol.prod _ fun i => p1 i) hT
  refine ⟨f, ⟨ep, fun a b k lt hq => ?_⟩, fun e => ?_⟩
  · obtain ⟨q1, c, x, hφ, rfl⟩ := id hq
    set i := β.blk a with hi
    have hcard : (fb β i).card = 2 := by
      rw [card_fb_eq_card_block, hc, hφ]; simp [SymmetricPowerDeduction.RI.dim]
    obtain ⟨a', b', hab', e⟩ := fiber_eq_pair_of_card_two hcard
    have ma : a ∈ ({a', b'} : Finset (Fin n)) := e ▸ (by simp [← hi])
    have mb : b ∈ ({a', b'} : Finset (Fin n)) := e ▸ (by simp [← hi, q1])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
    have hab : a.val + 1 = b.val := by
      have l : a.val < b.val := lt
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> omega
    have s1 : ∀ y, realInducingCharacter β φ ε a y = chR ((c.1 : ℕ) + 1 + ε i) (x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) y := fun y => by
      simp only [realInducingCharacter, ← hi, hφ]
      rw [if_pos ⟨b, lt, q1.symm⟩]
    have s2 : ∀ y, realInducingCharacter β φ ε b y = chR (ε i) (x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2) y := fun y => by
      simp only [realInducingCharacter, ← q1, ← hi, hφ]
      rw [if_neg]
      rintro ⟨d, l, hd⟩
      have : d ∈ fb β i := by simp [q1, hd, ← hi]
      rw [e] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have l1 : b.val < d.val := l
      have l2 : a'.val + 1 = b'.val := hab'
      have : d.val = a'.val ∨ d.val = b'.val := by rcases this with rfl | rfl <;> simp
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> omega
    have rr : (rhoB n a) = rhoB n b + 1 := by
      simp only [rhoB]
      have : ((b.val : ℕ) : ℂ) = (a.val : ℂ) + 1 := by rw [← hab]; push_cast; rfl
      rw [this]; ring
    refine fourier_vanishing_of_rotation_type (e₁ := (c.1 : ℕ) + 1 + ε i) (e₂ := ε i) (p := 0) (s := x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2 + rhoB n b) hab ev
      (fun d _ _ => std_one β φ ε d) (fun y hy => ?_) (fun y hy => ?_) (fun h k hk => ?_)
    · rw [s1, realCharacter_mul_norm_cpow hy]; congr 1; rw [rr]; simp; ring
    · rw [s2, realCharacter_mul_norm_cpow hy]; simp
    · obtain ⟨P, Q, hPQ⟩ := p5 i a b _ h lt hq hi.symm
      let C := ∏ j ∈ Finset.univ.erase i, Φ j k
      refine ⟨P k * C, Q k * C, fun θ => ?_⟩
      rw [ek _ (mul_mem (em_K h θ) hk)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hPQ]
      have : ∏ j ∈ Finset.univ.erase i, Φ j (em h (rG θ) * k) = C := Finset.prod_congr rfl fun j hj => p4 j _ _ fun d hd y => by
        have : j ≠ i := (Finset.mem_erase.1 hj).1
        refine rows_c h θ k (fun z => this ?_) (fun z => this ?_) y
        · rw [← hd, z]
        · rw [← hd, z, ← q1]
      rw [this]; ring
  · have := ek 1 (one_mem _)
    rw [e] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => p2 i) this.symm
end ArchimedeanWeilGroup.StandardModuleNonzero
end
