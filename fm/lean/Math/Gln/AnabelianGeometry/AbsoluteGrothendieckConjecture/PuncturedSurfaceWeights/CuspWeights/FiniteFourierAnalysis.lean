import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.UniformLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eq_zero_of_add_neg_eq_zero_of_sum_nat {A K : Type} [AddCommGroup A] [Finite A] [Field K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : Fin n → A → K) (h0 : ∀ c, Φ c 0 = 0)
    (h1 : ∀ t : Fin n → A, ∑ c, t c = 0 → ∃ N : ℕ, ∑ c, Φ c (t c) = N)
    (h2 : ∀ c c', c ≠ c' → ∀ s, Φ c s + Φ c' (-s) = 0) : ∀ c s, Φ c s = 0 := by
  classical
  set c0 : Fin n := ⟨0, by omega⟩ with hc0
  set c1 : Fin n := ⟨1, by omega⟩ with hc1
  set c2 : Fin n := ⟨2, by omega⟩ with hc2
  have h01 : c0 ≠ c1 := by simp [hc0, hc1]
  have h02 : c0 ≠ c2 := by simp [hc0, hc2]
  have h12 : c1 ≠ c2 := by simp [hc1, hc2]
  have hsame : ∀ c s, Φ c s = Φ c0 s := by
    intro c s
    by_cases hc : c = c0
    · rw [hc]
    by_cases hc' : c = c1
    · have a := h2 c c2 (by rw [hc']; exact h12) s
      have b := h2 c0 c2 h02 s
      linear_combination a - b
    · have a := h2 c c1 hc' s
      have b := h2 c0 c1 h01 s
      linear_combination a - b
  have hodd : ∀ s, Φ c0 (-s) = - Φ c0 s := fun s => by
    have a := h2 c0 c1 h01 s
    rw [hsame c1] at a
    linear_combination a
  have h3 : ∀ s s', ∃ N : ℕ, Φ c0 s + Φ c0 s' - Φ c0 (s + s') = N := by
    intro s s'
    obtain ⟨N, hN⟩ := h1 (Pi.single c0 s + Pi.single c1 s' + Pi.single c2 (-(s + s'))) (by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
      abel)
    refine ⟨N, ?_⟩
    rw [← hN, ← Finset.sum_subset (Finset.subset_univ {c0, c1, c2}) (by
      intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hc.1, hc.2.1, hc.2.2, h0]),
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
      Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h02.symm,
      Pi.single_eq_of_ne h12.symm, add_zero, zero_add]
    rw [hsame c1, hsame c2, hodd]
    ring
  have hadd : ∀ s s', Φ c0 (s + s') = Φ c0 s + Φ c0 s' := by
    intro s s'
    obtain ⟨N, hN⟩ := h3 s s'
    obtain ⟨N', hN'⟩ := h3 (-s) (-s')
    rw [← neg_add, hodd, hodd, hodd] at hN'
    have : ((N + N' : ℕ) : K) = 0 := by push_cast; linear_combination - hN - hN'
    have hz : N = 0 := by
      have := Nat.cast_eq_zero.1 this
      omega
    rw [hz, Nat.cast_zero] at hN
    linear_combination - hN
  have hns : ∀ (j : ℕ) s, Φ c0 (j • s) = j * Φ c0 s := by
    intro j s
    induction j with
    | zero => simp [h0]
    | succ j ih => rw [succ_nsmul, hadd, ih]; push_cast; ring
  intro c s
  have := hns (Nat.card A) s
  rw [card_nsmul_eq_zero', h0] at this
  rw [hsame]
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')

def levelAddChar (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p]) (s : ZMod (p ^ m)) :
    LocallyConstant ℤ_[p] ℂ_[p] :=
  ⟨fun a => χ (s * PadicInt.toZModPow m a),
    ((IsLocallyConstant.iff_continuous _).2 (AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound.toZMod_cont m)).comp
      fun b => χ (s * b)⟩

theorem levelAddChar_apply (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p]) (s : ZMod (p ^ m)) (a : ℤ_[p]) :
    levelAddChar p m χ s a = χ (s * PadicInt.toZModPow m a) := rfl

theorem exists_isPrimitive_addChar_zmod_pow (m : ℕ) : ∃ χ : AddChar (ZMod (p ^ m)) ℂ_[p], χ.IsPrimitive := by
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) m
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root (p ^ m) hζ⟩

theorem fourier_distribution_eq_zero_of_level (m : ℕ) (χ : AddChar (ZMod (p ^ m)) ℂ_[p]) (hχ : χ.IsPrimitive)
    (κ : Dist p ℤ_[p]) (hκ : ∀ s, κ (levelAddChar p m χ s) = 0) (h : LocallyConstant ℤ_[p] ℂ_[p])
    (hh : ∀ a b, PadicInt.toZModPow m a = PadicInt.toZModPow m b → h a = h b) : κ h = 0 := by
  classical
  have hN : (Fintype.card (ZMod (p ^ m)) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : h = ∑ b : ZMod (p ^ m), ∑ s : ZMod (p ^ m),
      (h (b.val : ℤ_[p]) * (Fintype.card (ZMod (p ^ m)) : ℂ_[p])⁻¹ * χ (s * (-b))) •
        levelAddChar p m χ s := by
    ext a
    have hev : ∀ (I : Finset (ZMod (p ^ m))) (f : ZMod (p ^ m) → LocallyConstant ℤ_[p] ℂ_[p]),
        (∑ i ∈ I, f i) a = ∑ i ∈ I, f i a := fun I f =>
      map_sum (LocallyConstant.evalₗ ℂ_[p] a) f I
    simp only [hev, LocallyConstant.smul_apply, smul_eq_mul, levelAddChar_apply]
    have h1 : ∀ b : ZMod (p ^ m), ∑ s : ZMod (p ^ m),
        h (b.val : ℤ_[p]) * (Fintype.card (ZMod (p ^ m)) : ℂ_[p])⁻¹ * χ (s * (-b)) *
          χ (s * PadicInt.toZModPow m a) =
        if b = PadicInt.toZModPow m a then h (b.val : ℤ_[p]) else 0 := by
      intro b
      simp only [mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
      rw [← Finset.mul_sum, ← Finset.mul_sum, AddChar.sum_mulShift _ hχ]
      by_cases hb : b = PadicInt.toZModPow m a
      · rw [if_pos (by rw [hb, neg_add_cancel]), if_pos hb, inv_mul_cancel₀ hN, mul_one]
      · rw [if_neg (fun h' => hb (neg_add_eq_zero.1 h')), if_neg hb]
        simp
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_ite_eq' , if_pos (Finset.mem_univ _)]
    apply hh
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [e]
  simp only [map_sum, map_smul, hκ, smul_zero, Finset.sum_const_zero]

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
