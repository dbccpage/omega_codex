import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.CharacterCombinations

noncomputable section

namespace PadicSections
namespace G
namespace MarkedDualCharacters

open B GenusZeroPrimeToP HR

theorem exists_dual_characters_unit_on_last :
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ) (a : Fin n → Option k'), l.Prime → (l : k') ≠ 0 →
    ∀ hn : 3 ≤ n, HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a, PuncturedLineFrobeniusOrbits.AreInertiaGenerators l a x →
    ∀ c : ℕ, 1 ≤ c →
      (∃ δ : Fin (n - 1) → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))), (∀ i, Continuous (δ i)) ∧
        (∀ i m : Fin (n - 1), δ i (x (Fin.castLE (Nat.sub_le n 1) m)) =
          Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ c)) else 0)) ∧
        ∀ i, IsUnit (Multiplicative.toAdd (δ i (x ⟨n - 1, by omega⟩)))) ∧
      ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)), Continuous χ → Continuous χ' →
        (∀ m : Fin (n - 1), χ (x (Fin.castLE (Nat.sub_le n 1) m)) = χ' (x (Fin.castLE (Nat.sub_le n 1) m))) →
        χ = χ' := by
  intro k' _ _ l n a hl hlk hn hP x hx c hc
  obtain ⟨⟨δ, hδc, hδv⟩, huniq⟩ := PuncturedLineFrobeniusOrbits.inertiaGeneratorsAbelianization_holds k' l n a hl hlk hn hP x hx c hc
  let two : Fin n := ⟨2, by omega⟩
  have hw : ∀ j : Fin n, j.1 ≠ 2 → IsUnit (Multiplicative.toAdd (δ j (x two))) := fun j hj =>
    isUnit_character_marked_two k' l n a hl hlk hn hP x hx c hc (δ j) (hδc j) j hj (fun m hm => hδv j m hj hm)
  have hag' : ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)),
      (∀ m : Fin (n - 1), χ (x (Fin.castLE (Nat.sub_le n 1) m)) = χ' (x (Fin.castLE (Nat.sub_le n 1) m))) →
      ∀ m : Fin n, m.1 < n - 1 → χ (x m) = χ' (x m) := by
    intro χ χ' hag m hm
    have := hag ⟨m.1, hm⟩
    rwa [show Fin.castLE (Nat.sub_le n 1) ⟨m.1, hm⟩ = m from Fin.ext rfl] at this
  have hcast : ∀ i m : Fin (n - 1), (Fin.castLE (Nat.sub_le n 1) i = Fin.castLE (Nat.sub_le n 1) m) ↔ i = m :=
    fun i m => (Fin.castLE_injective _).eq_iff
  rcases Nat.lt_or_ge n 4 with h3 | h4
  ·
    have hL2 : (⟨n - 1, by omega⟩ : Fin n) = two := Fin.ext (by simp [two]; omega)
    refine ⟨⟨fun i => δ (Fin.castLE (Nat.sub_le n 1) i), fun i => hδc _, ?_, ?_⟩, ?_⟩
    · intro i m
      have hi : (Fin.castLE (Nat.sub_le n 1) i).1 ≠ 2 := by
        have := i.2; simp only [Fin.val_castLE]; omega
      have hm : (Fin.castLE (Nat.sub_le n 1) m).1 ≠ 2 := by
        have := m.2; simp only [Fin.val_castLE]; omega
      rw [hδv _ _ hi hm]
      simp only [hcast]
    · intro i
      rw [hL2]
      apply hw
      have := i.2; simp only [Fin.val_castLE]; omega
    · intro χ χ' hχ hχ' hag
      apply huniq χ χ' hχ hχ'
      intro m hm
      exact hag' χ χ' hag m (by have := m.2; omega)
  · let L : Fin n := ⟨n - 1, by omega⟩
    have hL : L.1 ≠ 2 := by show n - 1 ≠ 2; omega
    have hwL := hw L hL
    have hLL : Multiplicative.toAdd (δ L (x L)) = 1 := by rw [hδv L L hL hL]; simp
    have hLm : ∀ m : Fin n, m.1 ≠ 2 → m.1 < n - 1 → Multiplicative.toAdd (δ L (x m)) = 0 := by
      intro m hm hm'
      have : L ≠ m := fun h => by rw [← h] at hm'; exact lt_irrefl _ hm'
      rw [hδv L m hL hm]; simp [this]
    have hinv : (Multiplicative.toAdd (δ L (x two)))⁻¹ * Multiplicative.toAdd (δ L (x two)) = 1 :=
      ZMod.inv_mul_of_unit _ hwL
    let δ' : Fin (n - 1) → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))) := fun i =>
      if (Fin.castLE (Nat.sub_le n 1) i).1 = 2 then
        charLinearCombination 0 (Multiplicative.toAdd (δ L (x two)))⁻¹ (δ L) (δ L)
      else charLinearCombination 1 (-(Multiplicative.toAdd (δ (Fin.castLE (Nat.sub_le n 1) i) (x two)) *
          (Multiplicative.toAdd (δ L (x two)))⁻¹)) (δ (Fin.castLE (Nat.sub_le n 1) i)) (δ L)
    refine ⟨⟨δ', fun i => ?_, fun i m => ?_, fun i => ?_⟩, ?_⟩
    · simp only [δ']
      split_ifs
      · exact charLinearCombination_cont _ _ _ _ (hδc L) (hδc L)
      · exact charLinearCombination_cont _ _ _ _ (hδc _) (hδc L)
    · have hMlt : (Fin.castLE (Nat.sub_le n 1) m).1 < n - 1 := by
        simp only [Fin.val_castLE]; exact m.2
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      by_cases hI2 : (Fin.castLE (Nat.sub_le n 1) i).1 = 2 <;>
        by_cases hM2 : (Fin.castLE (Nat.sub_le n 1) m).1 = 2
      · have hMt : Fin.castLE (Nat.sub_le n 1) m = two := Fin.ext hM2
        have him : i = m := (hcast i m).mp (Fin.ext (hI2.trans hM2.symm))
        simp only [δ', if_pos hI2]
        rw [charLinearCombination_apply, hMt, if_pos him, zero_mul, zero_add]
        exact hinv
      · have him : i ≠ m := fun h => hM2 (h ▸ hI2)
        simp only [δ', if_pos hI2, charLinearCombination_apply, hLm _ hM2 hMlt, him, if_false, mul_zero,
          add_zero]
      · have hMt : Fin.castLE (Nat.sub_le n 1) m = two := Fin.ext hM2
        have him : i ≠ m := fun h => hI2 (h ▸ hM2)
        simp only [δ', if_neg hI2, charLinearCombination_apply, hMt, him, if_false, one_mul]
        rw [neg_mul, mul_assoc, hinv, mul_one, add_neg_cancel]
      · simp only [δ', if_neg hI2, charLinearCombination_apply, hLm _ hM2 hMlt, hδv _ _ hI2 hM2, toAdd_ofAdd,
          hcast, one_mul, mul_zero, add_zero]
    · have hIlt : (Fin.castLE (Nat.sub_le n 1) i).1 < n - 1 := by
        simp only [Fin.val_castLE]; exact i.2
      show IsUnit (Multiplicative.toAdd (δ' i (x L)))
      by_cases hI2 : (Fin.castLE (Nat.sub_le n 1) i).1 = 2
      · simp only [δ', if_pos hI2, charLinearCombination_apply, hLL, zero_mul, mul_one, zero_add]
        exact IsUnit.of_mul_eq_one _ hinv
      · have hIL : Fin.castLE (Nat.sub_le n 1) i ≠ L := fun h => by
          have := congrArg Fin.val h; rw [this] at hIlt; exact lt_irrefl _ hIlt
        simp only [δ', if_neg hI2, charLinearCombination_apply, hLL, hδv _ L hI2 hL, toAdd_ofAdd, hIL,
          if_false, mul_zero, zero_add, mul_one]
        exact ((hw _ hI2).mul (IsUnit.of_mul_eq_one _ hinv)).neg
    · intro χ χ' hχ hχ' hag
      have hA := hag' χ χ' hag
      have hmL : ∀ m : Fin n, m ≠ L → m.1 < n - 1 := fun m h => by
        have h1 : m.1 ≠ n - 1 := fun h' => h (Fin.ext h')
        have := m.2; omega
      obtain ⟨d, hd⟩ : ∃ d, d = Multiplicative.toAdd (χ (x L)) - Multiplicative.toAdd (χ' (x L)) :=
        ⟨_, rfl⟩
      have hEq : χ = charLinearCombination 1 d χ' (δ L) := by
        apply huniq _ _ hχ (charLinearCombination_cont _ _ _ _ hχ' (hδc L))
        intro m hm
        apply Multiplicative.toAdd.injective
        rw [charLinearCombination_apply]
        by_cases hmL' : m = L
        · rw [hmL', hLL, hd]; ring
        · rw [hLm m hm (hmL m hmL'), hA m (hmL m hmL')]; ring
      have h2 := congrArg (fun f : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)) =>
        Multiplicative.toAdd (f (x two))) hEq
      have h2lt : two.1 < n - 1 := by show 2 < n - 1; omega
      simp only [charLinearCombination_apply, hA two h2lt, one_mul] at h2
      have hd0 : d = 0 := by
        have h3 : d * Multiplicative.toAdd (δ L (x two)) = 0 := by
          have := congrArg (fun t => t - Multiplicative.toAdd (χ' (x two))) h2
          simp only [sub_self, add_sub_cancel_left] at this
          exact this.symm
        exact hwL.mul_left_eq_zero.mp h3
      apply huniq χ χ' hχ hχ'
      intro m hm
      by_cases hmL' : m = L
      · rw [hmL']
        apply Multiplicative.toAdd.injective
        rw [hd0] at hd
        exact sub_eq_zero.mp hd.symm
      · exact hA m (hmL m hmL')

end MarkedDualCharacters
end G
end PadicSections
