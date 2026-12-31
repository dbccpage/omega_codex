import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Pr
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : ℕ}

def coordinateProductCombination {K : Type} [CommRing K] (y : List (Fin R) → K) : List (Fin R) → List (Fin R) → K
  | [], u => y u
  | [a], [] => y [a]
  | [a], [b] => y [a, b] + y [b, a] + if a = b then y [a] else 0
  | [a], [b, c] => y [a, b, c] + y [b, a, c] + y [b, c, a] + (if a = b then y [b, c] else 0) +
      if a = c then y [b, c] else 0
  | _, _ => 0

theorem magnus_mul_eq_coordinateProductCombination {F : Type} [Group F] [TopologicalSpace F] {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ)
    (hd : Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F)) (v : F) :
    (∀ a b, μ v [a] * μ v [b] = coordinateProductCombination (μ v) [a] [b]) ∧
      ∀ a b c, μ v [a] * μ v [b, c] = coordinateProductCombination (μ v) [a] [b, c] := by
  have m1 : ∀ x y a, μ (x * y) [a] = μ x [a] + μ y [a] := fun x y a => by
    simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]
  have m2 : ∀ x y a b, μ (x * y) [a, b] = μ x [a, b] + μ x [a] * μ y [b] + μ y [a, b] :=
    fun x y a b => by
      simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1]; ring
  have m3 : ∀ x y a b c, μ (x * y) [a, b, c] =
      μ x [a, b, c] + μ x [a, b] * μ y [c] + μ x [a] * μ y [b, c] + μ y [a, b, c] :=
    fun x y a b c => by
      simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1]; ring
  have o1 : ∀ a, μ 1 [a] = 0 := fun a => by
    have := m1 1 1 a; rw [one_mul] at this; linear_combination -this
  have o2 : ∀ a b, μ 1 [a, b] = 0 := fun a b => by
    have := m2 1 1 a b; rw [one_mul, o1] at this; linear_combination -this
  have o3 : ∀ a b c, μ 1 [a, b, c] = 0 := fun a b c => by
    have := m3 1 1 a b c; rw [one_mul, o1, o1] at this; linear_combination -this
  let S : Set F := {v | (∀ a b, μ v [a] * μ v [b] = coordinateProductCombination (μ v) [a] [b]) ∧
      ∀ a b c, μ v [a] * μ v [b, c] = coordinateProductCombination (μ v) [a] [b, c]}
  have hc := hμ.1
  have hS : IsClosed S := by
    simp only [S, Set.setOf_and, Set.setOf_forall, coordinateProductCombination]
    refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq ?_ ?_)
      (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c => isClosed_eq ?_ ?_)
    · fun_prop
    · split_ifs <;> fun_prop
    · fun_prop
    · split_ifs <;> fun_prop
  have hsub : ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F) ⊆ S := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨fun a b => ?_, fun a b c => ?_⟩
      · by_cases ha : a = i <;> by_cases hb : b = i <;>
          simp [coordinateProductCombination, hμ.2.2.2, wordSeriesOnePlusX, ha, hb, @eq_comm _ i]
      · simp [coordinateProductCombination, hμ.2.2.2, wordSeriesOnePlusX]
    | one => exact ⟨fun a b => by simp [coordinateProductCombination, o1, o2], fun a b c => by simp [coordinateProductCombination, o1, o2, o3]⟩
    | mul x y _ _ hx hy =>
      refine ⟨fun a b => ?_, fun a b c => ?_⟩
      · have h1 := hx.1 a b
        have h2 := hy.1 a b
        simp only [coordinateProductCombination, m1, m2] at h1 h2 ⊢
        split_ifs at * <;> linear_combination h1 + h2
      · have h1 := hx.2 a b c
        have h2 := hy.2 a b c
        have h3 := hx.1 a b
        have h4 := hy.1 a c
        simp only [coordinateProductCombination, m1, m2, m3] at h1 h2 h3 h4 ⊢
        by_cases e1 : a = b <;> by_cases e2 : a = c
        · subst e1; subst e2
          simp only [if_true] at *
          linear_combination h1 + h2 + μ y [a] * h3 + μ x [a] * h4
        · subst e1
          simp only [if_true, if_neg e2] at *
          linear_combination h1 + h2 + μ y [c] * h3 + μ x [a] * h4
        · subst e2
          simp only [if_true, if_neg e1] at *
          linear_combination h1 + h2 + μ y [a] * h3 + μ x [b] * h4
        · simp only [if_neg e1, if_neg e2] at *
          linear_combination h1 + h2 + μ y [c] * h3 + μ x [b] * h4
  exact (hS.closure_subset_iff.2 hsub) (hd v)

def coordinateProductMatrix (p : ℕ) [Fact p.Prime] (q : W0 R 1 × W0 R 2) (s : W0 R 4) : ℤ_[p] :=
  coordinateProductCombination (fun w => if w = s.1 then 1 else 0) q.1.1 q.2.1

theorem sum_ite_word_eq_ext0 {K : Type} [CommRing K] (y : W0 R 4 → K) (w : List (Fin R)) (h : w.length ≤ 4) :
    ∑ s : W0 R 4, (if w = s.1 then y s else 0) = wordExtendByZero₂ y w := by
  rw [Finset.sum_eq_single ⟨w, h⟩, if_pos rfl, wordExtendByZero_of_length_le]
  · intro s _ hs
    exact if_neg fun e => hs (Subtype.ext e.symm)
  · simp

theorem sum_coordinateProductMatrix_mul {K : Type} [CommRing K] (ι : ℤ_[p] →+* K) (y : W0 R 4 → K) (q : W0 R 1 × W0 R 2) :
    ∑ s, ι (coordinateProductMatrix p q s) * y s = coordinateProductCombination (wordExtendByZero₂ y) q.1.1 q.2.1 := by
  obtain ⟨⟨_ | ⟨a, _ | ⟨a', t⟩⟩, h⟩, ⟨u, hu⟩⟩ := q
  · simp only [coordinateProductMatrix, coordinateProductCombination, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul]
    exact sum_ite_word_eq_ext0 y u (by omega)
  · rcases u with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
    · simp only [coordinateProductMatrix, coordinateProductCombination, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul]
      exact sum_ite_word_eq_ext0 y _ (by simp)
    · simp only [coordinateProductMatrix, coordinateProductCombination, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul, map_add,
        add_mul, Finset.sum_add_distrib]
      rw [sum_ite_word_eq_ext0 y _ (by simp), sum_ite_word_eq_ext0 y _ (by simp)]
      split_ifs
      · rw [sum_ite_word_eq_ext0 y _ (by simp)]
      · simp
    · simp only [coordinateProductMatrix, coordinateProductCombination, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul, map_add,
        add_mul, Finset.sum_add_distrib]
      rw [sum_ite_word_eq_ext0 y _ (by simp), sum_ite_word_eq_ext0 y _ (by simp), sum_ite_word_eq_ext0 y _ (by simp)]
      split_ifs <;> simp [sum_ite_word_eq_ext0 y [b, c] (by simp)]
    · simp at hu
  · simp at h

theorem M_mu {F : Type} [Group F] [TopologicalSpace F] {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ)
    (hd : Dense ((Submonoid.closure (Set.range fun i => (b i : F)) : Submonoid F) : Set F)) (v : F)
    (q : W0 R 1 × W0 R 2) : ∑ s, coordinateProductMatrix p q s * μ v s.1 = μ v q.1.1 * μ v q.2.1 := by
  have h := sum_coordinateProductMatrix_mul (RingHom.id _) (fun s : W0 R 4 => μ v s.1) q
  simp only [RingHom.id_apply] at h
  rw [h]
  clear h
  have hi := magnus_mul_eq_coordinateProductCombination hμ hd v
  obtain ⟨⟨_ | ⟨a, _ | ⟨a', t⟩⟩, h⟩, ⟨u, hu⟩⟩ := q
  · simp only [coordinateProductCombination, hμ.2.1, one_mul]
    exact wordExtendByZero_of_length_le _ _ (by omega)
  · rcases u with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
    · simp [coordinateProductCombination, hμ.2.1, wordExtendByZero₂]
    · rw [hi.1]; simp [coordinateProductCombination, wordExtendByZero₂]
    · rw [hi.2]; simp [coordinateProductCombination, wordExtendByZero₂]
    · simp at hu
  · simp at h

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Pr
