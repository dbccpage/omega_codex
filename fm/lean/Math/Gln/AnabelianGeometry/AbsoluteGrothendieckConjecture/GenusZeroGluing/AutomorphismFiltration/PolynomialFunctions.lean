import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

noncomputable section
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def rightDiff (g : F) (k : F → ℤ_[l]) : F → ℤ_[l] := fun y => k (y * g) - k y

def iteratedRightDiff : List F → (F → ℤ_[l]) → F → ℤ_[l]
  | [], k => k
  | g :: gs, k => iteratedRightDiff gs (rightDiff g k)

theorem pol_succ_iff_rightDiff {m : ℕ} {f : F → ℤ_[l]} :
    Pol l (m + 1) f ↔ Continuous f ∧ ∀ g : F, Pol l m (rightDiff g f) := Iff.rfl

theorem pol_zero_iff {f : F → ℤ_[l]} : Pol l 0 f ↔ f = 0 := Iff.rfl

theorem rightDiff_add (g : F) (k k' : F → ℤ_[l]) : rightDiff g (k + k') = rightDiff g k + rightDiff g k' := by
  funext y; simp only [rightDiff, Pi.add_apply]; ring

theorem rightDiff_sub (g : F) (k k' : F → ℤ_[l]) : rightDiff g (k - k') = rightDiff g k - rightDiff g k' := by
  funext y; simp only [rightDiff, Pi.sub_apply]; ring

theorem rightDiff_smul (g : F) (c : ℤ_[l]) (k : F → ℤ_[l]) : rightDiff g (c • k) = c • rightDiff g k := by
  funext y; simp only [rightDiff, Pi.smul_apply, smul_eq_mul]; ring

theorem rightDiff_zero (g : F) : rightDiff g (0 : F → ℤ_[l]) = 0 := by
  funext y; simp [rightDiff]

theorem polynomialFun_zero (m : ℕ) : Pol l m (0 : F → ℤ_[l]) := by
  induction m with
  | zero => exact pol_zero_iff.2 rfl
  | succ m ih => exact pol_succ_iff_rightDiff.2 ⟨continuous_const, fun g => by rw [rightDiff_zero]; exact ih⟩

theorem polynomialFun_add : ∀ {m : ℕ} {f f' : F → ℤ_[l]}, Pol l m f → Pol l m f' → Pol l m (f + f')
  | 0, _, _, h, h' => pol_zero_iff.2 (by rw [pol_zero_iff.1 h, pol_zero_iff.1 h', add_zero])
  | _ + 1, _, _, h, h' => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1.add (pol_succ_iff_rightDiff.1 h').1, fun g => by
      rw [rightDiff_add]; exact polynomialFun_add ((pol_succ_iff_rightDiff.1 h).2 g) ((pol_succ_iff_rightDiff.1 h').2 g)⟩

theorem polynomialFun_sub : ∀ {m : ℕ} {f f' : F → ℤ_[l]}, Pol l m f → Pol l m f' → Pol l m (f - f')
  | 0, _, _, h, h' => pol_zero_iff.2 (by rw [pol_zero_iff.1 h, pol_zero_iff.1 h', sub_zero])
  | _ + 1, _, _, h, h' => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1.sub (pol_succ_iff_rightDiff.1 h').1, fun g => by
      rw [rightDiff_sub]; exact polynomialFun_sub ((pol_succ_iff_rightDiff.1 h).2 g) ((pol_succ_iff_rightDiff.1 h').2 g)⟩

theorem polynomialFun_smul (c : ℤ_[l]) : ∀ {m : ℕ} {f : F → ℤ_[l]}, Pol l m f → Pol l m (c • f)
  | 0, _, h => pol_zero_iff.2 (by rw [pol_zero_iff.1 h, smul_zero])
  | _ + 1, _, h => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1.const_smul c, fun g => by
      rw [rightDiff_smul]; exact polynomialFun_smul c ((pol_succ_iff_rightDiff.1 h).2 g)⟩

theorem polynomialFun_succ_of : ∀ {m : ℕ} {f : F → ℤ_[l]}, Pol l m f → Pol l (m + 1) f
  | 0, _, h => by rw [pol_zero_iff.1 h]; exact polynomialFun_zero 1
  | _ + 1, _, h => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1, fun g => polynomialFun_succ_of ((pol_succ_iff_rightDiff.1 h).2 g)⟩

theorem polynomialFun_of_le {m n : ℕ} (hmn : m ≤ n) {f : F → ℤ_[l]} (h : Pol l m f) : Pol l n f := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact polynomialFun_succ_of ih

end
end AbsoluteGrothendieck.GenusZeroProLGluing
