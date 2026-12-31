import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.PolynomialTranslations

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

section
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem iteratedDifference_add : ∀ (gs : List F) (k k' : F → ℤ_[l]), iteratedRightDiff gs (k + k') = iteratedRightDiff gs k + iteratedRightDiff gs k'
  | [], _, _ => rfl
  | g :: gs, k, k' => by simp only [iteratedRightDiff, rightDiff_add]; exact iteratedDifference_add gs _ _

theorem iteratedDifference_sub : ∀ (gs : List F) (k k' : F → ℤ_[l]), iteratedRightDiff gs (k - k') = iteratedRightDiff gs k - iteratedRightDiff gs k'
  | [], _, _ => rfl
  | g :: gs, k, k' => by simp only [iteratedRightDiff, rightDiff_sub]; exact iteratedDifference_sub gs _ _

theorem iteratedDifference_smul (c : ℤ_[l]) : ∀ (gs : List F) (k : F → ℤ_[l]), iteratedRightDiff gs (c • k) = c • iteratedRightDiff gs k
  | [], _ => rfl
  | g :: gs, k => by simp only [iteratedRightDiff, rightDiff_smul]; exact iteratedDifference_smul c gs _

theorem iteratedDifference_zero : ∀ (gs : List F), iteratedRightDiff gs (0 : F → ℤ_[l]) = 0
  | [] => rfl
  | g :: gs => by simp only [iteratedRightDiff, rightDiff_zero]; exact iteratedDifference_zero gs

theorem iteratedDifference_comp (β : F → F) (hm : ∀ a b : F, β (a * b) = β a * β b) :
    ∀ (gs : List F) (k : F → ℤ_[l]), iteratedRightDiff gs (fun y => k (β y)) = fun y => iteratedRightDiff (gs.map β) k (β y)
  | [], _ => rfl
  | g :: gs, k => by
    have e : rightDiff g (fun y => k (β y)) = fun y => rightDiff (β g) k (β y) := by
      funext y; simp only [rightDiff, hm]
    simp only [iteratedRightDiff, List.map_cons, e]; exact iteratedDifference_comp β hm gs _

theorem iteratedDifference_eq_zero_of_pol : ∀ {m : ℕ} {k : F → ℤ_[l]} (gs : List F), Pol l m k → m ≤ gs.length →
    iteratedRightDiff gs k = 0
  | 0, _, gs, h, _ => by rw [pol_zero_iff.1 h]; exact iteratedDifference_zero gs
  | _ + 1, _, [], _, hm => absurd hm (by simp)
  | _ + 1, _, g :: gs, h, hm => by
    simp only [iteratedRightDiff]; exact iteratedDifference_eq_zero_of_pol gs ((pol_succ_iff_rightDiff.1 h).2 g) (by simpa using hm)

theorem pol_iteratedDifference : ∀ {m : ℕ} {k : F → ℤ_[l]} (gs : List F), Pol l (m + gs.length) k →
    Pol l m (iteratedRightDiff gs k)
  | _, _, [], h => h
  | m, k, g :: gs, h => by
    simp only [iteratedRightDiff]
    rw [List.length_cons, ← Nat.add_assoc] at h
    exact pol_iteratedDifference gs ((pol_succ_iff_rightDiff.1 h).2 g)

theorem pol_of_iteratedDifference_eq_zero : ∀ {m : ℕ} {k : F → ℤ_[l]}, Pol l (m + 1) k →
    (∀ gs : List F, gs.length = m → iteratedRightDiff gs k = 0) → Pol l m k
  | 0, _, _, h0 => pol_zero_iff.2 (h0 [] rfl)
  | _ + 1, _, h, h0 => pol_succ_iff_rightDiff.2 ⟨(pol_succ_iff_rightDiff.1 h).1, fun g =>
      pol_of_iteratedDifference_eq_zero ((pol_succ_iff_rightDiff.1 h).2 g) (fun gs hl => h0 (g :: gs) (by simp [hl]))⟩

theorem continuous_iteratedDifference {P : Type} [TopologicalSpace P] : ∀ (gs : List F) (K : P → F → ℤ_[l]),
    Continuous (fun q : P × F => K q.1 q.2) → Continuous (fun q : P × F => iteratedRightDiff gs (K q.1) q.2)
  | [], _, hK => hK
  | g :: gs, K, hK => by
    simp only [iteratedRightDiff]
    refine continuous_iteratedDifference gs (fun p => rightDiff g (K p)) ?_
    simp only [rightDiff]
    exact (hK.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))).sub hK

end
end AbsoluteGrothendieck.GenusZeroProLGluing
