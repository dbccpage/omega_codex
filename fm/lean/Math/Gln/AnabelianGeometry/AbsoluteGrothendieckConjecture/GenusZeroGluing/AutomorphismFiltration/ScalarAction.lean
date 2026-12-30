import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.IteratedDifferences

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

section
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem iteratedDifference_scalar_action (β : MulAut F) (u : ℤ_[l]) (hs : ActsByScalarOnHoms l β u) :
    ∀ (p : ℕ) (k : F → ℤ_[l]) (gs : List F), Pol l (p + 1) k → gs.length = p →
      iteratedRightDiff (gs.map β) k 1 = u ^ p * iteratedRightDiff gs k 1
  | 0, _, [], _, _ => by simp [iteratedRightDiff]
  | 0, _, _ :: _, _, hl => absurd hl (by simp)
  | _ + 1, _, [], _, hl => absurd hl (by simp)
  | p + 1, k, g :: gs, h, hl => by
    have hl' : gs.length = p := by simpa using hl
    have hk1 : Pol l (p + 1) (rightDiff (β g) k) := (pol_succ_iff_rightDiff.1 h).2 _
    simp only [List.map_cons, iteratedRightDiff]
    rw [iteratedDifference_scalar_action β u hs p _ gs hk1 hl']
    have hc : Continuous k := (pol_succ_iff_rightDiff.1 h).1
    have hom : IsHom l ⊤ (fun a => iteratedRightDiff gs (rightDiff a k) 1) := by
      refine ⟨?_, fun a _ b _ => ?_⟩
      · have := continuous_iteratedDifference gs (fun a => rightDiff a k) (by
          simp only [rightDiff]
          exact (hc.comp (continuous_snd.mul continuous_fst)).sub (hc.comp continuous_snd))
        exact (this.comp (continuous_id.prodMk continuous_const)).continuousOn
      · have e : rightDiff (a * b) k = rightDiff a k + rightDiff b k + rightDiff a (rightDiff b k) := by
          funext y; simp only [rightDiff, Pi.add_apply, mul_assoc]; ring
        have hv : iteratedRightDiff gs (rightDiff a (rightDiff b k)) = 0 :=
          iteratedDifference_eq_zero_of_pol (b :: a :: gs) h (by simp [hl'])
        show iteratedRightDiff gs (rightDiff (a * b) k) 1 = iteratedRightDiff gs (rightDiff a k) 1 + iteratedRightDiff gs (rightDiff b k) 1
        rw [e, iteratedDifference_add, iteratedDifference_add, hv]
        simp
    have := hs _ hom g
    rw [this]; ring

theorem pol_comp_sub_pow_smul (β : MulAut F) (hc : Continuous β) (u : ℤ_[l]) (hs : ActsByScalarOnHoms l β u) {m : ℕ}
    {f : F → ℤ_[l]} (h : Pol l (m + 1) f) : Pol l m ((fun y => f (β y)) - u ^ m • f) := by
  have hb : ∀ a b : F, β (a * b) = β a * β b := fun a b => map_mul β a b
  refine pol_of_iteratedDifference_eq_zero (polynomialFun_sub (polynomialFun_comp_hom β hb hc h) (polynomialFun_smul _ h)) (fun gs hl => ?_)
  rw [iteratedDifference_sub, iteratedDifference_smul, iteratedDifference_comp β hb]
  funext y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h1 : Pol l 1 (iteratedRightDiff gs f) := pol_iteratedDifference gs (by rw [hl, Nat.add_comm]; exact h)
  have h2 : Pol l 1 (iteratedRightDiff (gs.map β) f) :=
    pol_iteratedDifference _ (by rw [List.length_map, hl, Nat.add_comm]; exact h)
  rw [eq_apply_one_of_pol_one h1 y, eq_apply_one_of_pol_one h2 (β y), iteratedDifference_scalar_action β u hs m f gs h hl, sub_self]

end
end AbsoluteGrothendieck.GenusZeroProLGluing
