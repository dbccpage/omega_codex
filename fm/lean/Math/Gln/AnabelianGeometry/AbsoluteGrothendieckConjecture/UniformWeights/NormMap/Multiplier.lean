import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.QuotientForms

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nr_unit (hp : p ≠ 2) {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (X : Module.End ℤ_[p] M)
    (B : LinearMap.BilinForm ℤ_[p] M) (y : ℤ_[p]) (h : ∀ u v, B (X u) (X v) = y * B u v)
    (hXp : X ^ p = 1) {u0 v0 : M} (h1 : B u0 v0 = 1) : ∀ u v, B (X u) (X v) = B u v := by
  have hk : ∀ k : ℕ, ∀ u v, B ((X ^ k) u) ((X ^ k) v) = y ^ k * B u v := by
    intro k
    induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
      ring
  have := hk p u0 v0
  rw [hXp, Module.End.one_apply, Module.End.one_apply, h1, mul_one] at this
  have hy := nr_root p hp this.symm
  intro u v
  rw [h, hy, one_mul]

theorem om_pullback_eq_mul {F Γ : Type} [Group F] [TopologicalSpace F] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    {W : Subgroup F} (ρ : W →* Γ) {g g₂ : ℕ} {a₂ b₂ : Fin g₂ → (⊤ : Subgroup Γ)}
    (hS₂ : SurfSys p ⊤ g₂ a₂ b₂) (E : Fin (g + g) → W)
    (hP : ρ (List.ofFn fun i => E (Fin.castAdd g i) * E (Fin.natAdd g i) * (E (Fin.castAdd g i))⁻¹ *
      (E (Fin.natAdd g i))⁻¹).prod = 1) :
    ∃ δ : ℤ_[p], ∀ m m' : Γ → ℤ_[p], IsHom p ⊤ m → IsHom p ⊤ m' →
      om p (fun i => E (Fin.castAdd g i)) (fun i => E (Fin.natAdd g i)) (nr_up p ρ m) (nr_up p ρ m') =
        δ * om p a₂ b₂ m m' := by
  let φ := (nr_top Γ).comp ρ
  have hrel : (List.ofFn fun i => φ (E (Fin.castAdd g i)) * φ (E (Fin.natAdd g i)) *
      (φ (E (Fin.castAdd g i)))⁻¹ * (φ (E (Fin.natAdd g i)))⁻¹).prod = 1 := by
    rw [nr_rel_map]
    exact Subtype.ext hP
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Γ ⊤ g₂ g a₂ b₂ (fun i => φ (E (Fin.castAdd g i)))
    (fun i => φ (E (Fin.natAdd g i))) hS₂ hrel
  refine ⟨δ, fun m m' hm hm' => ?_⟩
  rw [← hδ m m' hm hm']
  exact om_congr_of_generators p (fun i => nr_up_apply p ρ m _) (fun i => nr_up_apply p ρ m _)
    (fun i => nr_up_apply p ρ m' _) (fun i => nr_up_apply p ρ m' _)

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
