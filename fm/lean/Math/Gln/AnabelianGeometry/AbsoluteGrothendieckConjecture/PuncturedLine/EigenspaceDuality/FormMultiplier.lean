import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g m : ℕ}
  {α β : Fin g → F} {x : Fin (m + 1) → F}

theorem heisenberg_form_map_eq_mul_of_permutes_cusps (hM : MarkSys p α β x) {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l)
    (hl' : IsHom p ⊤ l') (h0 : ∀ c : Fin m, l (x c.succ) = 0) (h0' : ∀ c : Fin m, l' (x c.succ) = 0)
    (e : Fin (m + 1) → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (T : F →* F) (χ : ℤ_[p]) (τ : Equiv.Perm (Fin (m + 1)))
    (hTx : ∀ c, ∃ s, T (x c) = s * e (τ c) (Multiplicative.ofAdd χ) * s⁻¹) :
    ∑ j, (l (T (α j)) * l' (T (β j)) - l (T (β j)) * l' (T (α j))) =
      χ * ∑ j, (l (α j) * l' (β j) - l (β j) * l' (α j)) := by
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have hG := iso0_mmgen p hM
  let aa : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (α j)), PadicInt.toZModPow k (l' (α j)), 0⟩
  let bb : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (β j)), PadicInt.toZModPow k (l' (β j)), 0⟩
  let C' : ZMod (p ^ k) := ∑ j, ((aa j).a * (bb j).b - (bb j).a * (aa j).b)
  let z : Fin (m + 1) → ZMod (p ^ k) := Fin.cons (α := fun _ => ZMod (p ^ k)) (-C') (fun _ => 0)
  have hzs : ∑ c, z c = -C' := by
    rw [Fin.sum_univ_succ]
    simp [z]
  obtain ⟨Θ, ⟨hΘl, hΘa, hΘb, hΘx⟩, -⟩ := hM.2.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k) aa bb
    (fun c => ⟨0, 0, z c⟩) (by
      simp only [rel, heisenbergZModPow_commutator]
      rw [heisenbergZModPow_prod_central, heisenbergZModPow_prod_central, hzs]
      ext <;> simp [C'])
  have hA : ∀ u, (Θ u).a = PadicInt.toZModPow k (l u) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowFst p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowFst p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl k) (fun j => by
        rcases j with (j | j) | c
        · show Multiplicative.ofAdd (Θ (α j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (α j)))
          rw [hΘa j]
        · show Multiplicative.ofAdd (Θ (β j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (β j)))
          rw [hΘb j]
        · show Multiplicative.ofAdd (Θ (x c.succ)).a =
            Multiplicative.ofAdd (PadicInt.toZModPow k (l (x c.succ)))
          rw [hΘx, h0, RingHom.map_zero])
    intro u
    have h1 := DFunLike.congr_fun this ⟨u, Subgroup.mem_top u⟩
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ u, (Θ u).b = PadicInt.toZModPow k (l' u) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowSnd p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowSnd p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl' k) (fun j => by
        rcases j with (j | j) | c
        · show Multiplicative.ofAdd (Θ (α j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (α j)))
          rw [hΘa j]
        · show Multiplicative.ofAdd (Θ (β j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (β j)))
          rw [hΘb j]
        · show Multiplicative.ofAdd (Θ (x c.succ)).b =
            Multiplicative.ofAdd (PadicInt.toZModPow k (l' (x c.succ)))
          rw [hΘx, h0', RingHom.map_zero])
    intro u
    have h1 := DFunLike.congr_fun this ⟨u, Subgroup.mem_top u⟩
    exact Multiplicative.ofAdd.injective h1
  have hTc : ∀ c, (Θ.comp T) (x c) = ⟨0, 0, PadicInt.toZModPow k χ * z (τ c)⟩ := by
    intro c
    obtain ⟨s, hs⟩ := hTx c
    have hE := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.heisenberg_map_padic_power p Θ hΘl (e (τ c)) (he _) (z (τ c)) (by rw [he1, hΘx]) χ
    rw [MonoidHom.comp_apply, hs, map_mul, map_mul, hE, map_inv]
    ext <;> simp <;> ring
  have R1 := iso0_heisRel p hM Θ l l' hA hB z hΘx
  have R2 := iso0_heisRel p hM (Θ.comp T) (fun u => l (T u)) (fun u => l' (T u))
    (fun u => hA (T u)) (fun u => hB (T u)) _ hTc
  rw [← Finset.mul_sum, Equiv.sum_comp τ z] at R2
  rw [map_mul]
  linear_combination R2 - PadicInt.toZModPow k χ * R1

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
